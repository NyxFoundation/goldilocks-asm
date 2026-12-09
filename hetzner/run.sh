#!/usr/bin/env bash
# Assemble and run the emitted .s on an x86-64 Linux server on Hetzner Cloud and compare the
# results with the values of Lean's TimeGrid.slotOf. One run creates the server and deletes it.
#
#   HCLOUD_TOKEN=… ./hetzner/run.sh
#
# However the run ends (success, failure or interrupt), the resources of this experiment (the server
# and the SSH key) are deleted on exit, and the Hetzner Cloud API is queried to confirm that none
# are left. Without that confirmation the exit code is never 0.
#
# GOLDILOCKS_FAULT=expected deliberately corrupts one expected value (to exercise the failure path).
#
# The token and the private key are never printed (no `set -x`; the token is not a curl argument either).
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
TF_DIR="$ROOT/hetzner"
SECRETS="$ROOT/.secrets"
KEY="$SECRETS/id_ed25519"
KNOWN_HOSTS="$SECRETS/known_hosts"
LABEL="experiment=goldilocks-asm"
API="https://api.hetzner.cloud/v1"

say() { printf '== %s\n' "$*"; }
die() { printf 'run.sh: %s\n' "$*" >&2; exit 1; }

# ---- Prerequisites (if one is missing, stop without creating anything; no substitutes) ----
[ -n "${HCLOUD_TOKEN:-}" ] || die "HCLOUD_TOKEN is not set"
for tool in tofu lake ssh scp ssh-keygen curl jq; do
  command -v "$tool" >/dev/null 2>&1 || die "$tool not found"
done

# ---- Hetzner Cloud API (the token is passed to curl as a config on standard input) ----
api() { # api <method> <path>
  printf 'header = "Authorization: Bearer %s"\n' "$HCLOUD_TOKEN" |
    curl -sS --fail -K - -X "$1" "$API$2"
}
count_resources() { # prints "<servers> <ssh keys>"; non-zero if a query fails
  local s k
  s="$(api GET "/servers?label_selector=$LABEL&per_page=50" | jq '.servers | length')" || return 1
  k="$(api GET "/ssh_keys?label_selector=$LABEL&per_page=50" | jq '.ssh_keys | length')" || return 1
  [ -n "$s" ] && [ -n "$k" ] || return 1
  printf '%s %s\n' "$s" "$k"
}
delete_by_api() { # fallback when tofu destroy fails: delete the labelled resources through the API
  local id
  for id in $(api GET "/servers?label_selector=$LABEL&per_page=50" | jq -r '.servers[].id'); do
    api DELETE "/servers/$id" >/dev/null || true
  done
  for id in $(api GET "/ssh_keys?label_selector=$LABEL&per_page=50" | jq -r '.ssh_keys[].id'); do
    api DELETE "/ssh_keys/$id" >/dev/null || true
  done
}

WORK="$(mktemp -d)"
VERDICT="failed before reaching the comparison"
CREATED=0

cleanup() {
  local rc=$?
  trap - EXIT INT TERM
  set +e
  if [ "$CREATED" = 1 ]; then
    say "Deleting resources (tofu destroy)"
    if ! tofu -chdir="$TF_DIR" destroy -auto-approve -input=false -no-color \
        -var "public_key_path=$KEY.pub" >"$WORK/destroy.log" 2>&1; then
      tail -n 20 "$WORK/destroy.log"
      say "tofu destroy failed; deleting through the API"
      delete_by_api
    else
      grep -E '^(Destroy complete|No objects)' "$WORK/destroy.log"
    fi
  fi
  say "Checking for leftovers with the Hetzner Cloud API (label_selector=$LABEL)"
  local left="" i
  for i in 1 2 3 4 5 6 7 8 9 10 11 12; do
    left="$(count_resources)" && [ "$left" = "0 0" ] && break
    [ "$i" = 3 ] && delete_by_api
    sleep 5
  done
  if [ "$left" = "0 0" ]; then
    echo "resources left: 0 servers, 0 SSH keys"
  else
    echo "resources left (servers, SSH keys): ${left:-query failed}"
    echo "!! Resources of this experiment may be left. Check the Hetzner Cloud console."
    [ "$rc" = 0 ] && rc=3
  fi
  rm -rf "$WORK"
  say "Result: $VERDICT (exit $rc)"
  exit "$rc"
}
trap cleanup EXIT
trap 'exit 130' INT TERM

# ---- 1. Local: emit the .s and compute the expected values in Lean (before creating the server) ----
say "Emitting the .s (lake exe emit slotOf)"
(cd "$ROOT" && lake exe emit slotOf) >"$WORK/slotOf.s"
cat "$WORK/slotOf.s"

say "Computing the expected values (evaluating the input list with Lean's TimeGrid.slotOf)"
(cd "$ROOT" && lake env lean --run scripts/Expected.lean "$TF_DIR/inputs.txt") >"$WORK/expected.txt"
N="$(wc -l <"$WORK/expected.txt" | tr -d ' ')"
[ "$N" -gt 0 ] || die "the input list is empty"
echo "input pairs: $N"

if [ "${GOLDILOCKS_FAULT:-}" = expected ]; then
  say "GOLDILOCKS_FAULT=expected: deliberately corrupting the first expected value"
  awk 'NR == 1 { $3 = ($3 == "0" ? "1" : "0") } { print }' "$WORK/expected.txt" >"$WORK/expected.fault"
  mv "$WORK/expected.fault" "$WORK/expected.txt"
fi

# ---- 2. SSH key dedicated to this experiment (.secrets/ is ignored by Git; only the public key is registered) ----
mkdir -p "$SECRETS"
chmod 700 "$SECRETS"
if [ ! -f "$KEY" ]; then
  say "Generating the SSH key ($KEY)"
  ssh-keygen -q -t ed25519 -N '' -C goldilocks-asm-experiment -f "$KEY"
fi
rm -f "$KNOWN_HOSTS"

# ---- 3. Create the server ----
say "Creating the server (tofu apply)"
tofu -chdir="$TF_DIR" init -input=false -no-color >"$WORK/init.log" 2>&1 || { tail -n 20 "$WORK/init.log"; die "tofu init failed"; }
CREATED=1
tofu -chdir="$TF_DIR" apply -auto-approve -input=false -no-color \
  -var "public_key_path=$KEY.pub" >"$WORK/apply.log" 2>&1 || { tail -n 30 "$WORK/apply.log"; die "tofu apply failed"; }
grep -E '^Apply complete' "$WORK/apply.log"
IP="$(tofu -chdir="$TF_DIR" output -raw ipv4)"
[ -n "$IP" ] || die "could not get the server address"

SSH_OPTS=(-i "$KEY" -o IdentitiesOnly=yes -o BatchMode=yes -o ConnectTimeout=10
  -o StrictHostKeyChecking=accept-new -o UserKnownHostsFile="$KNOWN_HOSTS" -o LogLevel=ERROR)
remote() { ssh "${SSH_OPTS[@]}" "root@$IP" "$@"; }

say "Waiting for SSH"
ok=0
for _ in $(seq 1 40); do
  if remote true 2>/dev/null; then ok=1; break; fi
  sleep 5
done
[ "$ok" = 1 ] || die "cannot connect over SSH"

# ---- 4. Upload, assemble, run ----
say "uname -m on the server"
ARCH="$(remote uname -m)"
echo "uname -m: $ARCH"
[ "$ARCH" = x86_64 ] || die "the server is not x86_64: $ARCH"
remote 'uname -sr; grep -m1 "model name" /proc/cpuinfo'

say "Uploading the .s, the caller and the input list"
scp -q "${SSH_OPTS[@]}" "$WORK/slotOf.s" "$TF_DIR/harness.c" "$TF_DIR/inputs.txt" "root@$IP:/root/"

say "Assembling on the server (gcc / GNU as)"
remote 'set -e
  export DEBIAN_FRONTEND=noninteractive NEEDRESTART_SUSPEND=1
  cloud-init status --wait >/dev/null 2>&1 || true
  if ! command -v gcc >/dev/null 2>&1; then
    apt-get -o DPkg::Lock::Timeout=180 update -qq >/dev/null
    apt-get -o DPkg::Lock::Timeout=180 install -y -qq gcc libc6-dev >/dev/null
  fi
  as --version | head -n 1
  cd /root
  as -o slotOf.o slotOf.s
  objdump -d -M intel slotOf.o | sed -n "/<slotOf>:/,\$p"
  gcc -O2 -Wall -o harness harness.c slotOf.o'

say "Running on the server"
remote 'cd /root && ./harness < inputs.txt' >"$WORK/actual.txt"

# ---- 5. Comparison (hardware results against the Lean values, line by line) ----
say "Comparison (t slotLen result)"
M="$(wc -l <"$WORK/actual.txt" | tr -d ' ')"
BAD=0
paste -d '|' "$WORK/expected.txt" "$WORK/actual.txt" | awk -F '|' '
  $1 == $2 { print "match     " $2; next }
  { print "MISMATCH  hardware: " $2 "  /  Lean: " $1; bad = 1 }
  END { exit bad }' || BAD=1
if [ "$M" != "$N" ]; then
  echo "line counts differ: hardware $M / Lean $N"
  BAD=1
fi
if [ "$BAD" = 0 ]; then
  VERDICT="for all $N pairs, the result on x86_64 hardware equals the value of Lean's TimeGrid.slotOf"
else
  VERDICT="for some pairs, the result on hardware differs from the value of Lean's TimeGrid.slotOf"
  exit 1
fi
