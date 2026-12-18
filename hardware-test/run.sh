#!/usr/bin/env bash
# Assemble and run the sixteen emitted .s on an x86-64 Linux server on Hetzner Cloud and compare the
# results with the evaluation of the same calls in Lean (hardware-test/Expected.lean, with the executable
# specification of each procedure). The calls are those of the input lists hardware-test/inputs/*.txt. Each
# list starts with its parameters and is called in order from the initial concrete state, with the .s
# emitted for these parameters. One run creates the server and deletes it.
#
#   HCLOUD_TOKEN=… ./hardware-test/run.sh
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
TF_DIR="$ROOT/hardware-test"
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
NAMES=(onAttestation onBlock toFrame nodeOnAttestation attest acRestart nodeRestart acOnTick acProposal
  acToFG acOnMessage acOnBlock mkBlock nodeOnBlock nodeOnMessage nodeOnTick)
LISTS=()
for f in "$TF_DIR"/inputs/*.txt; do LISTS+=("$(basename "$f" .txt)"); done
[ -f "$TF_DIR/inputs/${LISTS[0]}.txt" ] || die "there is no input list"

param() { # param <list> <name>
  local v
  v="$(awk -v key="$2" '$1 == key { print $2; exit }' "$TF_DIR/inputs/$1.txt")"
  [ -n "$v" ] || die "the input list $1 has no line \`$2 <value>\`"
  printf '%s\n' "$v"
}
emit_all() { # emit_all <directory> <n> <dt> <genesis> <delta> <k> <c> <committee> <optimistic> <deep>
  local o="$1" n="$2" dt="$3" g="$4" D="$5" k="$6" c="$7" m="$8" on="$9" deep="${10}"
  emit() { (cd "$ROOT" && lake exe emit "$@") >"$o/$1.s"; }
  emit onAttestation "$n"
  emit onBlock "$n" "$dt"
  emit toFrame
  emit nodeOnAttestation "$n"
  emit attest "$n"
  emit acRestart "$D" "$k" "$g"
  emit nodeRestart "$D" "$k" "$g"
  emit acOnTick "$D" "$k" "$c" "$n" "$g" "$m" "$on"
  emit acProposal "$D" "$k" "$n" "$m"
  emit acToFG "$D" "$k" "$g" "$deep"
  emit acOnMessage "$D" "$k" "$c" "$n" "$m" "$on"
  emit acOnBlock "$D" "$k" "$c" "$n" "$m" "$on"
  emit mkBlock "$D" "$k" "$n"
  emit nodeOnBlock "$D" "$k" "$c" "$n" "$dt" "$m" "$on"
  emit nodeOnMessage "$D" "$k" "$c" "$n" "$m" "$on"
  emit nodeOnTick "$D" "$k" "$c" "$n" "$dt" "$g" "$m" "$on" "$deep"
}

say "Emitting the .s (lake exe emit, the sixteen procedures for the parameters of each input list)"
mkdir "$WORK/up" "$WORK/expected" "$WORK/actual"
cp "$TF_DIR/harness.c" "$WORK/up/"
for l in "${LISTS[@]}"; do
  P=()
  for name in n dt genesis delta k c committee optimistic deep; do P+=("$(param "$l" "$name")"); done
  key="s-$(IFS=-; echo "${P[*]}")" # one directory for each set of parameters
  if [ ! -d "$WORK/up/$key" ]; then
    mkdir "$WORK/up/$key"
    emit_all "$WORK/up/$key" "${P[@]}"
    echo "$key (n, dt, genesis, delta, k, c, committee, optimistic, deep): $(for p in "${NAMES[@]}"; do printf '%s.s %s lines, ' "$p" "$(wc -l <"$WORK/up/$key/$p.s" | tr -d ' ')"; done)"
  fi
  mkdir "$WORK/up/l-$l"
  cp "$TF_DIR/inputs/$l.txt" "$WORK/up/l-$l/inputs.txt"
  echo "$key" >"$WORK/up/l-$l/key"
done

say "Building what hardware-test/Expected.lean imports"
(cd "$ROOT" && lake build ConsensusLean.Instances.Goldilocks.Spec.Node.Handlers ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Duties GoldilocksAsm.AcRestart.Executable GoldilocksAsm.NodeRestart.Executable GoldilocksAsm.NodeOnMessage.Executable GoldilocksAsm.NodeOnTick.Executable)

say "Writing the initial concrete states (Lean, the layer's initState) and the expected values (evaluating the input lists in Lean)"
: >"$WORK/expected.txt"
for l in "${LISTS[@]}"; do
  (cd "$ROOT" && lake env lean --run hardware-test/Expected.lean init "$TF_DIR/inputs/$l.txt") >"$WORK/up/l-$l/init.txt"
  (cd "$ROOT" && lake env lean --run hardware-test/Expected.lean expected "$TF_DIR/inputs/$l.txt") >"$WORK/expected/$l.txt"
  grep -q '^call ' "$WORK/expected/$l.txt" || die "the input list $l is empty"
  sed "s/^/$l: /" "$WORK/expected/$l.txt" >>"$WORK/expected.txt"
done
N="$(wc -l <"$WORK/expected.txt" | tr -d ' ')"
CALLS="$(grep -c '^[^ ]*: call ' "$WORK/expected.txt" || true)"
echo "input lists: ${#LISTS[@]}, calls: $CALLS ($(awk '$2 == "call" { c[$3]++ } END { for (k in c) printf "%s %d, ", k, c[k] }' "$WORK/expected.txt")by the first word of their lines), lines of the final values: $((N - CALLS))"

if [ "${GOLDILOCKS_FAULT:-}" = expected ]; then
  say "GOLDILOCKS_FAULT=expected: deliberately corrupting the first expected return value"
  awk '!done && $2 == "call" && $3 ~ /^(att|block|nodeAtt)$/ { $NF = ($NF == "0" ? "1" : "0"); done = 1 } { print }' "$WORK/expected.txt" >"$WORK/expected.fault"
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
# onBlock uses popcnt and the BMI2 instructions shlx and shrx, the procedures of the AC and of the
# node handlers also the BMI2 instruction mulx.
for feature in popcnt bmi2; do
  remote "grep -qw $feature /proc/cpuinfo" || die "the server's CPU has no $feature"
  echo "cpu feature $feature: present"
done

say "Uploading the .s, the caller, the initial concrete states and the input lists"
tar -C "$WORK/up" -czf "$WORK/up.tgz" .
scp -q "${SSH_OPTS[@]}" "$WORK/up.tgz" "root@$IP:/root/"

say "Assembling on the server (gcc / GNU as)"
remote 'set -e
  export DEBIAN_FRONTEND=noninteractive NEEDRESTART_SUSPEND=1
  cloud-init status --wait >/dev/null 2>&1 || true
  if ! command -v gcc >/dev/null 2>&1; then
    apt-get -o DPkg::Lock::Timeout=180 update -qq >/dev/null
    apt-get -o DPkg::Lock::Timeout=180 install -y -qq gcc libc6-dev >/dev/null
  fi
  as --version | head -n 1
  mkdir /root/run && cd /root/run && tar -xzf /root/up.tgz
  for d in s-*; do
    for f in "$d"/*.s; do as -o "${f%.s}.o" "$f"; done
    gcc -O2 -Wall -o "$d/harness" harness.c "$d"/*.o
    echo "$d: $(ls "$d"/*.o | wc -l) objects, $(size "$d"/*.o | awk "NR > 1 { t += \$1 } END { print t }") bytes of text"
  done'

say "Running on the server"
: >"$WORK/actual.txt"
for l in "${LISTS[@]}"; do
  remote "cd /root/run/l-$l && ../\$(cat key)/harness init.txt < inputs.txt" >"$WORK/hardware.txt"
  grep '^call ' "$WORK/hardware.txt" >"$WORK/actual/$l.txt" || true
  grep -E '^(q|end) ' "$WORK/hardware.txt" >"$WORK/state.txt" || true
  grep -q '^end ' "$WORK/state.txt" || die "the caller did not write the concrete state of $l"
  echo "$l: quadwords of the final concrete state that are not zero: $(grep -c '^q ' "$WORK/state.txt" || true)"
  grep '^unchanged: ' "$WORK/hardware.txt" || die "the caller did not check what must not change in $l"
  # The concrete state the hardware left, read in Lean with the layer's abstraction function.
  (cd "$ROOT" && lake env lean --run hardware-test/Expected.lean read "$TF_DIR/inputs/$l.txt" "$WORK/state.txt") >>"$WORK/actual/$l.txt"
  sed "s/^/$l: /" "$WORK/actual/$l.txt" >>"$WORK/actual.txt"
done

# ---- 5. Comparison (hardware results against the Lean values, line by line) ----
say "Comparison (each call's return value with what its line has after it: a frame, an attestation, a vote, a payload, a block, a tick output, the part of the AC state, the times of the blocks; then the abstract value of the final concrete state of each list)"
M="$(wc -l <"$WORK/actual.txt" | tr -d ' ')"
BAD=0
paste -d '|' "$WORK/expected.txt" "$WORK/actual.txt" | awk -F '|' '
  $1 == $2 { print "match     " (length($2) > 150 ? substr($2, 1, 150) " …" : $2); next }
  { print "MISMATCH  hardware: " $2 "  /  Lean: " $1; bad = 1 }
  END { exit bad }' || BAD=1
if [ "$M" != "$N" ]; then
  echo "line counts differ: hardware $M / Lean $N"
  BAD=1
fi
if [ "$BAD" = 0 ]; then
  VERDICT="for all $CALLS calls of the ${#LISTS[@]} input lists, the return value on x86_64 hardware and what the call wrote, and for each list the abstract value of the final concrete state, equal the evaluation in Lean of the executable specifications"
else
  VERDICT="the results on hardware differ from the evaluation in Lean of the executable specifications"
  exit 1
fi
