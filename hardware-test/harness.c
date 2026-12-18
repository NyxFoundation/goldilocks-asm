/* The caller on real hardware.
 *
 *   ./harness <initial concrete state> < <input list>
 *
 * The initial concrete state is read from the file Lean wrote (hardware-test/Expected.lean init): the
 * lines `q <index> <value>` give its quadwords that are not zero, and `end <number>` the number of
 * quadwords of a concrete state. The input list has one call per line:
 *
 *   att <val> <h> <T> <flags> <f1> <f2>
 *   block <root> <parent present> <parent> <slot> <proposer> <count> <items…>
 *   frame
 *   nodeAtt <val> <h> <T> <flags> <f1> <f2>
 *   attest <v> <src>
 *   restart <t> <s>
 *   nodeRestart <t> <s>
 *   acTick <t> <s> <self> <mv>
 *   acProposal <t> <s>
 *   acToFG <t> <s>
 *   acMessage <t> <s> <self> <mv> <val> <slot> <head>
 *   acBlock <t> <s> <self> <mv> <root>
 *   mkBlock <t> <s> <self> <h> <d>
 *   nodeBlock <t> <s> <self> <mv> <the block argument> payload <count> <votes…>
 *   nodeMessage <t> <s> <self> <mv> <val> <slot> <head>
 *   nodeTick <t> <s> <self> <proposer> <mv> <fd> <d>
 *
 * (unsigned decimal quadwords; a block argument is ARG_QWORDS quadwords, and those a line does not
 * give are zero, as in the AC payload argument of a `nodeBlock` line; a `frame` line has no
 * quadwords). Lines starting with `#`, empty lines and the parameter lines (`n`, `dt`, `genesis`,
 * `delta`, `k`, `c`, `committee`, `optimistic`, `deep`: they are fixed in the emitted .s and in the
 * initial concrete state) are skipped.
 *
 * Each call goes to the function onAttestation, onBlock, toFrame, nodeOnAttestation, attest,
 * acRestart, nodeRestart, acOnTick, acProposal, acToFG, acOnMessage, acOnBlock, mkBlock,
 * nodeOnBlock, nodeOnMessage or nodeOnTick of the emitted .s under the System V AMD64 calling
 * convention, on the one concrete state. For each call the caller writes `call <the quadwords> -> <return value>`,
 * and at the end the quadwords of the concrete state that are not zero as `q <index> <value>`,
 * then `end <number>`. After the return value of a `frame` call it writes the frame output as the
 * procedure left it: `tree` and each block of the tree as `<root>/<parent>` (`<root>/none` when
 * the quadword of the parent says there is none), `F` and its root, and `heads` and the roots of
 * the viable heads. After the return value 2 of an `attest` call it writes the six quadwords of
 * the attestation output. After the return value 1 of a `restart` or `nodeRestart` call it writes
 * `m` and its quadword, and `stamps` and the time each block was received as the concrete state
 * has it then (`-inf`, the time, or `+inf`).
 *
 * After the return value 2 of one of the last nine calls but `mkBlock` and `nodeTick` it writes the
 * second quadword returned (the head of the vote emitted, the root of the parent, or the root of the
 * block for the FG); after that of an `acProposal` call also `payload` and the payload written, its
 * number of votes and their quadwords; after the return value 1 of `mkBlock`, `block` and the
 * quadwords of the block written; and after the return value 1 of `nodeTick`, `output` and the
 * quadwords of the tick output. When one of the nine returns anything but 0 its line ends with `ac`
 * and the part of the AC state (`ac_part`), and `stamps` and the times as above.
 *
 * No expected value is computed here. The caller only checks what must not change: after a
 * rejected call and after a frame call the whole concrete state, after an accepted attestation
 * call (of either procedure) the concrete state after its attestations, after every block call the
 * block argument, after a frame call the quadwords of the frame output past its items, after an
 * attest call that returned 2 the concrete state outside the record, after an attest call that
 * returned 0 or 1 the whole concrete state and the attestation output, after an accepted restart
 * (of either procedure) the concrete state but for the quadwords a restart sets (`m`, the numbers
 * of votes of the two pools, `saved`, `voted_slot`, `restart_time`, and the time each block it has
 * was received), after each of the last nine calls that returned 0 the whole concrete state, the
 * payload output and the block output, and that the tick output holds zeros; after the others of them
 * the concrete state but for the part of the AC state and the times, and, for `nodeBlock` and
 * `nodeTick`, but for the quadwords before the blocks, the block after the last one with its
 * metadata, and, for `nodeTick`, the record; for a call that returned 0 or 1, that the second
 * quadword returned is 0; the arguments of a `nodeBlock` call; and after every call the registers the
 * convention keeps and the stack pointer (`guarded`), and the quadwords
 * next to the concrete state, next to the arguments and next to the outputs. */
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* The layout of a concrete state, of a block argument and of a frame output, as in the layer's
 * Common/Layout.lean. */
#define ATT_CAPACITY 16
#define ATT_QWORDS (1 + 6 * ATT_CAPACITY)
#define SET_QWORDS ((1 << 20) / 64)
#define CHAIN_QWORDS (12 + 3 * SET_QWORDS)
#define BLOCK_QWORDS (3 + CHAIN_QWORDS)
#define BLOCK_CAPACITY 16
#define SIGMA_QWORDS (ATT_QWORDS + 5 + BLOCK_QWORDS * BLOCK_CAPACITY)
#define BLOCK_ATT_CAPACITY 8
/* After the part of Sigma: the metadata of the blocks, the part of Lambda (the record) and the
 * part of the AC state. */
#define DECL_CAPACITY 16
#define META_QWORDS (2 + 6 * BLOCK_ATT_CAPACITY + 1 + 4 * DECL_CAPACITY + 2)
#define RECORD_CAPACITY 4
#define TIMEOUT_CAPACITY 2
#define RECORD_QWORDS (1 + (6 + TIMEOUT_CAPACITY) * RECORD_CAPACITY)
#define VOTE_CAPACITY 16
#define LOCK_WINDOW_LIMIT 8
#define LOCK_CAPACITY 16
#define POOL_QWORDS (1 + 3 * VOTE_CAPACITY)
#define AC_QWORDS (1 + 2 * POOL_QWORDS + 2 * LOCK_WINDOW_LIMIT + 1 + 4 * LOCK_CAPACITY + 5)
#define STATE_QWORDS (SIGMA_QWORDS + META_QWORDS * BLOCK_CAPACITY + RECORD_QWORDS + AC_QWORDS)
#define ARG_QWORDS (6 + 6 * BLOCK_ATT_CAPACITY)
#define FRAME_HEADS_AT (3 + 3 * BLOCK_CAPACITY)
#define FRAME_QWORDS (FRAME_HEADS_AT + BLOCK_CAPACITY)
#define RECORD_AT (SIGMA_QWORDS + META_QWORDS * BLOCK_CAPACITY)
#define META_STAMP_AT (META_QWORDS - 2)
#define AC_AT (RECORD_AT + RECORD_QWORDS)
#define SAVED_AT (AC_AT + 1 + 2 * POOL_QWORDS)
#define VOTED_SLOT_AT (SAVED_AT + 2 * LOCK_WINDOW_LIMIT + 1 + 4 * LOCK_CAPACITY + 1)
#define ITEM_QWORDS 6
#define PAYLOAD_QWORDS (1 + 4 * DECL_CAPACITY)
#define TICK_QWORDS (5 + ARG_QWORDS + PAYLOAD_QWORDS + 3 + ITEM_QWORDS)
#define GUARD_QWORDS 8
#define GUARD 0xa5a5a5a5a5a5a5a5ull

uint64_t onAttestation(uint64_t *state, uint64_t val, uint64_t h, uint64_t T, uint64_t flags,
                       uint64_t f1, uint64_t f2);
uint64_t onBlock(uint64_t *state, const uint64_t *argument);
uint64_t toFrame(const uint64_t *state, uint64_t *output);
uint64_t nodeOnAttestation(uint64_t *state, uint64_t val, uint64_t h, uint64_t T, uint64_t flags,
                           uint64_t f1, uint64_t f2);
uint64_t attest(uint64_t *state, uint64_t v, uint64_t src, uint64_t *output);
uint64_t acRestart(uint64_t *state, uint64_t t, uint64_t s);
uint64_t nodeRestart(uint64_t *state, uint64_t t, uint64_t s);

/* Two quadwords, which the convention returns in rax and rdx. */
typedef struct { uint64_t r, x; } pair;
pair acOnTick(uint64_t *state, uint64_t t, uint64_t s, uint64_t self, uint64_t mv);
pair acProposal(uint64_t *state, uint64_t t, uint64_t s, uint64_t *payload);
pair acToFG(uint64_t *state, uint64_t t, uint64_t s);
pair acOnMessage(uint64_t *state, uint64_t t, uint64_t s, uint64_t self, uint64_t mv, uint64_t val,
                 uint64_t slot, uint64_t head);
pair acOnBlock(uint64_t *state, uint64_t t, uint64_t s, uint64_t self, uint64_t mv, uint64_t root);
uint64_t mkBlock(uint64_t *state, uint64_t t, uint64_t s, uint64_t self, uint64_t h, uint64_t d,
                 uint64_t *block);
pair nodeOnBlock(uint64_t *state, uint64_t t, uint64_t s, uint64_t self, uint64_t mv,
                 const uint64_t *argument, const uint64_t *payload);
pair nodeOnMessage(uint64_t *state, uint64_t t, uint64_t s, uint64_t self, uint64_t mv, uint64_t val,
                   uint64_t slot, uint64_t head);
uint64_t nodeOnTick(uint64_t *state, uint64_t t, uint64_t s, uint64_t self, uint64_t proposer,
                    uint64_t mv, uint64_t fd, uint64_t d, uint64_t *output);

/* Every call goes through `guarded`: it puts known quadwords into the registers the convention keeps,
 * calls `target` with the arguments as the caller left them, and sets `broken` when one of these
 * registers or the stack pointer is not as it was. */
void *target;
int broken;
uint64_t kept[8];
void guarded(void);
__asm__(".text\n"
        "guarded:\n"
        "  popq kept+56(%rip)\n"
        "  movq %rbx, kept(%rip)\n  movq %rbp, kept+8(%rip)\n  movq %r12, kept+16(%rip)\n"
        "  movq %r13, kept+24(%rip)\n  movq %r14, kept+32(%rip)\n  movq %r15, kept+40(%rip)\n"
        "  movq %rsp, kept+48(%rip)\n"
        "  movq $0x1b, %rbx\n  movq $0x1c, %rbp\n  movq $0x12, %r12\n"
        "  movq $0x13, %r13\n  movq $0x14, %r14\n  movq $0x15, %r15\n"
        "  call *target(%rip)\n"
        "  cmpq kept+48(%rip), %rsp\n  jne 1f\n"
        "  cmpq $0x1b, %rbx\n  jne 1f\n  cmpq $0x1c, %rbp\n  jne 1f\n  cmpq $0x12, %r12\n  jne 1f\n"
        "  cmpq $0x13, %r13\n  jne 1f\n  cmpq $0x14, %r14\n  jne 1f\n  cmpq $0x15, %r15\n  je 2f\n"
        "1: movl $1, broken(%rip)\n"
        "2: movq kept+48(%rip), %rsp\n"
        "  movq kept(%rip), %rbx\n  movq kept+8(%rip), %rbp\n  movq kept+16(%rip), %r12\n"
        "  movq kept+24(%rip), %r13\n  movq kept+32(%rip), %r14\n  movq kept+40(%rip), %r15\n"
        "  pushq kept+56(%rip)\n"
        "  ret\n");
#define CALL(f) (target = (void *)(f), (__typeof__(&f))guarded)

/* Fills the megabyte below the stack pointer, more than a call takes, so that no call finds there what
 * the one before left. */
static __attribute__((noinline)) void fill_stack(void) {
    volatile uint64_t below[1 << 17];
    for (int i = 0; i < 1 << 17; i++) below[i] = 0xa5a5a5a5a5a5a5a5ull;
}

static uint64_t memory[GUARD_QWORDS + STATE_QWORDS + GUARD_QWORDS];
static uint64_t before[STATE_QWORDS];
static uint64_t argmem[GUARD_QWORDS + ARG_QWORDS + GUARD_QWORDS];
static uint64_t outmem[GUARD_QWORDS + FRAME_QWORDS + GUARD_QWORDS];
static uint64_t attmem[GUARD_QWORDS + ITEM_QWORDS + GUARD_QWORDS];
static uint64_t paymem[GUARD_QWORDS + PAYLOAD_QWORDS + GUARD_QWORDS];
static uint64_t tickmem[GUARD_QWORDS + TICK_QWORDS + GUARD_QWORDS];
static char line[8192];

static _Noreturn void fail(const char *what) {
    fprintf(stderr, "harness: %s\n", what);
    exit(2);
}

/* Reads unsigned decimal quadwords from p into w, at most max of them; returns how many. */
static int numbers(char *p, uint64_t *w, int max) {
    int k = 0;
    for (;;) {
        while (*p == ' ' || *p == '\t') p++;
        if (*p == '\n' || *p == '\r' || *p == '\0') return k;
        if (k == max || *p < '0' || *p > '9') return -1;
        char *end;
        errno = 0;
        w[k++] = strtoull(p, &end, 10);
        if (errno != 0 || end == p) return -1;
        p = end;
    }
}

static void guards(void) {
    if (broken) fail("a call did not keep a callee-saved register or the stack pointer");
    for (int i = 0; i < GUARD_QWORDS; i++) {
        if (memory[i] != GUARD || memory[GUARD_QWORDS + STATE_QWORDS + i] != GUARD)
            fail("memory next to the concrete state was written");
        if (argmem[i] != GUARD || argmem[GUARD_QWORDS + ARG_QWORDS + i] != GUARD)
            fail("memory next to the block argument was written");
        if (outmem[i] != GUARD || outmem[GUARD_QWORDS + FRAME_QWORDS + i] != GUARD)
            fail("memory next to the frame output was written");
        if (attmem[i] != GUARD || attmem[GUARD_QWORDS + ITEM_QWORDS + i] != GUARD)
            fail("memory next to the attestation output was written");
        if (paymem[i] != GUARD || paymem[GUARD_QWORDS + PAYLOAD_QWORDS + i] != GUARD)
            fail("memory next to the payload was written");
        if (tickmem[i] != GUARD || tickmem[GUARD_QWORDS + TICK_QWORDS + i] != GUARD)
            fail("memory next to the tick output was written");
    }
}

/* ` stamps` and the time each block of the concrete state was received. */
static void stamps(const uint64_t *state) {
    printf(" stamps");
    for (uint64_t i = 0; i < state[ATT_QWORDS]; i++) {
        uint64_t at = SIGMA_QWORDS + META_QWORDS * i + META_STAMP_AT;
        if (state[at] == 0) printf(" -inf");
        else if (state[at] == 1) printf(" %" PRIu64, state[at + 1]);
        else printf(" +inf");
    }
}

static void optional(const uint64_t *q) {
    if (q[0] == 0) printf(" none");
    else printf(" %" PRIu64, q[1]);
}

/* ` ac` and the part of the AC state: `m`; the two pools and then the locks, each as their number and
 * their quadwords; between them `saved`, and at the end `latest_confirmed`, `voted_slot` and
 * `restart_time` (`none` where there is none). */
static void ac_part(const uint64_t *state) {
    const uint64_t *ac = state + AC_AT, *locks = state + SAVED_AT + 2 * LOCK_WINDOW_LIMIT;
    printf(" ac %" PRIu64, ac[0]);
    for (int k = 0; k < 2; k++) {
        const uint64_t *pool = ac + 1 + POOL_QWORDS * k;
        if (pool[0] > VOTE_CAPACITY) fail("a pool has more votes than it holds");
        printf(" pool %" PRIu64, pool[0]);
        for (uint64_t i = 0; i < 3 * pool[0]; i++) printf(" %" PRIu64, pool[1 + i]);
    }
    printf(" saved");
    for (int i = 0; i < LOCK_WINDOW_LIMIT; i++) optional(state + SAVED_AT + 2 * i);
    if (locks[0] > LOCK_CAPACITY) fail("the concrete state has more locks than it holds");
    printf(" locks %" PRIu64, locks[0]);
    for (uint64_t i = 0; i < locks[0]; i++)
        printf(" %" PRIu64 " %" PRIu64 " %d %" PRIu64, locks[1 + 4 * i], locks[2 + 4 * i],
               locks[3 + 4 * i] != 0, locks[4 + 4 * i]);
    printf(" latest %" PRIu64 " voted", locks[1 + 4 * LOCK_CAPACITY]);
    optional(state + VOTED_SLOT_AT);
    printf(" restart");
    optional(state + VOTED_SLOT_AT + 2);
}

/* Takes `count` quadwords from `at` on as they are now, as ones a call may write. */
static void allow(const uint64_t *state, uint64_t at, uint64_t count) {
    memcpy(before + at, state + at, count * sizeof(uint64_t));
}

int main(int argc, char **argv) {
    uint64_t *state = memory + GUARD_QWORDS;
    uint64_t *argument = argmem + GUARD_QWORDS;
    uint64_t *output = outmem + GUARD_QWORDS;
    uint64_t *attestation = attmem + GUARD_QWORDS;
    uint64_t *payload = paymem + GUARD_QWORDS;
    uint64_t *tick = tickmem + GUARD_QWORDS;
    uint64_t w[ARG_QWORDS], v[PAYLOAD_QWORDS];
    for (int i = 0; i < GUARD_QWORDS; i++) {
        memory[i] = memory[GUARD_QWORDS + STATE_QWORDS + i] = GUARD;
        argmem[i] = argmem[GUARD_QWORDS + ARG_QWORDS + i] = GUARD;
        outmem[i] = outmem[GUARD_QWORDS + FRAME_QWORDS + i] = GUARD;
        attmem[i] = attmem[GUARD_QWORDS + ITEM_QWORDS + i] = GUARD;
        paymem[i] = paymem[GUARD_QWORDS + PAYLOAD_QWORDS + i] = GUARD;
        tickmem[i] = tickmem[GUARD_QWORDS + TICK_QWORDS + i] = GUARD;
    }

    /* The initial concrete state. */
    if (argc != 2) fail("usage: harness <initial concrete state> < <input list>");
    FILE *f = fopen(argv[1], "r");
    if (!f) fail("cannot open the initial concrete state");
    int ended = 0;
    while (fgets(line, sizeof line, f)) {
        if (line[0] == 'q' && line[1] == ' ') {
            if (numbers(line + 2, w, 2) != 2 || w[0] >= STATE_QWORDS) fail("unreadable initial concrete state");
            state[w[0]] = w[1];
        } else if (strncmp(line, "end ", 4) == 0) {
            if (numbers(line + 4, w, 1) != 1 || w[0] != STATE_QWORDS)
                fail("the initial concrete state is not of the size of a concrete state");
            ended = 1;
        } else {
            fail("unreadable initial concrete state");
        }
    }
    fclose(f);
    if (!ended) fail("the initial concrete state has no line `end <number>`");

    /* The calls. */
    int rejected = 0, accepted_att = 0, blocks = 0, frames = 0, attested = 0, unattested = 0;
    int restarted = 0, node_rejected = 0, node_ran = 0;
    /* The calls of the AC and of the node handlers, with the number of quadwords of each. */
    static const struct { const char *name; int count; } kinds[] = {
        {"acTick ", 4}, {"acProposal ", 2}, {"acToFG ", 2}, {"acMessage ", 7}, {"acBlock ", 5},
        {"mkBlock ", 5}, {"nodeBlock ", 4}, {"nodeMessage ", 7}, {"nodeTick ", 7}};
    enum { TICK, PROPOSAL, TO_FG, MESSAGE, BLOCK, MK_BLOCK, NODE_BLOCK, NODE_MESSAGE, NODE_TICK, KINDS };
    while (fgets(line, sizeof line, stdin)) {
        char *p = line;
        while (*p == ' ' || *p == '\t') p++;
        if (*p == '#' || *p == '\n' || *p == '\r' || *p == '\0') continue;
        if (strncmp(p, "n ", 2) == 0 || strncmp(p, "dt ", 3) == 0 || strncmp(p, "genesis ", 8) == 0 ||
            strncmp(p, "delta ", 6) == 0 || strncmp(p, "k ", 2) == 0 || strncmp(p, "c ", 2) == 0 ||
            strncmp(p, "committee ", 10) == 0 || strncmp(p, "optimistic ", 11) == 0 ||
            strncmp(p, "deep ", 5) == 0)
            continue;
        memcpy(before, state, sizeof before);
        fill_stack();
        uint64_t r;
        int kind = 0;
        while (kind < KINDS && strncmp(p, kinds[kind].name, strlen(kinds[kind].name)) != 0) kind++;
        if (kind < KINDS) {
            p += strlen(kinds[kind].name);
            uint64_t a[7], extra = 0;
            if (kind == NODE_BLOCK) {
                /* The time, the slot, the validator and the permission, then the two arguments. */
                char *q = strstr(p, " payload ");
                if (!q) fail("unreadable nodeBlock line");
                *q = '\0';
                for (int i = 0; i < PAYLOAD_QWORDS; i++) v[i] = 0;
                if (numbers(q + 9, v, PAYLOAD_QWORDS) < 1) fail("unreadable nodeBlock line");
                for (int i = 0; i < 4; i++) {
                    char *end;
                    a[i] = strtoull(p, &end, 10);
                    if (end == p) fail("unreadable nodeBlock line");
                    p = end;
                }
                int k = numbers(p, w, ARG_QWORDS);
                if (k < 6) fail("unreadable nodeBlock line");
                for (int i = k; i < ARG_QWORDS; i++) w[i] = 0;
                memcpy(argument, w, sizeof w);
                memcpy(payload, v, sizeof v);
            } else {
                if (numbers(p, a, 7) != kinds[kind].count) fail("unreadable line of a call of the AC or the node");
                for (int i = 0; i < PAYLOAD_QWORDS; i++) payload[i] = GUARD;
                for (int i = 0; i < ARG_QWORDS; i++) argument[i] = GUARD;
            }
            for (int i = 0; i < TICK_QWORDS; i++) tick[i] = GUARD;
            pair y = {0, 0};
            switch (kind) {
            case TICK: y = CALL(acOnTick)(state, a[0], a[1], a[2], a[3]); break;
            case PROPOSAL: y = CALL(acProposal)(state, a[0], a[1], payload); break;
            case TO_FG: y = CALL(acToFG)(state, a[0], a[1]); break;
            case MESSAGE: y = CALL(acOnMessage)(state, a[0], a[1], a[2], a[3], a[4], a[5], a[6]); break;
            case BLOCK: y = CALL(acOnBlock)(state, a[0], a[1], a[2], a[3], a[4]); break;
            case MK_BLOCK: y.r = CALL(mkBlock)(state, a[0], a[1], a[2], a[3], a[4], argument); break;
            case NODE_BLOCK: y = CALL(nodeOnBlock)(state, a[0], a[1], a[2], a[3], argument, payload); break;
            case NODE_MESSAGE: y = CALL(nodeOnMessage)(state, a[0], a[1], a[2], a[3], a[4], a[5], a[6]); break;
            default: y.r = CALL(nodeOnTick)(state, a[0], a[1], a[2], a[3], a[4], a[5], a[6], tick);
            }
            printf("call %.*s", (int)strlen(kinds[kind].name) - 1, kinds[kind].name);
            for (int i = 0; i < kinds[kind].count; i++) printf(" %" PRIu64, a[i]);
            if (kind == NODE_BLOCK) {
                for (int i = 0; i < ARG_QWORDS; i++) printf(" %" PRIu64, w[i]);
                printf(" payload");
                for (int i = 0; i < PAYLOAD_QWORDS; i++) printf(" %" PRIu64, v[i]);
                if (memcmp(argument, w, sizeof w) != 0 || memcmp(payload, v, sizeof v) != 0)
                    fail("a nodeBlock call wrote one of its arguments");
            }
            printf(" -> %" PRIu64, y.r);
            if (y.r == 2) printf(" %" PRIu64, y.x);
            else if (y.x != 0) fail("a call that gave no second quadword returned one");
            /* The outputs. */
            uint64_t written = 0;
            if (kind == PROPOSAL && y.r == 2) {
                if (payload[0] > DECL_CAPACITY) fail("a payload has more votes than it holds");
                written = 1 + 4 * payload[0];
                printf(" payload");
                for (uint64_t i = 0; i < written; i++) printf(" %" PRIu64, payload[i]);
            }
            if (kind != NODE_BLOCK)
                for (uint64_t i = written; i < PAYLOAD_QWORDS; i++)
                    if (payload[i] != GUARD) fail("a call wrote the payload past its votes");
            if (kind == MK_BLOCK && y.r == 1) {
                printf(" block");
                for (int i = 0; i < ARG_QWORDS; i++) printf(" %" PRIu64, argument[i]);
            } else if (kind != NODE_BLOCK) {
                for (int i = 0; i < ARG_QWORDS; i++)
                    if (argument[i] != GUARD) fail("a call wrote the block output");
            }
            if (kind == NODE_TICK && y.r == 1) {
                printf(" output");
                for (int i = 0; i < TICK_QWORDS; i++) printf(" %" PRIu64, tick[i]);
            } else {
                for (int i = 0; i < TICK_QWORDS; i++)
                    if (tick[i] != (kind == NODE_TICK ? 0 : GUARD)) fail("a call wrote the tick output");
            }
            /* The concrete state. */
            if (y.r != 0) {
                extra = before[ATT_QWORDS];
                allow(state, AC_AT, AC_QWORDS);
                for (int i = 0; i < BLOCK_CAPACITY; i++)
                    allow(state, SIGMA_QWORDS + META_QWORDS * i + META_STAMP_AT, 2);
                if ((kind == NODE_BLOCK || kind == NODE_TICK) && extra < BLOCK_CAPACITY) {
                    allow(state, 0, ATT_QWORDS + 5);
                    allow(state, ATT_QWORDS + 5 + BLOCK_QWORDS * extra, BLOCK_QWORDS);
                    allow(state, SIGMA_QWORDS + META_QWORDS * extra, META_QWORDS);
                }
                if (kind == NODE_TICK) allow(state, RECORD_AT, RECORD_QWORDS);
                ac_part(state);
                stamps(state);
                node_ran++;
            } else {
                node_rejected++;
            }
            if (memcmp(before, state, sizeof before) != 0)
                fail("a call of the AC or the node wrote the concrete state outside what it may write");
            printf("\n");
            guards();
            continue;
        }
        int node = strncmp(p, "nodeAtt ", 8) == 0;
        if (node || strncmp(p, "att ", 4) == 0) {
            if (numbers(p + (node ? 8 : 4), w, 6) != 6) fail("unreadable att or nodeAtt line");
            r = node ? CALL(nodeOnAttestation)(state, w[0], w[1], w[2], w[3], w[4], w[5])
                     : CALL(onAttestation)(state, w[0], w[1], w[2], w[3], w[4], w[5]);
            printf(node ? "call nodeAtt" : "call att");
            for (int i = 0; i < 6; i++) printf(" %" PRIu64, w[i]);
            if (r != 0) {
                if (memcmp(before + ATT_QWORDS, state + ATT_QWORDS,
                           (STATE_QWORDS - ATT_QWORDS) * sizeof(uint64_t)) != 0)
                    fail("an attestation call wrote the concrete state after its attestations");
                accepted_att++;
            }
        } else if (strncmp(p, "block ", 6) == 0) {
            int k = numbers(p + 6, w, ARG_QWORDS);
            if (k < 6) fail("unreadable block line");
            for (int i = k; i < ARG_QWORDS; i++) w[i] = 0;
            memcpy(argument, w, sizeof w);
            r = CALL(onBlock)(state, argument);
            if (memcmp(argument, w, sizeof w) != 0) fail("a block call wrote the block argument");
            if (memcmp(before + SIGMA_QWORDS, state + SIGMA_QWORDS,
                       (STATE_QWORDS - SIGMA_QWORDS) * sizeof(uint64_t)) != 0)
                fail("a block call wrote the concrete state after the part of Sigma");
            blocks++;
            printf("call block");
            for (int i = 0; i < ARG_QWORDS; i++) printf(" %" PRIu64, w[i]);
        } else if (strncmp(p, "frame", 5) == 0 && numbers(p + 5, w, 0) == 0) {
            /* Every quadword of the frame output starts as GUARD, so that the ones the procedure
             * must not write can be checked. */
            for (int i = 0; i < FRAME_QWORDS; i++) output[i] = GUARD;
            r = CALL(toFrame)(state, output);
            if (memcmp(before, state, sizeof before) != 0) fail("a frame call wrote the concrete state");
            uint64_t trees = output[0], heads = output[2];
            if (trees > BLOCK_CAPACITY || heads > BLOCK_CAPACITY)
                fail("a frame call gave more blocks than a concrete state holds");
            for (uint64_t i = 3 + 3 * trees; i < FRAME_HEADS_AT; i++)
                if (output[i] != GUARD) fail("a frame call wrote past the blocks of the tree");
            for (uint64_t i = FRAME_HEADS_AT + heads; i < FRAME_QWORDS; i++)
                if (output[i] != GUARD) fail("a frame call wrote past the viable heads");
            frames++;
            printf("call frame -> %" PRIu64 " tree", r);
            for (uint64_t i = 0; i < trees; i++) {
                printf(" %" PRIu64 "/", output[3 + 3 * i]);
                if (output[3 + 3 * i + 1] != 0) printf("%" PRIu64, output[3 + 3 * i + 2]);
                else printf("none");
            }
            printf(" F %" PRIu64 " heads", output[1]);
            for (uint64_t i = 0; i < heads; i++) printf(" %" PRIu64, output[FRAME_HEADS_AT + i]);
            printf("\n");
            guards();
            continue;
        } else if (strncmp(p, "attest ", 7) == 0) {
            if (numbers(p + 7, w, 2) != 2) fail("unreadable attest line");
            /* Every quadword of the attestation output starts as GUARD, so that a call that must
             * not write it can be checked. */
            for (int i = 0; i < ITEM_QWORDS; i++) attestation[i] = GUARD;
            r = CALL(attest)(state, w[0], w[1], attestation);
            printf("call attest %" PRIu64 " %" PRIu64 " -> %" PRIu64, w[0], w[1], r);
            if (r == 2) {
                if (memcmp(before, state, RECORD_AT * sizeof(uint64_t)) != 0 ||
                    memcmp(before + RECORD_AT + RECORD_QWORDS, state + RECORD_AT + RECORD_QWORDS,
                           (STATE_QWORDS - RECORD_AT - RECORD_QWORDS) * sizeof(uint64_t)) != 0)
                    fail("an attest call wrote the concrete state outside the record");
                for (int i = 0; i < ITEM_QWORDS; i++) printf(" %" PRIu64, attestation[i]);
                attested++;
            } else {
                if (memcmp(before, state, sizeof before) != 0)
                    fail("an attest call that gave no attestation wrote the concrete state");
                for (int i = 0; i < ITEM_QWORDS; i++)
                    if (attestation[i] != GUARD)
                        fail("an attest call that gave no attestation wrote the attestation output");
                unattested++;
            }
            printf("\n");
            guards();
            continue;
        } else if (strncmp(p, "restart ", 8) == 0 || strncmp(p, "nodeRestart ", 12) == 0) {
            int handler = *p == 'n';
            if (numbers(p + (handler ? 12 : 8), w, 2) != 2)
                fail("unreadable restart or nodeRestart line");
            r = handler ? CALL(nodeRestart)(state, w[0], w[1]) : CALL(acRestart)(state, w[0], w[1]);
            printf("call %s %" PRIu64 " %" PRIu64 " -> %" PRIu64,
                   handler ? "nodeRestart" : "restart", w[0], w[1], r);
            if (r == 0) {
                if (memcmp(before, state, sizeof before) != 0)
                    fail("a rejected call wrote the concrete state");
                rejected++;
            } else {
                /* The quadwords a restart sets are taken from the concrete state as it is now;
                 * every other quadword must be as before. */
                uint64_t count = before[ATT_QWORDS];
                if (count > BLOCK_CAPACITY) fail("the concrete state has more blocks than it holds");
                before[AC_AT] = state[AC_AT];
                before[AC_AT + 1] = state[AC_AT + 1];
                before[AC_AT + 1 + POOL_QWORDS] = state[AC_AT + 1 + POOL_QWORDS];
                for (int i = 0; i < 2 * LOCK_WINDOW_LIMIT; i++)
                    before[SAVED_AT + i] = state[SAVED_AT + i];
                for (int i = 0; i < 4; i++) before[VOTED_SLOT_AT + i] = state[VOTED_SLOT_AT + i];
                for (uint64_t i = 0; i < count; i++)
                    for (int j = 0; j < 2; j++) {
                        uint64_t at = SIGMA_QWORDS + META_QWORDS * i + META_STAMP_AT + j;
                        before[at] = state[at];
                    }
                if (memcmp(before, state, sizeof before) != 0)
                    fail("a restart wrote the concrete state outside what a restart sets");
                printf(" m %" PRIu64, state[AC_AT]);
                stamps(state);
                restarted++;
            }
            printf("\n");
            guards();
            continue;
        } else {
            fail("unreadable line in the input list");
        }
        printf(" -> %" PRIu64 "\n", r);
        if (r == 0) {
            if (memcmp(before, state, sizeof before) != 0) fail("a rejected call wrote the concrete state");
            rejected++;
        }
        guards();
    }
    printf("unchanged: the concrete state after %d rejected calls and %d frame calls, the concrete state after its "
           "attestations after %d accepted attestation calls, the block argument after %d block "
           "calls, the frame output past its items after %d frame calls, the concrete state outside the "
           "record after %d attest calls that gave an attestation, the concrete state and the attestation "
           "output after %d attest calls that gave none, the concrete state outside what a restart sets "
           "after %d accepted restarts, the concrete state after %d rejected calls of the AC and the node "
           "and outside what such a call may write after %d others\n",
           rejected, frames, accepted_att, blocks, frames, attested, unattested, restarted, node_rejected,
           node_ran);
    for (int i = 0; i < STATE_QWORDS; i++)
        if (state[i] != 0) printf("q %d %" PRIu64 "\n", i, state[i]);
    printf("end %d\n", STATE_QWORDS);
    return 0;
}
