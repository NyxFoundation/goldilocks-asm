/* The caller on real hardware. Reads `t slotLen` pairs from standard input, one per line,
 * calls the function slotOf of the emitted .s under the System V AMD64 calling convention,
 * and writes one `t slotLen result` line per pair (the result is in unsigned 64-bit decimal).
 * Lines starting with `#` and empty lines are skipped. No value is computed here. */
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

uint64_t slotOf(int64_t t, int64_t slotLen);

int main(void) {
    char line[256];
    while (fgets(line, sizeof line, stdin)) {
        char *p = line;
        while (*p == ' ' || *p == '\t') p++;
        if (*p == '#' || *p == '\n' || *p == '\0') continue;
        char *end;
        errno = 0;
        long long t = strtoll(p, &end, 10);
        if (errno != 0 || end == p) { fprintf(stderr, "harness: unreadable line: %s", line); return 2; }
        p = end;
        errno = 0;
        long long d = strtoll(p, &end, 10);
        if (errno != 0 || end == p) { fprintf(stderr, "harness: unreadable line: %s", line); return 2; }
        printf("%lld %lld %" PRIu64 "\n", t, d, slotOf((int64_t)t, (int64_t)d));
    }
    return 0;
}
