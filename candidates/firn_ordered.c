/* AI-written C: packed pointer loop, two outputs per iteration, in the order of the assembly loop */
#include "common.h"
typedef uint32_t __attribute__((may_alias)) pair;
void firn(const uint16_t *restrict x, uint16_t *restrict y, uint32_t n) {
    ALIGNED(x);
    ALIGNED(y);
    ASSUME(n > 0 && n % 4 == 0 && n < 0x20000000);
    const pair *in = (const pair *)x;
    pair *out = (pair *)y, *end = (pair *)(y + n);
    uint32_t w1 = in[1], u0 = in[0] + w1;
    do {
        uint32_t w2 = in[2], t = ((w1 + (u0 >> 16)) << 2) + u0;
        in += 1;
        u0 = w1 + w2;
        w1 = w2;
        *out++ = (t + u0 * 0x40001) >> 4 & 0x0fff0fff;
    } while (out != end);
}
