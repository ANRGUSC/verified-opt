/* AI-written C: packed filter as a pointer loop, four outputs per iteration */
#include "common.h"
typedef uint32_t __attribute__((may_alias)) pair;
void fir5(const uint16_t *restrict x, uint16_t *restrict y) {
    ALIGNED(x);
    ALIGNED(y);
    const pair *in = (const pair *)x;
    pair *out = (pair *)y, *end = (pair *)(y + 16);
    uint32_t w1 = in[1], u0 = in[0] + w1;
    do {
        uint32_t w2 = in[2], u1 = w1 + w2;
        out[0] = (u0 + ((w1 + (u0 >> 16)) << 2) + u1 * 0x40001) >> 4 & 0x0fff0fff;
        w1 = in[3];
        u0 = w2 + w1;
        out[1] = (u1 + ((w2 + (u1 >> 16)) << 2) + u0 * 0x40001) >> 4 & 0x0fff0fff;
        in += 2;
        out += 2;
    } while (out != end);
}
