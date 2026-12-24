/* AI-written C: the packed filter of fir5_loop2.s, unrolled twice, with the same multiplication */
#include "common.h"
typedef uint32_t __attribute__((may_alias)) pair;
void fir5(const uint16_t *restrict x, uint16_t *restrict y) {
    ALIGNED(x);
    ALIGNED(y);
    const pair *in = (const pair *)x;
    pair *out = (pair *)y;
    uint32_t w1 = in[1], u0 = in[0] + w1;
    for (int i = 0; i < 8; i += 2) {
        uint32_t w2 = in[i + 2], u1 = w1 + w2;
        out[i] = (u0 + ((w1 + (u0 >> 16)) << 2) + u1 * 0x40001) >> 4 & 0x0fff0fff;
        w1 = in[i + 3];
        u0 = w2 + w1;
        out[i + 1] = (u1 + ((w2 + (u1 >> 16)) << 2) + u0 * 0x40001) >> 4 & 0x0fff0fff;
    }
}
