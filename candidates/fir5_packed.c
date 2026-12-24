/* AI-written C: two 12-bit samples per word, two outputs per iteration */
#include "common.h"
typedef uint32_t __attribute__((may_alias)) pair;
void fir5(const uint16_t *restrict x, uint16_t *restrict y) {
    ALIGNED(x);
    ALIGNED(y);
    const pair *in = (const pair *)x;
    pair *out = (pair *)y;
    uint32_t w1 = in[1], u0 = in[0] + w1;
    for (int n = 0; n < 8; n++) {
        uint32_t w2 = in[n + 2], u1 = w1 + w2;
        uint32_t s = u0 + u1 + ((w1 + (u0 >> 16) + (u1 << 16)) << 2);
        out[n] = s >> 4 & 0x0fff0fff;
        w1 = w2; u0 = u1;
    }
}
