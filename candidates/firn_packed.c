/* AI-written C: two 12-bit samples per word, two outputs per iteration */
#include "common.h"
typedef uint32_t __attribute__((may_alias)) pair;
void firn(const uint16_t *restrict x, uint16_t *restrict y, uint32_t n) {
    ALIGNED(x);
    ALIGNED(y);
    ASSUME(n > 0 && n % 4 == 0 && n < 0x20000000);
    const pair *in = (const pair *)x;
    pair *out = (pair *)y;
    uint32_t w1 = in[1], u0 = in[0] + w1;
    for (uint32_t i = 0; i < n / 2; i++) {
        uint32_t w2 = in[i + 2], u1 = w1 + w2;
        uint32_t s = u0 + u1 + ((w1 + (u0 >> 16) + (u1 << 16)) << 2);
        out[i] = s >> 4 & 0x0fff0fff;
        w1 = w2; u0 = u1;
    }
}
