/* AI-written C: add packed pairs of 12-bit samples, then fold the lanes */
#include "common.h"
typedef uint32_t __attribute__((may_alias)) pair;
uint32_t mean16(const uint16_t *restrict x) {
    ALIGNED(x);
    const pair *in = (const pair *)x;
    uint32_t s = 0;
    for (int i = 0; i < 8; i++) s += in[i];
    return (s + (s << 16)) >> 20;
}
