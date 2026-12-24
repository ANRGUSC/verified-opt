# AI-written: packed loop, two outputs per iteration, one register copy
  .globl fir5
fir5:
  lw   a2, 0(a0)            # w0
  lw   a3, 4(a0)            # w1
  li   a4, 0x0fff0fff
  li   a5, 0x40001          # 4 * 2^16 + 1
  add  a2, a2, a3           # U0 = w0 + w1
  addi a6, a1, 32
1:
  lw   a7, 8(a0)            # w2
  addi a0, a0, 4
  srli t0, a2, 16
  add  t0, t0, a3           # w1 + (U0 >> 16)
  slli t0, t0, 2
  add  t0, t0, a2
  add  a2, a3, a7           # U1 = w1 + w2
  mv   a3, a7
  mul  t1, a2, a5
  add  t0, t0, t1
  srli t0, t0, 4
  and  t0, t0, a4
  sw   t0, 0(a1)
  addi a1, a1, 4
  bne  a1, a6, 1b
  ret
