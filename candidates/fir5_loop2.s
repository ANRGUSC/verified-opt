# AI-written: packed loop unrolled twice, register roles alternate instead of copies
  .globl fir5
fir5:
  lw   a2, 0(a0)
  lw   a3, 4(a0)
  li   a4, 0x0fff0fff
  li   a5, 0x40001
  add  a2, a2, a3
  addi a6, a1, 32
1:
  lw   a7, 8(a0)
  srli t0, a2, 16
  add  t0, t0, a3
  slli t0, t0, 2
  add  t0, t0, a2
  add  a2, a3, a7
  mul  t1, a2, a5
  add  t0, t0, t1
  srli t0, t0, 4
  and  t0, t0, a4
  sw   t0, 0(a1)
  lw   a3, 12(a0)
  addi a0, a0, 8
  srli t0, a2, 16
  add  t0, t0, a7
  slli t0, t0, 2
  add  t0, t0, a2
  add  a2, a7, a3
  mul  t1, a2, a5
  add  t0, t0, t1
  srli t0, t0, 4
  and  t0, t0, a4
  sw   t0, 4(a1)
  addi a1, a1, 8
  bne  a1, a6, 1b
  ret
