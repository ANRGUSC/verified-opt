# AI-written: packed loop unrolled twice, register roles alternate instead of copies
  .globl firn
firn:
  lw   a3, 0(a0)
  lw   a4, 4(a0)
  li   a5, 0x0fff0fff
  li   a6, 0x40001
  slli a2, a2, 1
  add  a3, a3, a4
  add  a2, a2, a1
1:
  lw   a7, 8(a0)
  srli t0, a3, 16
  add  t0, t0, a4
  slli t0, t0, 2
  add  t0, t0, a3
  add  a3, a4, a7
  mul  t1, a3, a6
  add  t0, t0, t1
  srli t0, t0, 4
  and  t0, t0, a5
  sw   t0, 0(a1)
  lw   a4, 12(a0)
  addi a0, a0, 8
  srli t0, a3, 16
  add  t0, t0, a7
  slli t0, t0, 2
  add  t0, t0, a3
  add  a3, a7, a4
  mul  t1, a3, a6
  add  t0, t0, t1
  srli t0, t0, 4
  and  t0, t0, a5
  sw   t0, 4(a1)
  addi a1, a1, 8
  bne  a1, a2, 1b
  ret
