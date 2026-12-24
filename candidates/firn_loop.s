# AI-written: packed loop, two outputs per iteration, any even block length
  .globl firn
firn:
  lw   a3, 0(a0)            # w0
  lw   a4, 4(a0)            # w1
  li   a5, 0x0fff0fff
  li   a6, 0x40001
  slli a2, a2, 1
  add  a3, a3, a4           # U0
  add  a2, a2, a1           # end of y
1:
  lw   a7, 8(a0)            # w2
  addi a0, a0, 4
  srli t0, a3, 16
  add  t0, t0, a4
  slli t0, t0, 2
  add  t0, t0, a3
  add  a3, a4, a7           # U1
  mv   a4, a7
  mul  t1, a3, a6
  add  t0, t0, t1
  srli t0, t0, 4
  and  t0, t0, a5
  sw   t0, 0(a1)
  addi a1, a1, 4
  bne  a1, a2, 1b
  ret
