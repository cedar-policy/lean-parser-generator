; every operand shape, labels, marks and alignment
.buffers { src : f32 [8, 8], dst : f32 [8, 8] }
.code
start:
  .mark 0
  MOVI %g0, 0
  MOVI %g1, 0x1F, 0b1011, -3, 2.5, 1.0E7, -0.25e-2, --4
  LDT f32 %v3, src[%g0, %g1 + 1], src[i * 8 + j, 0]
  STT %v3.1, dst[%g0 * 2 * k + %g1]
  XFER @0x100, @64, @src, @dst+32
  VFMA bf16 {%v0, %v1, %v2}, %v4.0, %p1
  SELR %p0, alpha, beta
  SYNC
loop:
  IDLE
inner:
  .align 16
  BRZ %g1, loop
  CVT_I8 i8 %v5, %v6
  HALT
.code
  RSUM %v7
