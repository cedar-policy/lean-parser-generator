; every declaration section
.arch tessel9
.unit 2
.entry kernel_main
.buffers {
  inp : f32 [4, 128],
  wts : bf16 [128, 256] @0x4000,
  bias : f16 [256] @512,
  flag : u8 []
}
.params { scale : f32 [1] }
.temps {}
.consts {
  lut : i32 [4] = {0, 1, -2, 0x3},
  pi : f64 [] = 3.14159,
  tag : u8 [] = "tile"
}
.layout {
  tiles = [[0, 1], [2, 3]],
  empty = [],
  single = [[7]]
}
.groups { [0, 1, 2], [3], [] }
.settings {
  depth = 8,
  offset = -16,
  mask = 0xff,
  rate = 1.5e-3,
  style = eager,
  title = "main loop",
  lanes = {1, 2, {3, 4}, wide}
}
.links { ring : a + b + c, solo : d }
.code
  IDLE
