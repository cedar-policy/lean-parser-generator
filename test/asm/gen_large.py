#!/usr/bin/env python3
# Copyright Cedar Contributors
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#      https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Writes a large `asm` input: a few declaration sections, then one `.code` section of about
the requested size. The same seed and size give the same bytes."""
import argparse
import os
import random

HEADER = """.arch tessel9
.unit 0
.entry kernel_main
.buffers {
  inp : f32 [4, 128],
  wts : bf16 [128, 256] @0x4000,
  outp : f32 [4, 256] @0x8000
}
.params { scale : f32 [1], shift : f32 [1] }
.consts { lut : i32 [4] = {0, 1, -2, 0x3} }
.layout { tiles = [[0, 1], [2, 3]] }
.groups { [0, 1], [2, 3] }
.settings { depth = 8, style = eager, rate = 1.5e-3 }
.links { ring : a + b + c }
.code
"""

OPCODES = ["VADD", "VMUL", "VFMA", "VMAX", "LDT", "STT", "MOVI", "MOVR", "BRZ", "JMP",
           "SYNC", "IDLE", "XFER", "RSUM", "CVT", "SHL", "SELR"]
TYPES = ["f32", "bf16", "f16", "i32", "u8"]
NAMES = ["inp", "wts", "outp", "i", "j", "k", "acc"]


def operand(r):
    k = r.randrange(16)
    if k < 4:
        return "%%g%d" % r.randrange(32)
    if k < 7:
        return "%%v%d" % r.randrange(64)
    if k == 7:
        return "%%v%d.%d" % (r.randrange(64), r.randrange(4))
    if k == 8:
        return "%%p%d" % r.randrange(8)
    if k == 9:
        return r.choice(["@0x%x" % r.randrange(1 << 20), "@%d" % r.randrange(4096),
                         "@%s+%d" % (r.choice(NAMES[:3]), 4 * r.randrange(64))])
    if k == 10:
        return str(r.randrange(1 << 16))
    if k == 11:
        return r.choice(["0x%x" % r.randrange(1 << 32), "0b" + bin(r.randrange(1, 256))[2:],
                         "-%d" % r.randrange(100), "%d.%d" % (r.randrange(10), r.randrange(1000)),
                         "%d.%de-%d" % (r.randrange(10), r.randrange(100), r.randrange(10))])
    if k == 12:
        return r.choice(NAMES)
    if k == 13:
        return "{%%v%d, %%v%d}" % (r.randrange(64), r.randrange(64))
    ixs = ["%%g%d" % r.randrange(32), "%%g%d + %d" % (r.randrange(32), r.randrange(16)),
           "i * %d + j" % r.randrange(1, 9)]
    return "%s[%s]" % (r.choice(NAMES[:3]), ", ".join(r.sample(ixs, r.randrange(1, 3))))


def entry(r, n):
    if n % 20 == 0:
        return "blk_%d:\n" % (n // 20)
    if n % 97 == 0:
        return "  .mark %d\n" % n
    if n % 211 == 0:
        return "  .align 16\n"
    op = r.choice(OPCODES)
    if op in ("SYNC", "IDLE"):
        return "  %s\n" % op
    ty = (" " + r.choice(TYPES)) if r.randrange(3) == 0 else ""
    args = ", ".join(operand(r) for _ in range(r.randrange(1, 4)))
    return "  %s%s %s\n" % (op, ty, args)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--size-mb", type=float, required=True)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    r = random.Random(a.seed)
    target = int(a.size_mb * 1000 * 1000)
    d = os.path.dirname(a.out)
    if d:
        os.makedirs(d, exist_ok=True)
    with open(a.out, "w") as f:
        f.write(HEADER)
        size = len(HEADER)
        n = 0
        chunk = []
        while size < target:
            e = entry(r, n)
            chunk.append(e)
            size += len(e)
            n += 1
            if len(chunk) == 10000:
                f.write("".join(chunk))
                chunk = []
        f.write("".join(chunk))


if __name__ == "__main__":
    main()
