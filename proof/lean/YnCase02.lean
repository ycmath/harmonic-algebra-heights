import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b04 : Data where
  k := 1
  l := 2
  a := ![4]
  q := ![4]
  p := ![0,0]
  w := ![2,2]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b04_types : List Shape := [⟨4,4,4⟩,⟨2,1,0⟩,⟨2,1,0⟩]
theorem b04_input : inputs b04=b04_types := by decide +kernel
theorem b04_head : moved b04_types = (0x3700000000000000000000006200000000000000000000005d000000000000000000000030ffffffffffffffffffffffd7ffffffffffffffffffffff8fffffffffffffffffffffffa0ffffffffffffffffffffffd7fffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b04_input (by decide +kernel)
theorem b04_tail : more b04_types = 0x300000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000f00000000000000000000002a00000000000000000000004500000000000000000000005c00000000000000000000007800000000000000000000006c00000000000000000000006e00000000000000000000004e := fast_more b04_input (by decide +kernel)
def rec04 : Record :=
  ⟨b04,-1,b04_types,_,_,b04_input,b04_head,b04_tail⟩

def b05 : Data where
  k := 1
  l := 3
  a := ![4]
  q := ![4]
  p := ![0,0,0]
  w := ![1,1,2]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b05_types : List Shape := [⟨4,4,4⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩]
theorem b05_input : inputs b05=b05_types := by decide +kernel
theorem b05_head : moved b05_types = (0x2cb0000000000000000000001b7ffffffffffffffffffffffe4fffffffffffffffffffffeedfffffffffffffffffffffe7ffffffffffffffffffffffef1ffffffffffffffffffffff71ffffffffffffffffffffffcefffffffffffffffffffffff7000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b05_input (by decide +kernel)
theorem b05_tail : more b05_types = 0x500000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000a00000000000000000000004b0000000000000000000000a60000000000000000000000a10000000000000000000001c800000000000000000000014a0000000000000000000002cb000000000000000000000555 := fast_more b05_input (by decide +kernel)
def rec05 : Record :=
  ⟨b05,1,b05_types,_,_,b05_input,b05_head,b05_tail⟩

end Persist.Twelve.Read
