import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b32 : Data where
  k := 2
  l := 3
  a := ![2,2]
  q := ![2,4]
  p := ![0,1,1]
  w := ![1,1,1]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b32_types : List Shape := [⟨2,2,1⟩,⟨2,4,2⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩]
theorem b32_input : inputs b32=b32_types := by decide +kernel
theorem b32_head : moved b32_types = (0x7d200000000000000000000084b000000000000000000000036fffffffffffffffffffff978fffffffffffffffffffff9befffffffffffffffffffffd5dffffffffffffffffffffff4bffffffffffffffffffffffd2fffffffffffffffffffffff7000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b32_input (by decide +kernel)
theorem b32_tail : more b32_types = 0x200000000000000000000000e00000000000000000000008500000000000000000000010100000000000000000000007e0000000000000000000003fe000000000000000000000bc40000000000000000000014ab000000000000000000001110 := fast_more b32_input (by decide +kernel)
def rec32 : Record :=
  ⟨b32,-2,b32_types,_,_,b32_input,b32_head,b32_tail⟩

def b33 : Data where
  k := 2
  l := 3
  a := ![2,2]
  q := ![2,4]
  p := ![0,1,1]
  w := ![2,1,1]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b33_types : List Shape := [⟨2,2,2⟩,⟨2,4,2⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩]
theorem b33_input : inputs b33=b33_types := by decide +kernel
theorem b33_head : moved b33_types = (0x4bb00000000000000000000061c0000000000000000000001b6fffffffffffffffffffffc59fffffffffffffffffffffaf6fffffffffffffffffffffd2dffffffffffffffffffffff28ffffffffffffffffffffffd2fffffffffffffffffffffff7000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b33_input (by decide +kernel)
theorem b33_tail : more b33_types = 0x190000000000000000000000780000000000000000000000ce000000000000000000000159000000000000000000000502000000000000000000000a56000000000000000000000e31000000000000000000000a10 := fast_more b33_input (by decide +kernel)
def rec33 : Record :=
  ⟨b33,6,b33_types,_,_,b33_input,b33_head,b33_tail⟩

end Persist.Twelve.Read
