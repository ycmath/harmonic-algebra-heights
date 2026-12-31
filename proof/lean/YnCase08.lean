import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b16 : Data where
  k := 2
  l := 2
  a := ![1,3]
  q := ![1,5]
  p := ![1,1]
  w := ![1,2]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b16_types : List Shape := [⟨1,1,0⟩,⟨3,5,3⟩,⟨1,1,0⟩,⟨2,1,0⟩]
theorem b16_input : inputs b16=b16_types := by decide +kernel
theorem b16_head : moved b16_types = (0x2cb0000000000000000000001b80000000000000000000000b6fffffffffffffffffffffea7fffffffffffffffffffffe43fffffffffffffffffffffeaaffffffffffffffffffffff63ffffffffffffffffffffffd2fffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b16_input (by decide +kernel)
theorem b16_tail : more b16_types = 0x10000000000000000000000020000000000000000000000160000000000000000000000380000000000000000000000b50000000000000000000000e70000000000000000000001500000000000000000000003390000000000000000000002cb000000000000000000000555 := fast_more b16_input (by decide +kernel)
def rec16 : Record :=
  ⟨b16,1,b16_types,_,_,b16_input,b16_head,b16_tail⟩

def b17 : Data where
  k := 2
  l := 2
  a := ![2,2]
  q := ![2,2]
  p := ![0,1]
  w := ![1,1]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b17_types : List Shape := [⟨2,2,1⟩,⟨2,2,1⟩,⟨1,1,0⟩,⟨1,1,0⟩]
theorem b17_input : inputs b17=b17_types := by decide +kernel
theorem b17_head : moved b17_types = (0x2cb0000000000000000000004a600000000000000000000014ffffffffffffffffffffffd0efffffffffffffffffffffc7afffffffffffffffffffffe57ffffffffffffffffffffff88ffffffffffffffffffffffdbfffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b17_input (by decide +kernel)
theorem b17_tail : more b17_types = 0x200000000000000000000000900000000000000000000006400000000000000000000008200000000000000000000001700000000000000000000019a00000000000000000000060c000000000000000000000974000000000000000000000555 := fast_more b17_input (by decide +kernel)
def rec17 : Record :=
  ⟨b17,1,b17_types,_,_,b17_input,b17_head,b17_tail⟩

end Persist.Twelve.Read
