import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b10 : Data where
  k := 2
  l := 1
  a := ![1,3]
  q := ![1,5]
  p := ![1]
  w := ![3]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b10_types : List Shape := [⟨1,1,0⟩,⟨3,5,3⟩,⟨3,1,0⟩]
theorem b10_input : inputs b10=b10_types := by decide +kernel
theorem b10_head : moved b10_types = (0xdc00000000000000000000004100000000000000000000008effffffffffffffffffffffb0ffffffffffffffffffffffb9ffffffffffffffffffffff75ffffffffffffffffffffffa5ffffffffffffffffffffffd3fffffffffffffffffffffff9000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b10_input (by decide +kernel)
theorem b10_tail : more b10_types = 0x140000000000000000000000280000000000000000000000380000000000000000000000a800000000000000000000000000000000000000000000014a00000000000000000000000000000000000000000000016c := fast_more b10_input (by decide +kernel)
def rec10 : Record :=
  ⟨b10,1,b10_types,_,_,b10_input,b10_head,b10_tail⟩

def b11 : Data where
  k := 2
  l := 1
  a := ![2,2]
  q := ![1,2]
  p := ![1]
  w := ![1]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b11_types : List Shape := [⟨2,1,0⟩,⟨2,2,1⟩,⟨1,1,0⟩]
theorem b11_input : inputs b11=b11_types := by decide +kernel
theorem b11_head : moved b11_types = (0xdc0000000000000000000001850000000000000000000000dfffffffffffffffffffffff81fffffffffffffffffffffeb3ffffffffffffffffffffff09ffffffffffffffffffffffa1ffffffffffffffffffffffe3fffffffffffffffffffffff9000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b11_input (by decide +kernel)
theorem b11_tail : more b11_types = 0x200000000000000000000000a0000000000000000000000340000000000000000000000440000000000000000000000460000000000000000000000e80000000000000000000001d000000000000000000000025d00000000000000000000016c := fast_more b11_input (by decide +kernel)
def rec11 : Record :=
  ⟨b11,-3,b11_types,_,_,b11_input,b11_head,b11_tail⟩

end Persist.Twelve.Read
