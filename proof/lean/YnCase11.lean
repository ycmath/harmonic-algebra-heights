import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b22 : Data where
  k := 2
  l := 2
  a := ![2,2]
  q := ![2,7]
  p := ![0,1]
  w := ![1,2]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b22_types : List Shape := [⟨2,2,1⟩,⟨2,7,2⟩,⟨1,1,0⟩,⟨2,1,0⟩]
theorem b22_input : inputs b22=b22_types := by decide +kernel
theorem b22_head : moved b22_types = (0xdc0000000000000000000001fd0000000000000000000001beffffffffffffffffffffffe2fffffffffffffffffffffe1dfffffffffffffffffffffe3affffffffffffffffffffff57ffffffffffffffffffffffdbfffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b22_input (by decide +kernel)
theorem b22_tail : more b22_types = 0x500000000000000000000001700000000000000000000005100000000000000000000007200000000000000000000011100000000000000000000027d00000000000000000000038c00000000000000000000033900000000000000000000016c := fast_more b22_input (by decide +kernel)
def rec22 : Record :=
  ⟨b22,2,b22_types,_,_,b22_input,b22_head,b22_tail⟩

def b23 : Data where
  k := 2
  l := 2
  a := ![2,2]
  q := ![2,7]
  p := ![0,1]
  w := ![2,2]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b23_types : List Shape := [⟨2,2,2⟩,⟨2,7,2⟩,⟨2,1,0⟩,⟨2,1,0⟩]
theorem b23_input : inputs b23=b23_types := by decide +kernel
theorem b23_head : moved b23_types = (0x7d00000000000000000000014000000000000000000000015f000000000000000000000069fffffffffffffffffffffefdfffffffffffffffffffffe6dffffffffffffffffffffff39ffffffffffffffffffffffdbfffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b23_input (by decide +kernel)
theorem b23_tail : more b23_types = 0x1b00000000000000000000003400000000000000000000008e0000000000000000000001450000000000000000000002200000000000000000000002760000000000000000000001f40000000000000000000000cb := fast_more b23_input (by decide +kernel)
def rec23 : Record :=
  ⟨b23,1,b23_types,_,_,b23_input,b23_head,b23_tail⟩

end Persist.Twelve.Read
