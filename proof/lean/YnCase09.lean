import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b18 : Data where
  k := 2
  l := 2
  a := ![2,2]
  q := ![2,2]
  p := ![0,1]
  w := ![1,2]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b18_types : List Shape := [⟨2,2,1⟩,⟨2,2,2⟩,⟨1,1,0⟩,⟨2,1,0⟩]
theorem b18_input : inputs b18=b18_types := by decide +kernel
theorem b18_head : moved b18_types = (0x1a40000000000000000000003250000000000000000000001a6fffffffffffffffffffffeb1fffffffffffffffffffffd5afffffffffffffffffffffe41ffffffffffffffffffffff6cffffffffffffffffffffffdbfffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b18_input (by decide +kernel)
theorem b18_tail : more b18_types = 0x400000000000000000000001600000000000000000000005800000000000000000000006c0000000000000000000000a60000000000000000000002500000000000000000000004f9000000000000000000000614000000000000000000000310 := fast_more b18_input (by decide +kernel)
def rec18 : Record :=
  ⟨b18,-3,b18_types,_,_,b18_input,b18_head,b18_tail⟩

def b19 : Data where
  k := 2
  l := 2
  a := ![2,2]
  q := ![2,3]
  p := ![0,1]
  w := ![1,2]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b19_types : List Shape := [⟨2,2,1⟩,⟨2,3,2⟩,⟨1,1,0⟩,⟨2,1,0⟩]
theorem b19_input : inputs b19=b19_types := by decide +kernel
theorem b19_head : moved b19_types = (0xdc000000000000000000000235000000000000000000000207ffffffffffffffffffffffb6fffffffffffffffffffffdcbfffffffffffffffffffffe30ffffffffffffffffffffff5effffffffffffffffffffffdbfffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b19_input (by decide +kernel)
theorem b19_tail : more b19_types = 0x600000000000000000000001f0000000000000000000000500000000000000000000000620000000000000000000000f00000000000000000000002d800000000000000000000046b0000000000000000000003b100000000000000000000016c := fast_more b19_input (by decide +kernel)
def rec19 : Record :=
  ⟨b19,-1,b19_types,_,_,b19_input,b19_head,b19_tail⟩

end Persist.Twelve.Read
