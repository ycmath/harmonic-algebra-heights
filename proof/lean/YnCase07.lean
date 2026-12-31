import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b14 : Data where
  k := 2
  l := 2
  a := ![1,3]
  q := ![1,2]
  p := ![1,1]
  w := ![1,1]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b14_types : List Shape := [⟨1,1,0⟩,⟨3,2,2⟩,⟨1,1,0⟩,⟨1,1,0⟩]
theorem b14_input : inputs b14=b14_types := by decide +kernel
theorem b14_head : moved b14_types = (0x7d200000000000000000000004d00000000000000000000008cfffffffffffffffffffffc31fffffffffffffffffffffd63fffffffffffffffffffffe72ffffffffffffffffffffff77ffffffffffffffffffffffdafffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b14_input (by decide +kernel)
theorem b14_tail : more b14_types = 0x100000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000001b0000000000000000000000010000000000000000000000fc0000000000000000000000b600000000000000000000000000000000000000000000081f000000000000000000000000000000000000000000001110 := fast_more b14_input (by decide +kernel)
def rec14 : Record :=
  ⟨b14,-3,b14_types,_,_,b14_input,b14_head,b14_tail⟩

def b15 : Data where
  k := 2
  l := 2
  a := ![1,3]
  q := ![1,3]
  p := ![1,1]
  w := ![1,2]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b15_types : List Shape := [⟨1,1,0⟩,⟨3,3,3⟩,⟨1,1,0⟩,⟨2,1,0⟩]
theorem b15_input : inputs b15=b15_types := by decide +kernel
theorem b15_head : moved b15_types = (0x2cb0000000000000000000001b80000000000000000000000b6fffffffffffffffffffffecafffffffffffffffffffffe39fffffffffffffffffffffe99ffffffffffffffffffffff5affffffffffffffffffffffd3fffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b15_input (by decide +kernel)
theorem b15_tail : more b15_types = 0x100000000000000000000000100000000000000000000001600000000000000000000002a0000000000000000000000c900000000000000000000010a0000000000000000000001ce0000000000000000000003390000000000000000000002cb000000000000000000000555 := fast_more b15_input (by decide +kernel)
def rec15 : Record :=
  ⟨b15,-1,b15_types,_,_,b15_input,b15_head,b15_tail⟩

end Persist.Twelve.Read
