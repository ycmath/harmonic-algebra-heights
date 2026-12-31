import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b42 : Data where
  k := 3
  l := 0
  a := ![1,1,2]
  q := ![1,1,1]
  p := ![]
  w := ![]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b42_types : List Shape := [⟨1,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩]
theorem b42_input : inputs b42=b42_types := by decide +kernel
theorem b42_head : moved b42_types = (0x2cb0000000000000000000001b7ffffffffffffffffffffffe4fffffffffffffffffffffe6ffffffffffffffffffffffe71ffffffffffffffffffffff2dffffffffffffffffffffffaaffffffffffffffffffffffe3fffffffffffffffffffffff9000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b42_input (by decide +kernel)
theorem b42_tail : more b42_types = 0x500000000000000000000002300000000000000000000008300000000000000000000002300000000000000000000007e00000000000000000000014a0000000000000000000002cb000000000000000000000555 := fast_more b42_input (by decide +kernel)
def rec42 : Record :=
  ⟨b42,-1,b42_types,_,_,b42_input,b42_head,b42_tail⟩

def b43 : Data where
  k := 3
  l := 1
  a := ![1,1,2]
  q := ![1,1,2]
  p := ![2]
  w := ![1]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b43_types : List Shape := [⟨1,1,0⟩,⟨1,1,0⟩,⟨2,2,1⟩,⟨1,1,0⟩]
theorem b43_input : inputs b43=b43_types := by decide +kernel
theorem b43_head : moved b43_types = (0x7d2000000000000000000000532fffffffffffffffffffffdd6fffffffffffffffffffffabdfffffffffffffffffffffc4efffffffffffffffffffffeb1ffffffffffffffffffffff90ffffffffffffffffffffffdbfffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b43_input (by decide +kernel)
theorem b43_tail : more b43_types = 0x100000000000000000000004d0000000000000000000000fc00000000000000000000000100000000000000000000004d0000000000000000000002ca000000000000000000000cd9000000000000000000001110 := fast_more b43_input (by decide +kernel)
def rec43 : Record :=
  ⟨b43,-1,b43_types,_,_,b43_input,b43_head,b43_tail⟩

end Persist.Twelve.Read
