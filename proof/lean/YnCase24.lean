import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b48 : Data where
  k := 4
  l := 0
  a := ![1,1,1,1]
  q := ![1,1,1,1]
  p := ![]
  w := ![]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b48_types : List Shape := [⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩]
theorem b48_input : inputs b48=b48_types := by decide +kernel
theorem b48_head : moved b48_types = (0x138cfffffffffffffffffffffee1fffffffffffffffffffff9aefffffffffffffffffffff8a3fffffffffffffffffffffcdafffffffffffffffffffffefdffffffffffffffffffffff90ffffffffffffffffffffffdbfffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b48_input (by decide +kernel)
theorem b48_tail : more b48_types = 0x1ce000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003058 := fast_more b48_input (by decide +kernel)
def rec48 : Record :=
  ⟨b48,-1,b48_types,_,_,b48_input,b48_head,b48_tail⟩

end Persist.Twelve.Read
