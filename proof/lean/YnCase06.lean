import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b12 : Data where
  k := 2
  l := 1
  a := ![2,2]
  q := ![1,4]
  p := ![1]
  w := ![2]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b12_types : List Shape := [⟨2,1,0⟩,⟨2,4,2⟩,⟨2,1,0⟩]
theorem b12_input : inputs b12=b12_types := by decide +kernel
theorem b12_head : moved b12_types = (0x370000000000000000000000860000000000000000000000b3000000000000000000000068ffffffffffffffffffffffa6ffffffffffffffffffffff23ffffffffffffffffffffff7effffffffffffffffffffffe3fffffffffffffffffffffff9000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b12_input (by decide +kernel)
theorem b12_tail : more b12_types = 0x1200000000000000000000001e00000000000000000000004b00000000000000000000009e0000000000000000000000f00000000000000000000000ed0000000000000000000000a500000000000000000000004e := fast_more b12_input (by decide +kernel)
def rec12 : Record :=
  ⟨b12,1,b12_types,_,_,b12_input,b12_head,b12_tail⟩

def b13 : Data where
  k := 2
  l := 1
  a := ![2,2]
  q := ![1,7]
  p := ![1]
  w := ![2]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b13_types : List Shape := [⟨2,1,0⟩,⟨2,7,2⟩,⟨2,1,0⟩]
theorem b13_input : inputs b13=b13_types := by decide +kernel
theorem b13_head : moved b13_types = (0x370000000000000000000000860000000000000000000000a9000000000000000000000060ffffffffffffffffffffffb4ffffffffffffffffffffff28ffffffffffffffffffffff7dffffffffffffffffffffffe3fffffffffffffffffffffff9000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b13_input (by decide +kernel)
theorem b13_tail : more b13_types = 0x1200000000000000000000001e0000000000000000000000540000000000000000000000960000000000000000000000d20000000000000000000000d80000000000000000000000a500000000000000000000004e := fast_more b13_input (by decide +kernel)
def rec13 : Record :=
  ⟨b13,1,b13_types,_,_,b13_input,b13_head,b13_tail⟩

end Persist.Twelve.Read
