import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b02 : Data where
  k := 1
  l := 1
  a := ![4]
  q := ![4]
  p := ![0]
  w := ![4]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b02_types : List Shape := [⟨4,4,4⟩,⟨4,1,0⟩]
theorem b02_input : inputs b02=b02_types := by decide +kernel
theorem b02_head : moved b02_types = (0x3700000000000000000000001a000000000000000000000004000000000000000000000017fffffffffffffffffffffff0ffffffffffffffffffffffe4ffffffffffffffffffffffe1ffffffffffffffffffffffe3fffffffffffffffffffffff7000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b02_input (by decide +kernel)
theorem b02_tail : more b02_types = 0x900000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000001e00000000000000000000001500000000000000000000000000000000000000000000004800000000000000000000000000000000000000000000000000000000000000000000004e := fast_more b02_input (by decide +kernel)
def rec02 : Record :=
  ⟨b02,-1,b02_types,_,_,b02_input,b02_head,b02_tail⟩

def b03 : Data where
  k := 1
  l := 2
  a := ![4]
  q := ![2]
  p := ![0,0]
  w := ![1,1]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b03_types : List Shape := [⟨4,2,2⟩,⟨1,1,0⟩,⟨1,1,0⟩]
theorem b03_input : inputs b03=b03_types := by decide +kernel
theorem b03_head : moved b03_types = (0x2cb00000000000000000000006dffffffffffffffffffffff60ffffffffffffffffffffff48ffffffffffffffffffffff48ffffffffffffffffffffff6affffffffffffffffffffff94ffffffffffffffffffffffdafffffffffffffffffffffff9000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b03_input (by decide +kernel)
theorem b03_tail : more b03_types = 0x500000000000000000000000500000000000000000000000000000000000000000000007e00000000000000000000007e00000000000000000000014a000000000000000000000000000000000000000000000000000000000000000000000555 := fast_more b03_input (by decide +kernel)
def rec03 : Record :=
  ⟨b03,-1,b03_types,_,_,b03_input,b03_head,b03_tail⟩

end Persist.Twelve.Read
