import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b08 : Data where
  k := 2
  l := 1
  a := ![1,3]
  q := ![1,2]
  p := ![1]
  w := ![3]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b08_types : List Shape := [⟨1,1,0⟩,⟨3,2,3⟩,⟨3,1,0⟩]
theorem b08_input : inputs b08=b08_types := by decide +kernel
theorem b08_head : moved b08_types = (0xdc0000000000000000000000950000000000000000000000a9ffffffffffffffffffffffb9ffffffffffffffffffffff69ffffffffffffffffffffff51ffffffffffffffffffffff9bffffffffffffffffffffffd9fffffffffffffffffffffff9000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b08_input (by decide +kernel)
theorem b08_tail : more b08_types = 0x1400000000000000000000001e00000000000000000000004c00000000000000000000008400000000000000000000007a0000000000000000000001820000000000000000000000a500000000000000000000016c := fast_more b08_input (by decide +kernel)
def rec08 : Record :=
  ⟨b08,-1,b08_types,_,_,b08_input,b08_head,b08_tail⟩

def b09 : Data where
  k := 2
  l := 1
  a := ![1,3]
  q := ![1,3]
  p := ![1]
  w := ![3]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b09_types : List Shape := [⟨1,1,0⟩,⟨3,3,3⟩,⟨3,1,0⟩]
theorem b09_input : inputs b09=b09_types := by decide +kernel
theorem b09_head : moved b09_types = (0xdc00000000000000000000004100000000000000000000008effffffffffffffffffffffc4ffffffffffffffffffffffb3ffffffffffffffffffffff6effffffffffffffffffffff9dffffffffffffffffffffffd4fffffffffffffffffffffff9000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b09_input (by decide +kernel)
theorem b09_tail : more b09_types = 0x1400000000000000000000001e00000000000000000000004c0000000000000000000000a800000000000000000000003800000000000000000000014a00000000000000000000000000000000000000000000016c := fast_more b09_input (by decide +kernel)
def rec09 : Record :=
  ⟨b09,-2,b09_types,_,_,b09_input,b09_head,b09_tail⟩

end Persist.Twelve.Read
