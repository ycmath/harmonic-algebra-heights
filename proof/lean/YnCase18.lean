import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b36 : Data where
  k := 2
  l := 3
  a := ![2,2]
  q := ![4,4]
  p := ![0,0,1]
  w := ![1,1,2]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b36_types : List Shape := [⟨2,4,2⟩,⟨2,4,2⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩]
theorem b36_input : inputs b36=b36_types := by decide +kernel
theorem b36_head : moved b36_types = (0x2cb00000000000000000000044c0000000000000000000002acfffffffffffffffffffffe6ffffffffffffffffffffffbdefffffffffffffffffffffd11ffffffffffffffffffffff10ffffffffffffffffffffffd2fffffffffffffffffffffff7000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b36_input (by decide +kernel)
theorem b36_tail : more b36_types = 0x1e0000000000000000000000690000000000000000000000c90000000000000000000002030000000000000000000005be0000000000000000000008b8000000000000000000000861000000000000000000000555 := fast_more b36_input (by decide +kernel)
def rec36 : Record :=
  ⟨b36,-1,b36_types,_,_,b36_input,b36_head,b36_tail⟩

def b37 : Data where
  k := 2
  l := 4
  a := ![2,2]
  q := ![2,3]
  p := ![0,0,1,1]
  w := ![1,1,1,1]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b37_types : List Shape := [⟨2,2,2⟩,⟨2,3,2⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩]
theorem b37_input : inputs b37=b37_types := by decide +kernel
theorem b37_head : moved b37_types = (0x1c6a00000000000000000000109bfffffffffffffffffffff64bffffffffffffffffffffecf4fffffffffffffffffffff478fffffffffffffffffffffc62ffffffffffffffffffffff1dffffffffffffffffffffffc8fffffffffffffffffffffff6000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b37_input (by decide +kernel)
theorem b37_tail : more b37_types = 0x150000000000000000000000bd0000000000000000000002290000000000000000000000070000000000000000000002ed0000000000000000000016670000000000000000000041b1000000000000000000004cc2 := fast_more b37_input (by decide +kernel)
def rec37 : Record :=
  ⟨b37,1,b37_types,_,_,b37_input,b37_head,b37_tail⟩

end Persist.Twelve.Read
