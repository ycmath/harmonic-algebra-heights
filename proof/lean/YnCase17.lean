import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b34 : Data where
  k := 2
  l := 3
  a := ![2,2]
  q := ![2,7]
  p := ![0,1,1]
  w := ![1,1,1]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b34_types : List Shape := [⟨2,2,1⟩,⟨2,7,2⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩]
theorem b34_input : inputs b34=b34_types := by decide +kernel
theorem b34_head : moved b34_types = (0x7d200000000000000000000084afffffffffffffffffffffffefffffffffffffffffffff988fffffffffffffffffffff9e3fffffffffffffffffffffd61ffffffffffffffffffffff4affffffffffffffffffffffd2fffffffffffffffffffffff7000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b34_input (by decide +kernel)
theorem b34_tail : more b34_types = 0x200000000000000000000000e00000000000000000000008700000000000000000000010c0000000000000000000000a8000000000000000000000379000000000000000000000ac80000000000000000000014ab000000000000000000001110 := fast_more b34_input (by decide +kernel)
def rec34 : Record :=
  ⟨b34,1,b34_types,_,_,b34_input,b34_head,b34_tail⟩

def b35 : Data where
  k := 2
  l := 3
  a := ![2,2]
  q := ![2,7]
  p := ![0,1,1]
  w := ![2,1,1]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b35_types : List Shape := [⟨2,2,2⟩,⟨2,7,2⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩]
theorem b35_input : inputs b35=b35_types := by decide +kernel
theorem b35_head : moved b35_types = (0x4bb00000000000000000000061c00000000000000000000018efffffffffffffffffffffc5dfffffffffffffffffffffb16fffffffffffffffffffffd32ffffffffffffffffffffff27ffffffffffffffffffffffd2fffffffffffffffffffffff7000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b35_input (by decide +kernel)
theorem b35_tail : more b35_types = 0x190000000000000000000000780000000000000000000000dd00000000000000000000016800000000000000000000048a0000000000000000000009b0000000000000000000000e31000000000000000000000a10 := fast_more b35_input (by decide +kernel)
def rec35 : Record :=
  ⟨b35,2,b35_types,_,_,b35_input,b35_head,b35_tail⟩

end Persist.Twelve.Read
