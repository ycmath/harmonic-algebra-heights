import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b00 : Data where
  k := 1
  l := 0
  a := ![4]
  q := ![1]
  p := ![]
  w := ![]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b00_types : List Shape := [⟨4,1,0⟩]
theorem b00_input : inputs b00=b00_types := by decide +kernel
theorem b00_head : moved b00_types = (0x3700000000000000000000001a000000000000000000000004000000000000000000000002ffffffffffffffffffffffecffffffffffffffffffffffeaffffffffffffffffffffffe7ffffffffffffffffffffffedfffffffffffffffffffffffa000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b00_input (by decide +kernel)
theorem b00_tail : more b00_types = 0x300000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000a00000000000000000000001500000000000000000000000000000000000000000000002400000000000000000000000000000000000000000000000000000000000000000000004e := fast_more b00_input (by decide +kernel)
def rec00 : Record :=
  ⟨b00,2,b00_types,_,_,b00_input,b00_head,b00_tail⟩

def b01 : Data where
  k := 1
  l := 1
  a := ![4]
  q := ![2]
  p := ![0]
  w := ![2]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b01_types : List Shape := [⟨4,2,2⟩,⟨2,1,0⟩]
theorem b01_input : inputs b01=b01_types := by decide +kernel
theorem b01_head : moved b01_types = (0x3700000000000000000000003e00000000000000000000002600000000000000000000000dffffffffffffffffffffffebffffffffffffffffffffffcbffffffffffffffffffffffc3ffffffffffffffffffffffe0fffffffffffffffffffffffa000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b01_input (by decide +kernel)
theorem b01_tail : more b01_types = 0x300000000000000000000000600000000000000000000001000000000000000000000002c00000000000000000000003400000000000000000000003900000000000000000000002400000000000000000000003700000000000000000000004e := fast_more b01_input (by decide +kernel)
def rec01 : Record :=
  ⟨b01,1,b01_types,_,_,b01_input,b01_head,b01_tail⟩

end Persist.Twelve.Read
