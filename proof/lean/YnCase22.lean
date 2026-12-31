import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b44 : Data where
  k := 3
  l := 1
  a := ![1,1,2]
  q := ![1,1,2]
  p := ![2]
  w := ![2]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b44_types : List Shape := [⟨1,1,0⟩,⟨1,1,0⟩,⟨2,2,2⟩,⟨2,1,0⟩]
theorem b44_input : inputs b44=b44_types := by decide +kernel
theorem b44_head : moved b44_types = (0x4bb00000000000000000000042bffffffffffffffffffffffbefffffffffffffffffffffcb7fffffffffffffffffffffcd4fffffffffffffffffffffe79ffffffffffffffffffffff7effffffffffffffffffffffdbfffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b44_input (by decide +kernel)
theorem b44_tail : more b44_types = 0xa0000000000000000000000500000000000000000000000b000000000000000000000005000000000000000000000014c0000000000000000000003e0000000000000000000000976000000000000000000000a10 := fast_more b44_input (by decide +kernel)
def rec44 : Record :=
  ⟨b44,1,b44_types,_,_,b44_input,b44_head,b44_tail⟩

def b45 : Data where
  k := 3
  l := 1
  a := ![1,1,2]
  q := ![1,1,4]
  p := ![2]
  w := ![2]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b45_types : List Shape := [⟨1,1,0⟩,⟨1,1,0⟩,⟨2,4,2⟩,⟨2,1,0⟩]
theorem b45_input : inputs b45=b45_types := by decide +kernel
theorem b45_head : moved b45_types = (0x2cb000000000000000000000302000000000000000000000109fffffffffffffffffffffe40fffffffffffffffffffffd4cfffffffffffffffffffffe57ffffffffffffffffffffff6effffffffffffffffffffffdbfffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b45_input (by decide +kernel)
theorem b45_tail : more b45_types = 0xf00000000000000000000004600000000000000000000009200000000000000000000009b00000000000000000000023e00000000000000000000045c000000000000000000000596000000000000000000000555 := fast_more b45_input (by decide +kernel)
def rec45 : Record :=
  ⟨b45,-4,b45_types,_,_,b45_input,b45_head,b45_tail⟩

end Persist.Twelve.Read
