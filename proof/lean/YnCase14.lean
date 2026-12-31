import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b28 : Data where
  k := 2
  l := 3
  a := ![2,2]
  q := ![2,2]
  p := ![0,0,1]
  w := ![1,1,2]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b28_types : List Shape := [⟨2,2,2⟩,⟨2,2,2⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩]
theorem b28_input : inputs b28=b28_types := by decide +kernel
theorem b28_head : moved b28_types = (0x77e000000000000000000000833ffffffffffffffffffffffe4fffffffffffffffffffff9dbfffffffffffffffffffffa2bfffffffffffffffffffffd56ffffffffffffffffffffff3fffffffffffffffffffffffd2fffffffffffffffffffffff7000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b28_input (by decide +kernel)
theorem b28_tail : more b28_types = 0x140000000000000000000000870000000000000000000000e70000000000000000000000b400000000000000000000034c000000000000000000000b0c00000000000000000000167a00000000000000000000118e := fast_more b28_input (by decide +kernel)
def rec28 : Record :=
  ⟨b28,-1,b28_types,_,_,b28_input,b28_head,b28_tail⟩

def b29 : Data where
  k := 2
  l := 3
  a := ![2,2]
  q := ![2,2]
  p := ![0,1,1]
  w := ![1,1,1]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b29_types : List Shape := [⟨2,2,1⟩,⟨2,2,2⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩]
theorem b29_input : inputs b29=b29_types := by decide +kernel
theorem b29_head : moved b29_types = (0xc24000000000000000000000a9cfffffffffffffffffffffcd2fffffffffffffffffffff66afffffffffffffffffffff933fffffffffffffffffffffda3ffffffffffffffffffffff5effffffffffffffffffffffd2fffffffffffffffffffffff7000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b29_input (by decide +kernel)
theorem b29_tail : more b29_types = 0x100000000000000000000000a00000000000000000000009300000000000000000000013b00000000000000000000000a000000000000000000000128000000000000000000000a52000000000000000000001fb2000000000000000000001d34 := fast_more b29_input (by decide +kernel)
def rec29 : Record :=
  ⟨b29,1,b29_types,_,_,b29_input,b29_head,b29_tail⟩

end Persist.Twelve.Read
