import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b46 : Data where
  k := 3
  l := 1
  a := ![1,1,2]
  q := ![1,1,7]
  p := ![2]
  w := ![2]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b46_types : List Shape := [⟨1,1,0⟩,⟨1,1,0⟩,⟨2,7,2⟩,⟨2,1,0⟩]
theorem b46_input : inputs b46=b46_types := by decide +kernel
theorem b46_head : moved b46_types = (0x2cb0000000000000000000003020000000000000000000000e6fffffffffffffffffffffe45fffffffffffffffffffffd67fffffffffffffffffffffe5bffffffffffffffffffffff6dffffffffffffffffffffffdbfffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b46_input (by decide +kernel)
theorem b46_tail : more b46_types = 0xf00000000000000000000004600000000000000000000009c0000000000000000000000af0000000000000000000001f80000000000000000000003de000000000000000000000596000000000000000000000555 := fast_more b46_input (by decide +kernel)
def rec46 : Record :=
  ⟨b46,-1,b46_types,_,_,b46_input,b46_head,b46_tail⟩

def b47 : Data where
  k := 3
  l := 2
  a := ![1,1,2]
  q := ![1,1,7]
  p := ![2,2]
  w := ![1,1]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b47_types : List Shape := [⟨1,1,0⟩,⟨1,1,0⟩,⟨2,7,2⟩,⟨1,1,0⟩,⟨1,1,0⟩]
theorem b47_input : inputs b47=b47_types := by decide +kernel
theorem b47_head : moved b47_types = (0x138d000000000000000000000595fffffffffffffffffffffa32fffffffffffffffffffff5d9fffffffffffffffffffff9d8fffffffffffffffffffffdd4ffffffffffffffffffffff57ffffffffffffffffffffffd2fffffffffffffffffffffff7000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b47_input (by decide +kernel)
theorem b47_tail : more b47_types = 0x70000000000000000000000540000000000000000000001d50000000000000000000000540000000000000000000001ce0000000000000000000006b400000000000000000000138d000000000000000000003058 := fast_more b47_input (by decide +kernel)
def rec47 : Record :=
  ⟨b47,1,b47_types,_,_,b47_input,b47_head,b47_tail⟩

end Persist.Twelve.Read
