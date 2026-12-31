import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b38 : Data where
  k := 2
  l := 4
  a := ![2,2]
  q := ![2,4]
  p := ![0,0,1,1]
  w := ![1,1,1,1]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b38_types : List Shape := [⟨2,2,2⟩,⟨2,4,2⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩]
theorem b38_input : inputs b38=b38_types := by decide +kernel
theorem b38_head : moved b38_types = (0x1c6a000000000000000000000e72fffffffffffffffffffff6c8ffffffffffffffffffffee57fffffffffffffffffffff4d5fffffffffffffffffffffc56ffffffffffffffffffffff15ffffffffffffffffffffffc8fffffffffffffffffffffff6000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b38_input (by decide +kernel)
theorem b38_tail : more b38_types = 0xe0000000000000000000000b60000000000000000000002290000000000000000000000690000000000000000000005080000000000000000000013e30000000000000000000038d4000000000000000000004cc2 := fast_more b38_input (by decide +kernel)
def rec38 : Record :=
  ⟨b38,-2,b38_types,_,_,b38_input,b38_head,b38_tail⟩

def b39 : Data where
  k := 2
  l := 4
  a := ![2,2]
  q := ![3,3]
  p := ![0,0,1,1]
  w := ![1,1,1,1]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b39_types : List Shape := [⟨2,3,2⟩,⟨2,3,2⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩]
theorem b39_input : inputs b39=b39_types := by decide +kernel
theorem b39_head : moved b39_types = (0x138d000000000000000000000fe5fffffffffffffffffffffc99fffffffffffffffffffff05dfffffffffffffffffffff4bdfffffffffffffffffffffc07ffffffffffffffffffffff0fffffffffffffffffffffffc8fffffffffffffffffffffff6000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b39_input (by decide +kernel)
theorem b39_tail : more b39_types = 0x2a0000000000000000000000b60000000000000000000001ce0000000000000000000000700000000000000000000005be000000000000000000001c50000000000000000000003482000000000000000000003058 := fast_more b39_input (by decide +kernel)
def rec39 : Record :=
  ⟨b39,-1,b39_types,_,_,b39_input,b39_head,b39_tail⟩

end Persist.Twelve.Read
