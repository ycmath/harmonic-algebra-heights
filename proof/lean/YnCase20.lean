import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b40 : Data where
  k := 2
  l := 4
  a := ![2,2]
  q := ![4,4]
  p := ![0,0,1,1]
  w := ![1,1,1,1]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b40_types : List Shape := [⟨2,4,2⟩,⟨2,4,2⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩]
theorem b40_input : inputs b40=b40_types := by decide +kernel
theorem b40_head : moved b40_types = (0x138d000000000000000000000c49fffffffffffffffffffffd2cfffffffffffffffffffff2c9fffffffffffffffffffff57efffffffffffffffffffffbf3fffffffffffffffffffffeffffffffffffffffffffffffc8fffffffffffffffffffffff6000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b40_input (by decide +kernel)
theorem b40_tail : more b40_types = 0x150000000000000000000000a80000000000000000000001dc0000000000000000000001260000000000000000000008880000000000000000000017b800000000000000000000271a000000000000000000003058 := fast_more b40_input (by decide +kernel)
def rec40 : Record :=
  ⟨b40,-1,b40_types,_,_,b40_input,b40_head,b40_tail⟩

def b41 : Data where
  k := 2
  l := 4
  a := ![2,2]
  q := ![4,7]
  p := ![0,0,1,1]
  w := ![1,1,1,1]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b41_types : List Shape := [⟨2,4,2⟩,⟨2,7,2⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩]
theorem b41_input : inputs b41=b41_types := by decide +kernel
theorem b41_head : moved b41_types = (0x138d000000000000000000000c49fffffffffffffffffffffcd8fffffffffffffffffffff2ecfffffffffffffffffffff5acfffffffffffffffffffffbf7fffffffffffffffffffffefeffffffffffffffffffffffc8fffffffffffffffffffffff6000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b41_input (by decide +kernel)
theorem b41_tail : more b41_types = 0x150000000000000000000000a80000000000000000000001ea0000000000000000000001650000000000000000000007e00000000000000000000015ea00000000000000000000271a000000000000000000003058 := fast_more b41_input (by decide +kernel)
def rec41 : Record :=
  ⟨b41,1,b41_types,_,_,b41_input,b41_head,b41_tail⟩

end Persist.Twelve.Read
