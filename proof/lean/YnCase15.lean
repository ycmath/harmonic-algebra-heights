import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b30 : Data where
  k := 2
  l := 3
  a := ![2,2]
  q := ![2,3]
  p := ![0,1,1]
  w := ![1,1,1]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b30_types : List Shape := [⟨2,2,1⟩,⟨2,3,2⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩]
theorem b30_input : inputs b30=b30_types := by decide +kernel
theorem b30_head : moved b30_types = (0x7d2000000000000000000000947000000000000000000000043fffffffffffffffffffff8aefffffffffffffffffffff972fffffffffffffffffffffd63ffffffffffffffffffffff52ffffffffffffffffffffffd2fffffffffffffffffffffff7000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b30_input (by decide +kernel)
theorem b30_tail : more b30_types = 0x300000000000000000000001a00000000000000000000008b00000000000000000000010000000000000000000000003400000000000000000000032a000000000000000000000d760000000000000000000017c3000000000000000000001110 := fast_more b30_input (by decide +kernel)
def rec30 : Record :=
  ⟨b30,1,b30_types,_,_,b30_input,b30_head,b30_tail⟩

def b31 : Data where
  k := 2
  l := 3
  a := ![2,2]
  q := ![2,3]
  p := ![0,1,1]
  w := ![2,1,1]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b31_types : List Shape := [⟨2,2,2⟩,⟨2,3,2⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩]
theorem b31_input : inputs b31=b31_types := by decide +kernel
theorem b31_head : moved b31_types = (0x4bb0000000000000000000006c20000000000000000000001e3fffffffffffffffffffffbd0fffffffffffffffffffffaa6fffffffffffffffffffffd2cffffffffffffffffffffff2fffffffffffffffffffffffd2fffffffffffffffffffffff7000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b31_input (by decide +kernel)
theorem b31_tail : more b31_types = 0x1e00000000000000000000007d0000000000000000000000c400000000000000000000010e0000000000000000000004bb000000000000000000000bca000000000000000000001021000000000000000000000a10 := fast_more b31_input (by decide +kernel)
def rec31 : Record :=
  ⟨b31,-2,b31_types,_,_,b31_input,b31_head,b31_tail⟩

end Persist.Twelve.Read
