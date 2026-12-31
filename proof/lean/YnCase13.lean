import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b26 : Data where
  k := 2
  l := 2
  a := ![2,2]
  q := ![4,4]
  p := ![0,1]
  w := ![2,2]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b26_types : List Shape := [⟨2,4,2⟩,⟨2,4,2⟩,⟨2,1,0⟩,⟨2,1,0⟩]
theorem b26_input : inputs b26=b26_types := by decide +kernel
theorem b26_head : moved b26_types = (0x370000000000000000000000aa00000000000000000000011e0000000000000000000000e7ffffffffffffffffffffff9dfffffffffffffffffffffe82ffffffffffffffffffffff23ffffffffffffffffffffffdbfffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b26_input (by decide +kernel)
theorem b26_tail : more b26_types = 0x1e0000000000000000000000280000000000000000000000a50000000000000000000001860000000000000000000001f40000000000000000000001920000000000000000000000dc00000000000000000000004e := fast_more b26_input (by decide +kernel)
def rec26 : Record :=
  ⟨b26,-2,b26_types,_,_,b26_input,b26_head,b26_tail⟩

def b27 : Data where
  k := 2
  l := 3
  a := ![1,3]
  q := ![1,2]
  p := ![1,1,1]
  w := ![1,1,1]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b27_types : List Shape := [⟨1,1,0⟩,⟨3,2,3⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩]
theorem b27_input : inputs b27=b27_types := by decide +kernel
theorem b27_head : moved b27_types = (0x138d00000000000000000000027dfffffffffffffffffffffca2fffffffffffffffffffff66dfffffffffffffffffffffa2efffffffffffffffffffffda0ffffffffffffffffffffff49ffffffffffffffffffffffd2fffffffffffffffffffffff7000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b27_input (by decide +kernel)
theorem b27_tail : more b27_types = 0x1c00000000000000000000001c0000000000000000000001ce00000000000000000000001c0000000000000000000001ea000000000000000000000d89000000000000000000000bbb000000000000000000003058 := fast_more b27_input (by decide +kernel)
def rec27 : Record :=
  ⟨b27,3,b27_types,_,_,b27_input,b27_head,b27_tail⟩

end Persist.Twelve.Read
