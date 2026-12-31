import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b20 : Data where
  k := 2
  l := 2
  a := ![2,2]
  q := ![2,3]
  p := ![0,1]
  w := ![2,2]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b20_types : List Shape := [⟨2,2,2⟩,⟨2,3,2⟩,⟨2,1,0⟩,⟨2,1,0⟩]
theorem b20_input : inputs b20=b20_types := by decide +kernel
theorem b20_head : moved b20_types = (0x7d00000000000000000000016200000000000000000000019700000000000000000000005dfffffffffffffffffffffeb9fffffffffffffffffffffe5cffffffffffffffffffffff40ffffffffffffffffffffffdbfffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b20_input (by decide +kernel)
theorem b20_tail : more b20_types = 0x1e00000000000000000000003700000000000000000000007300000000000000000000013e00000000000000000000027f00000000000000000000030b00000000000000000000023a0000000000000000000000cb := fast_more b20_input (by decide +kernel)
def rec20 : Record :=
  ⟨b20,-1,b20_types,_,_,b20_input,b20_head,b20_tail⟩

def b21 : Data where
  k := 2
  l := 2
  a := ![2,2]
  q := ![2,4]
  p := ![0,1]
  w := ![1,2]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b21_types : List Shape := [⟨2,2,1⟩,⟨2,4,2⟩,⟨1,1,0⟩,⟨2,1,0⟩]
theorem b21_input : inputs b21=b21_types := by decide +kernel
theorem b21_head : moved b21_types = (0xdc0000000000000000000001fd0000000000000000000001d2ffffffffffffffffffffffe9fffffffffffffffffffffe06fffffffffffffffffffffe35ffffffffffffffffffffff58ffffffffffffffffffffffdbfffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b21_input (by decide +kernel)
theorem b21_tail : more b21_types = 0x500000000000000000000001700000000000000000000004e00000000000000000000006a0000000000000000000001140000000000000000000002c30000000000000000000003c400000000000000000000033900000000000000000000016c := fast_more b21_input (by decide +kernel)
def rec21 : Record :=
  ⟨b21,1,b21_types,_,_,b21_input,b21_head,b21_tail⟩

end Persist.Twelve.Read
