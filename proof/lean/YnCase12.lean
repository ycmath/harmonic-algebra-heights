import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b24 : Data where
  k := 2
  l := 2
  a := ![2,2]
  q := ![3,3]
  p := ![0,1]
  w := ![2,2]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b24_types : List Shape := [⟨2,3,2⟩,⟨2,3,2⟩,⟨2,1,0⟩,⟨2,1,0⟩]
theorem b24_input : inputs b24=b24_types := by decide +kernel
theorem b24_head : moved b24_types = (0x370000000000000000000000d400000000000000000000016b0000000000000000000000dfffffffffffffffffffffff3cfffffffffffffffffffffe68ffffffffffffffffffffff2fffffffffffffffffffffffdbfffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b24_input (by decide +kernel)
theorem b24_tail : more b24_types = 0x2700000000000000000000002e00000000000000000000008100000000000000000000017a00000000000000000000026600000000000000000000022e00000000000000000000012400000000000000000000004e := fast_more b24_input (by decide +kernel)
def rec24 : Record :=
  ⟨b24,-1,b24_types,_,_,b24_input,b24_head,b24_tail⟩

def b25 : Data where
  k := 2
  l := 2
  a := ![2,2]
  q := ![3,4]
  p := ![0,1]
  w := ![2,2]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b25_types : List Shape := [⟨2,3,2⟩,⟨2,4,2⟩,⟨2,1,0⟩,⟨2,1,0⟩]
theorem b25_input : inputs b25=b25_types := by decide +kernel
theorem b25_head : moved b25_types = (0x370000000000000000000000bf0000000000000000000001430000000000000000000000e4ffffffffffffffffffffff6dfffffffffffffffffffffe75ffffffffffffffffffffff29ffffffffffffffffffffffdbfffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b25_input (by decide +kernel)
theorem b25_tail : more b25_types = 0x2100000000000000000000002b00000000000000000000009300000000000000000000018600000000000000000000022a0000000000000000000001db00000000000000000000010000000000000000000000004e := fast_more b25_input (by decide +kernel)
def rec25 : Record :=
  ⟨b25,1,b25_types,_,_,b25_input,b25_head,b25_tail⟩

end Persist.Twelve.Read
