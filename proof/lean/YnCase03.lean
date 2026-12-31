import YwRun

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

def b06 : Data where
  k := 2
  l := 0
  a := ![1,3]
  q := ![1,1]
  p := ![]
  w := ![]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b06_types : List Shape := [⟨1,1,0⟩,⟨3,1,0⟩]
theorem b06_input : inputs b06=b06_types := by decide +kernel
theorem b06_head : moved b06_types = (0xdc00000000000000000000004100000000000000000000003affffffffffffffffffffffa9ffffffffffffffffffffffabffffffffffffffffffffffa9ffffffffffffffffffffffc7ffffffffffffffffffffffe5fffffffffffffffffffffffa000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b06_input (by decide +kernel)
theorem b06_tail : more b06_types = 0xa00000000000000000000000a0000000000000000000000380000000000000000000000380000000000000000000000000000000000000000000000a500000000000000000000000000000000000000000000016c := fast_more b06_input (by decide +kernel)
def rec06 : Record :=
  ⟨b06,4,b06_types,_,_,b06_input,b06_head,b06_tail⟩

def b07 : Data where
  k := 2
  l := 1
  a := ![1,3]
  q := ![1,2]
  p := ![1]
  w := ![2]
  total := by decide +kernel
  aux := by unfold denom; decide +kernel
  ok := by unfold OK denom; decide +kernel
  depth := by decide +kernel

def b07_types : List Shape := [⟨1,1,0⟩,⟨3,2,2⟩,⟨2,1,0⟩]
theorem b07_input : inputs b07=b07_types := by decide +kernel
theorem b07_head : moved b07_types = (0xdc0000000000000000000000b90000000000000000000000beffffffffffffffffffffffd5ffffffffffffffffffffff43ffffffffffffffffffffff28ffffffffffffffffffffff8effffffffffffffffffffffe0fffffffffffffffffffffff9000000000000000000000000000000000000000000000000000000000000000000000000:ℤ) := fast_moved b07_input (by decide +kernel)
theorem b07_tail : more b07_types = 0x10000000000000000000000000000000000000000000000090000000000000000000000010000000000000000000000150000000000000000000000170000000000000000000000580000000000000000000000820000000000000000000000c40000000000000000000001950000000000000000000000dc00000000000000000000016c := fast_more b07_input (by decide +kernel)
def rec07 : Record :=
  ⟨b07,4,b07_types,_,_,b07_input,b07_head,b07_tail⟩

end Persist.Twelve.Read
