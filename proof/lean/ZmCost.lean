import ZhCost

noncomputable section
namespace Persist.Joint
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000
namespace Code

def mult (c i : ℕ) :=
  if i=0 then 1 else if c=0 then 0 else
    (c+i-1).factorial / (i.factorial * (c-1).factorial)

lemma mult_eq (c i : ℕ) : mult c i = c.multichoose i := by
  by_cases hi : i=0
  · simp [hi,mult]
  by_cases hc : c=0
  · rw [mult,if_neg hi,if_pos hc,hc,Nat.multichoose_eq]
    symm
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [mult,if_neg hi,if_neg hc,Nat.multichoose_eq,
    Nat.choose_eq_factorial_div_factorial (by omega),
    show c+i-1-i=c-1 by omega]

end Code

end Persist.Joint
