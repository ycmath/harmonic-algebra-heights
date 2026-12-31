import UkBase

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

structure Starts (F : PS) (n : ℕ) (a : Pol) : Prop where
  below : ∀ i, i<n → cf i F=0
  at_n : cf n F=a

namespace Starts
variable {F G : PS} {n m : ℕ} {a b : Pol}
theorem const (h : constantCoeff F=a) : Starts F 0 a :=
  ⟨by simp,by rw [cf,coeff_zero_eq_constantCoeff]; exact h⟩

theorem single (n j : ℕ) : Starts (mono n j) n (q^j) := by
  constructor
  · intro i hi
    rw [cf,mono,coeff_monomial,if_neg hi.ne]
  rw [cf,mono,coeff_monomial,if_pos rfl]

theorem one : Starts 1 0 1 := const (map_one constantCoeff)

theorem mul (h : Starts F n a) (g : Starts G m b) :
    Starts (F*G) (n+m) (a*b) := by
  constructor
  · intro j hj
    rw [cf,coeff_mul]
    apply sum_eq_zero
    intro e he
    have he' := mem_antidiagonal.mp he
    by_cases h' : e.1<n
    · exact mul_eq_zero_of_left (h.below _ h') _
    exact mul_eq_zero_of_right _ (g.below _ (by omega))
  rw [cf,coeff_mul,sum_eq_single_of_mem (n,m) (mem_antidiagonal.mpr rfl)]
  · exact congrArg₂ (·*·) h.at_n g.at_n
  intro e he e'
  have he' := mem_antidiagonal.mp he
  by_cases h' : e.1<n
  · exact mul_eq_zero_of_left (h.below _ h') _
  exact mul_eq_zero_of_right _ (g.below _ (by
    by_contra! h''
    exact e' (Prod.ext (by simp;omega) (by simp;omega))))

theorem mul_right (h : Starts F n a) (g : constantCoeff G=1) :
    Starts (F*G) n a := by simpa only [Nat.add_zero,mul_one] using h.mul (const g)

theorem mul_left (h : Starts F n a) (g : constantCoeff G=1) :
    Starts (G*F) n a := by rw [mul_comm]; exact h.mul_right g

theorem sub (h : Starts F n a) (g : Starts G m b) (hne : n < m) :
    Starts (F-G) n a := by
  constructor
  · intro i hi
    rw [map_sub,h.below i hi,g.below i (lt_trans hi hne),sub_zero]
  rw [map_sub,h.at_n,g.below n hne,sub_zero]
end Starts

end Persist.Horizon.Book
