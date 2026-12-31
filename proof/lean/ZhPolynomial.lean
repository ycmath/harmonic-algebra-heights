import ZhChoose
import Mathlib.RingTheory.Polynomial.Pochhammer

/-! The ordinary counting function of a simplex is a rational polynomial
on *all* natural dilations. In the half-open box, a residue of height i
contributes the polynomial binom(X+d-i,d), which vanishes also below i. -/
noncomputable section
namespace Persist.Joint.Ordinary
open GeoJoin Finset Polynomial
open scoped Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 200000

variable {P Q : Body}

def choosePoly (d s : ℕ) : Polynomial ℚ :=
  (descPochhammer ℚ d).comp (X + C (s:ℚ)) * C (Nat.factorial d:ℚ)⁻¹

theorem choose_eval (d s n : ℕ) :
    (choosePoly d s).eval (n:ℚ) = ((n+s).choose d:ℚ) := by
  rw [choosePoly,eval_mul,eval_C,eval_comp,eval_add,eval_X,eval_C,←Nat.cast_add,
    Nat.cast_choose_eq_descPochhammer_div ℚ,div_eq_mul_inv]

def polynomial (P : Body) : Polynomial ℚ :=
  ∑ i : Fin (Fintype.card P.V),
    C (Nat.card (Box.Base P i.val):ℚ) * choosePoly (dim P) (dim P-i.val)

theorem polynomial_eval (p : Simple P) (n : ℕ) :
    (polynomial P).eval (n:ℚ) = (Nat.card (Scene P n):ℚ) := by
  rw [Box.counting p,Nat.cast_sum]
  change (evalRingHom (n:ℚ)) (polynomial P)=_
  rw [polynomial,map_sum]
  apply sum_congr rfl
  intro i _
  change eval (n:ℚ) (_*_) = _
  rw [eval_mul,eval_C,choose_eval,Nat.cast_mul]

theorem common_polynomial (p : Simple P) (h : Equal P Q) :
    ∃ f : Polynomial ℚ, ∀ n : ℕ, f.eval (n:ℚ) = (Nat.card (Scene P n):ℚ) ∧
      f.eval (n:ℚ) = (Nat.card (Scene Q n):ℚ) :=
  ⟨polynomial P,fun n => ⟨polynomial_eval p n,by rw [polynomial_eval p,h n]⟩⟩

theorem same_polynomial (p : Simple P) (q : Simple Q) (h : Equal P Q) :
    polynomial P = polynomial Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hinj : Function.Injective (fun n : ℕ => (n:ℚ)) := Nat.cast_injective
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n,rfl⟩
  change (polynomial P).eval (n:ℚ) = (polynomial Q).eval (n:ℚ)
  rw [polynomial_eval p,polynomial_eval q,h n]

end Persist.Joint.Ordinary
