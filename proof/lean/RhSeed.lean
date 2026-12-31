import RaBase
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.AlgebraMap

/- Homogeneous apolar spaces for arbitrary ambient dimension. -/
noncomputable section
namespace Persist.Harmonic
open GeoJoin MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 1800000

abbrev Form (P : Body) := MvPolynomial P.A ℝ
abbrev Big (P : Body) := Polynomial (Form P)

def fac {P : Body} (a : P.A →₀ ℕ) : ℝ := ∏ j, ((a j).factorial : ℝ)

def test {P : Body} (F : Form P) : Form P →ₗ[ℝ] ℝ where
  toFun G := ∑ a ∈ F.support, fac (P:=P) a * coeff a F * coeff a G
  map_add' G H := by simp only [coeff_add,mul_add,sum_add_distrib]
  map_smul' c G := by
    simp only [coeff_smul,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

def part (P : Body) (n j : ℕ) : Submodule ℝ (Form P) where
  carrier := {F | IsHomogeneous F j ∧ ∀ G : Form P, G.totalDegree ≤ j →
    (∀ x : Pt P, inside P n x → eval (fun k => (x k:ℝ)) G = 0) →
    test (P:=P) G F = 0}
  zero_mem' := ⟨isHomogeneous_zero ..,fun _ _ _ => map_zero _⟩
  add_mem' ha hb := ⟨ha.1.add hb.1,fun G hd hz => by
    rw [map_add,ha.2 G hd hz,hb.2 G hd hz,add_zero]⟩
  smul_mem' c _ ha := ⟨(homogeneousSubmodule P.A ℝ j).smul_mem c ha.1,fun G hd hz => by rw [map_smul,ha.2 G hd hz,smul_zero]⟩

def pieces (P : Body) : Set (Big P) :=
  {U | ∃ n j : ℕ, ∃ F ∈ part P n j, U = Polynomial.monomial n F}

def algebra (P : Body) : Subalgebra ℝ (Big P) := Algebra.adjoin ℝ (pieces P)

end Persist.Harmonic
