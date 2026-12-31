import PersHe
import PersJoin
import PersSums

/-! Cleared identities from actual bodies and the free-join law. -/
noncomputable section
namespace Persist
open GeoJoin Reeve Polynomial
open scoped Classical
set_option maxHeartbeats 2000000

def Presents (P : Body) (K N : BiPoly) : Prop :=
  ∃ E, Models P E ∧ ((bn 1 0 * K : BiPoly):GradedSeries) * E = (N:GradedSeries)

theorem valid_ne {P : Body} (hp : Valid P) : Nonempty P.V :=
  hp.base.nonempty

variable {P Q : Body} {K L N M : BiPoly}

theorem pure_formula : Presents GeoJoin.pure 1 1 := by
  let E : GradedSeries := PowerSeries.mk (fun _ => 1)
  refine ⟨E,?_,?_⟩
  · intro n d
    haveI := (Nat.card_eq_one_iff_unique.mp (pure_card n)).1
    haveI := (Nat.card_eq_one_iff_unique.mp (pure_card n)).2
    letI := Fintype.ofFinite (Scene GeoJoin.pure n)
    have hh (i : ℕ) : GeoJoin.h GeoJoin.pure n i = 1 := by
      have hu : degreeFiltration GeoJoin.pure n i = ⊤ := by
        apply top_unique
        intro f _
        let p := Classical.arbitrary (Scene GeoJoin.pure n)
        exact ⟨MvPolynomial.C (f p), by simp, fun x => by rw [MvPolynomial.eval_C,Subsingleton.elim x p]⟩
      rw [GeoJoin.h,hu,finrank_top,Module.finrank_pi,← Nat.card_eq_fintype_card,pure_card]
    rw [grade_eq,GeoJoin.ehr,hh,hh]
    cases d <;> simp [E,coeff_one]
  · simp only [mul_one,bn_coe,binomialFactor,pow_zero,pow_one,map_one,one_mul,sub_mul,coe_one]
    ext1 i
    cases i with
    | zero => simp [E]
    | succ i => simp [PowerSeries.coeff_succ_X_mul,E]

end Persist
