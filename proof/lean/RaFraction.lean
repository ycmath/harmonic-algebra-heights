import RaBase
import RaFlip

/-! The degree of a rational formal series is defined only when it has a
nonzero polynomial clearing. This is rationality in Frac ℤ[t,q]=ℚ(t,q).
No restriction on denominator factors or constant terms is imposed. -/
noncomputable section
namespace Persist.Growth
open GeoJoin Reeve Polynomial
open scoped Classical
set_option maxHeartbeats 1400000

variable {F G A B : GradedSeries} {N D M H : BiPoly}

lemma coe_nz {A : BiPoly} (ha : A ≠ 0) : (A : GradedSeries) ≠ 0 :=
  fun h => ha (Polynomial.coe_inj.mp (h.trans Polynomial.coe_zero.symm))

/-- The displayed fraction has numerator N and denominator D. -/
structure Clearing (F : GradedSeries) (N D : BiPoly) : Prop where
  nz : D ≠ 0
  eq : (D:GradedSeries) * F = (N:GradedSeries)

def RationalSeries (F : GradedSeries) : Prop := ∃ N D, Clearing F N D

theorem Clearing.rat (h : Clearing F N D) : RationalSeries F := ⟨_,_,h⟩

def RationalSeries.num {F : GradedSeries} (h : RationalSeries F) := Classical.choose h

def RationalSeries.denom {F : GradedSeries} (h : RationalSeries F) :=
  Classical.choose (Classical.choose_spec h)

theorem RationalSeries.rep (h : RationalSeries F) : Clearing F h.num h.denom :=
  Classical.choose_spec (Classical.choose_spec h)

theorem Clearing.cross (u : Clearing F N D) (v : Clearing F M H) :
    N*H=M*D := by
  apply Polynomial.coe_inj.mp
  rw [coe_mul,coe_mul,←u.eq,←v.eq]
  ring

theorem Clearing.num_ne (u : Clearing F N D) (h : F ≠ 0) : N ≠ 0 := by
  intro hn
  have hf := u.eq
  rw [hn,coe_zero] at hf
  exact mul_ne_zero (coe_nz u.nz) h hf

theorem Clearing.mul (u : Clearing F N D) (v : Clearing G M H) :
    Clearing (F*G) (N*M) (D*H) :=
  ⟨mul_ne_zero u.nz v.nz,by rw [coe_mul,coe_mul,←u.eq,←v.eq];ring⟩

theorem RationalSeries.mul (u : RationalSeries F) (v : RationalSeries G) :
    RationalSeries (F*G) := (u.rep.mul v.rep).rat

theorem Clearing.poly (N : BiPoly) : Clearing (N:GradedSeries) N 1 :=
  ⟨one_ne_zero,by simp⟩

def degQ {F : GradedSeries} (h : RationalSeries F) : ℤ :=
  (qdeg h.num : ℤ) - qdeg h.denom

def obstruction (P : Body) {F : GradedSeries} (h : RationalSeries F) : ℤ :=
  (dim P : ℤ) + degQ h

theorem Clearing.degree (u : Clearing F N D) (hn : F ≠ 0) (h : RationalSeries F) :
    degQ h = (qdeg N : ℤ) - qdeg D := by
  have he := congrArg qdeg (h.rep.cross u)
  rw [qdeg_mul (h.rep.num_ne hn) u.nz, qdeg_mul (u.num_ne hn) h.rep.nz] at he
  unfold degQ
  omega

end Persist.Growth
