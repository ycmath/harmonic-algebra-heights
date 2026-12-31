import JnGeoInterior

/-! Both counting series via real total-degree flags. Interior means
ambient interior for the full-dimensional simplices used below. -/
noncomputable section
namespace Persist
open GeoJoin Reeve Finset
open scoped Classical
set_option maxHeartbeats 2000000

def insideOpen (P : Body) (n : ℕ) (x : Pt P) : Prop :=
  (fun j => (x j : ℝ)) ∈ interior ((fun y => (n : ℝ) • y) ''
    convexHull ℝ (Set.range (node P)))

def evalOn (Z : Body) (s : Pt Z → Prop) (L : ℕ) : Submodule ℝ (Subtype s → ℝ) where
  carrier := {f | ∃ P : MvPolynomial Z.A ℝ, P.totalDegree ≤ L ∧
      ∀ i : Subtype s, MvPolynomial.eval (fun j => (i.val j:ℝ)) P = f i}
  zero_mem' := ⟨0,by simp,by simp⟩
  add_mem' := by
    rintro f g ⟨P,hP,hf⟩ ⟨Q,hQ,hg⟩
    refine ⟨P+Q,(MvPolynomial.totalDegree_add ..).trans (max_le hP hQ),?_⟩
    intro a
    rw [map_add,hf,hg]
    rfl
  smul_mem' := by
    rintro r f ⟨P,hP,hf⟩
    refine ⟨MvPolynomial.C r*P,(MvPolynomial.totalDegree_mul ..).trans ?_,?_⟩
    · simpa using hP
    intro a
    rw [map_mul,MvPolynomial.eval_C,hf]
    rfl

def rankJump (P : Body) (s : Pt P → Prop) (L : ℕ) : ℕ :=
  Module.finrank ℝ (evalOn P s L) -
    if L=0 then 0 else Module.finrank ℝ (evalOn P s (L-1))

lemma closed_jump (P : Body) (n L : ℕ) :
    rankJump P (inside P n) L = GeoJoin.realGrade P n L := rfl

def ModelsOpen (P : Body) (E : GradedSeries) : Prop :=
  PowerSeries.coeff 0 E = 0 ∧ ∀ n L : ℕ,
    (PowerSeries.coeff (n+1) E).coeff L = (rankJump P (insideOpen P (n+1)) L : ℤ)

end Persist
