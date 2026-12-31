import VsBasis

/-! The same disjoint-variable frame gives the open and closed laws.
The coefficient bounds are exact because their row sums are exact. -/
noncomputable section
namespace Persist.Vertex
open GeoJoin Harmonic Finset Polynomial
open Reeve (GradedSeries)
open CentralJoin (Quant)
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

variable {P Q : Body}

theorem frame_le (v : P.V) (q : Quant Q) (s : Bool) (n j : ℕ) :
    Fintype.card (Frame P Q s n j) ≤
      rankJump (S P Q v) (Growth.sites s (S P Q v) n) j := by
  haveI := q.simple.ne
  haveI := Growth.sites_finite s (S P Q v) n
  haveI := Stack.piece_finite (Growth.sites s (S P Q v) n) j
  rw [←Stack.rank,←finrank_span_eq_card (frame_ind P Q v s n j)]
  apply Submodule.finrank_mono
  exact Submodule.span_le.mpr (by rintro _ ⟨u,rfl⟩;exact frame_mem P Q v q s n j u)

theorem prediction (v : P.V) (q : Quant Q) (s : Bool) :
    Growth.series s (S P Q v) = predicted P Q s := by
  haveI := q.simple.ne
  apply PowerSeries.ext
  intro n
  apply sub_eq_zero.mp
  apply CentralJoin.mass_rigid
  · intro j
    rw [coeff_sub,frame_count,Growth.model]
    exact sub_nonneg.mpr (Int.ofNat_le.mpr (frame_le v q s n j))
  rw [eval_sub,equal_mass v q,sub_self]

theorem series_eq (v : P.V) (q : Quant Q) (s : Bool) :
    Growth.series s (S P Q v) =
      (bn 1 0:GradedSeries) * Growth.series s P * Growth.series false Q := by
  rw [prediction v q s,predicted,births,Growth.closed,bn_coe]
  ring

theorem closed_eq (v : P.V) (q : Quant Q) :
    grades (S P Q v) = (bn 1 0:GradedSeries)*grades P*grades Q := by
  simpa only [Growth.closed] using series_eq v q false

theorem frame_size (v : P.V) (q : Quant Q) (s : Bool) (n j : ℕ) :
    Fintype.card (Frame P Q s n j) =
      rankJump (S P Q v) (Growth.sites s (S P Q v) n) j := by
  haveI := q.simple.ne
  have h := Growth.model s (S P Q v) n j
  rw [prediction v q s,frame_count] at h
  exact_mod_cast h

theorem frame_span (v : P.V) (q : Quant Q) (s : Bool) (n j : ℕ) :
    Stack.piece (Growth.sites s (S P Q v) n) j =
      Submodule.span ℝ (Set.range (@frame P Q q.simple.ne v s n j)) := by
  haveI := q.simple.ne
  haveI := Growth.sites_finite s (S P Q v) n
  haveI := Stack.piece_finite (Growth.sites s (S P Q v) n) j
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · exact Submodule.span_le.mpr (by rintro _ ⟨u,rfl⟩;exact frame_mem P Q v q s n j u)
  rw [finrank_span_eq_card (frame_ind P Q v s n j),Stack.rank,frame_size v q]

/-- In the closed algebra all elements are linear combinations of actual
products, with the two input heights and the two degrees adding exactly. -/
def packet (P Q : Body) (v : P.V) (n j : ℕ) : Set (Form (S P Q v)) :=
  {T | ∃ a b i k, a+b=n ∧ i+k=j ∧ ∃ F ∈ part P a i, ∃ G ∈ part Q b k,
     T = liftP P Q v F * liftQ P Q v G}

theorem packet_span (v : P.V) (q : Quant Q) (n j : ℕ) :
    part (S P Q v) n j = Submodule.span ℝ (packet P Q v n j) := by
  haveI := q.simple.ne
  apply le_antisymm
  · change Stack.piece (Growth.sites false (S P Q v) n) j ≤ _
    rw [frame_span v q]
    apply Submodule.span_mono
    rintro _ ⟨⟨u,w⟩,rfl⟩
    have hi : Face.first Q n j u ∈ part Q u.1.val u.2.1.val := Flag.f_mem ..
    have hk := ordinary_mem P false (n-u.1.val) (j-u.2.1.val) w
    refine ⟨n-u.1.val,u.1.val,j-u.2.1.val,u.2.1.val,
      Nat.sub_add_cancel (Nat.le_of_lt_succ u.1.isLt),
      Nat.sub_add_cancel (Nat.le_of_lt_succ u.2.1.isLt),_,hk,_,hi,?_⟩
    exact mul_comm _ _
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,i,k,rfl,rfl,F,hF,G,hG,rfl⟩
  exact part_mul (liftP_mem v q hF) (liftQ_mem v q hG)

end Persist.Vertex
