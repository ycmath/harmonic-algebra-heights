import UgMono

noncomputable section
namespace Persist.Horizon
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000
open MvPolynomial Stack Nodes
lemma independent (t : Data) : LinearIndependent ℝ (base t) := by
  have h := (basisMonomials (Ax t) ℝ).linearIndependent
  rw [coe_basisMonomials] at h
  exact h.comp (tag t) (tag_inj t)
lemma row_ind (t : Data) (s : Bool) (n j : ℕ) : LinearIndependent ℝ (rowForm t s n j) :=
  (independent t).comp Subtype.val Subtype.val_injective

lemma row_sub (t : Data) (s : Bool) (n j : ℕ) :
    Submodule.span ℝ (Set.range (rowForm t s n j)) ≤ piece (inside (body t s) n) j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  have hh := Nodes.mono s u.val u.property.1
  rw [u.property.2] at hh
  exact hh

theorem exact_rank (t : Data) (s : Bool) (n j : ℕ) :
    rankJump (body t s) (inside (body t s) n) j = Nat.card (Labels t s n j) := by
  haveI := scene_finite (body t s) n
  rw [Nat.card_congr (byGrade t s n j)]
  symm
  apply UnitGap.exact_counts (P:=body t s) (equivSites t s n) (fun v => size v.val)
  intro k
  haveI : FiniteDimensional ℝ (piece (σ:=Ax t) (inside (body t s) n) k) := Stack.piece_finite _ _
  letI := Fintype.ofFinite (Labels t s n k)
  rw [←Nat.card_congr (byGrade t s n k),Nat.card_eq_fintype_card,←finrank_span_eq_card
    (row_ind t s n k),←Stack.rank]
  exact Submodule.finrank_mono (row_sub t s n k)

theorem counted (t : Data) (s : Bool) : Counts t s := by
  intro n j
  rw [Face.actual,Face.rank,part_rank,exact_rank]

theorem part_basis (t : Data) (s : Bool) (n j : ℕ) :
    part (body t s) n j=Submodule.span ℝ (Set.range (rowForm t s n j)) := by
  letI := Fintype.ofFinite (Labels t s n j)
  symm
  have hs : Submodule.span ℝ (Set.range (rowForm t s n j)) ≤ part (body t s) n j := row_sub t s n j
  refine @Submodule.eq_of_le_of_finrank_le ℝ (Form (body t s)) _ _ _ _ (part (body t s) n j)
    (part_finite (body t s) n j) hs ?_
  erw [part_rank,finrank_span_eq_card (row_ind t s n j),←Nat.card_eq_fintype_card]
  exact (exact_rank t s n j).le

end Persist.Horizon
