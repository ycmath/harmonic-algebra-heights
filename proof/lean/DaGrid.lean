import DaFaces
import DaMass

noncomputable section
namespace Persist.CentralJoin
open GeoJoin Harmonic Harmonic.Face Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 225000

/-- Births on P paired with the full complementary row on Q. -/
abbrev Cell (P Q : Body) (n j : ℕ) := Σ i : Face.Left P n j, Face.Right P Q n j i

theorem strip_coeff (P Q : Body) [Nonempty P.V] (n j : ℕ) :
    (strip P Q n).coeff j = (Fintype.card (Cell P Q n j):ℤ) := by
  rw [strip,core,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ←Fin.sum_univ_eq_sum_range,Polynomial.finset_sum_coeff]
  rw [Fintype.card_sigma,Fintype.sum_sigma,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_sigma,Nat.cast_sum,Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  rw [birth_series,Face.actual]
  simp [Face.Right,Finset.sum_const]

variable (P Q : Body) [Nonempty P.V]

def cell (n j : ℕ) (i : Cell P Q n j) : Form (D P Q) :=
  left P Q (first P n j i.1) * right P Q (second P Q n j i.1 i.2)

lemma cell_mem (n j : ℕ) (i : Cell P Q n j) : cell P Q n j i ∈ part (D P Q) n j := by
  obtain ⟨i,k⟩ := i
  have hi : first P n j i ∈ part P i.1.val i.2.1.val := Flag.f_mem ..
  have hk : second P Q n j i k ∈ part Q (n-i.1.val) (j-i.2.1.val) := ordinary_mem ..
  have h := part_mul (left_part Q hi) (right_part P hk)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ i.1.isLt),
    Nat.add_sub_of_le (Nat.le_of_lt_succ i.2.1.isLt)] at h
  exact h

def stack {K : Type} (n j : ℕ) (H : K → Form (D P Q)) :
    K ⊕ Cell P Q n j → Form (D P Q) :=
  Face.combine P Q H (first P n j) (second P Q n j)

theorem stack_ind {K : Type} [Fintype K] (n j : ℕ) {H : K → Form (D P Q)}
    (hh : LinearIndependent ℝ H) : LinearIndependent ℝ (stack P Q n j H) := by
  apply Face.combine_ind hh
  · exact (Flag.indep P).comp (Face.restrict P n j) (Face.restrict_inj P n j)
  intro x
  exact ordinary_ind ..

theorem cell_ind (n j : ℕ) : LinearIndependent ℝ (cell P Q n j) := by
  exact (Face.functions_ind P Q n j).comp Sum.inr Sum.inr_injective

omit [Nonempty P.V] in
lemma count_ind {K : Type} [Fintype K] {T : Body} {u : K → Form T} {n j : ℕ}
    (hi : LinearIndependent ℝ u) (hm : ∀ k,u k ∈ part T n j) :
    Fintype.card K ≤ Face.rank T n j := by
  haveI := part_finite T n j
  have le : Submodule.span ℝ (Set.range u) ≤ part T n j :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact hm i)
  simpa only [finrank_span_eq_card hi] using Submodule.finrank_mono le

end Persist.CentralJoin
