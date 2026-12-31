import HcSlots

noncomputable section
namespace Persist.UnitGap
open GeoJoin Harmonic Finset Growth
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

open MvPolynomial Stack
lemma telescope (P : Body) (z : Pt P → Prop) [Finite (Subtype z)] (j : ℕ) :
    ∑ i ∈ range (j+1), rankJump P z i=Module.finrank ℝ (evalOn P z j) := by
  induction j with
  | zero => simp [rankJump]
  | succ j ih =>
    have hu : evalOn P z j ≤ evalOn P z (j+1) := by
      rintro _ ⟨F,hf,hx⟩
      exact ⟨F,by omega,hx⟩
    rw [sum_range_succ,ih,rankJump,if_neg (by omega),Nat.add_sub_cancel]
    exact Nat.add_sub_of_le (Submodule.finrank_mono hu)

theorem exact_counts {P : Body} {z : Pt P → Prop} {I : Type} [Finite (Subtype z)]
    (e : I ≃ Subtype z) (d : I → ℕ)
    (h : ∀ j, Nat.card {i // d i=j} ≤ rankJump P z j) (l : ℕ) :
    Nat.card {i // d i=l} = rankJump P z l := by
  letI := Fintype.ofFinite (Subtype z)
  letI := Fintype.ofEquiv _ e.symm
  let B := (∑ i,d i)+l
  have hi (i : I) : d i ∈ range (B+1) := by
    have hx := single_le_sum (f:=d) (fun k _ => Nat.zero_le _) (mem_univ i)
    rw [mem_range];unfold B;omega
  have total : ∑ j ∈ range (B+1), Nat.card {i // d i=j} = Fintype.card I := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]
    rw [sum_comm]
    simp [hi]
  have hx : Module.finrank ℝ (evalOn P z B) ≤ Fintype.card I := by
    rw [Fintype.card_congr e,←Module.finrank_pi ℝ]
    exact Submodule.finrank_le _
  have hl : l ∈ range (B+1) := by rw [mem_range];unfold B;omega
  apply le_antisymm (h l)
  by_contra! hn
  have he := sum_lt_sum (s:=range (B+1)) (fun j _ => h j) ⟨l,hl,hn⟩
  rw [total,telescope] at he
  omega

end Persist.UnitGap
