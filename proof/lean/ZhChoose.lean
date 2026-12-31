import ZhBox
import Mathlib.Data.Sym.Card

/-! Count the nonnegative integer parts by weak compositions and
keep the height of the half-open part as its own label. -/
noncomputable section
namespace Persist.Joint.Ordinary.Box
open GeoJoin Finset
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
variable {P : Body}

def split_equiv (P : Body) {i n : ℕ} (h : i ≤ n) : Full P i n ≃ Sym P.V (n-i) :=
  (Equiv.subtypeEquivRight (fun _f : P.V → ℕ =>
    show i+(∑ v,_f v) = n ↔ (∑ v,_f v) = n-i by omega)).trans
      (Sym.equivNatSumOfFintype P.V (n-i)).symm

instance finiteFull (P : Body) (i n : ℕ) : Finite (Full P i n) := by
  by_cases h : i ≤ n
  · exact Finite.of_equiv _ (split_equiv P h).symm
  haveI : IsEmpty (Full P i n) := ⟨fun f => by have := f.property;omega⟩
  infer_instance

theorem vertices_dim (p : Simple P) : Fintype.card P.V = dim P + 1 := by
  haveI := p.ne
  rw [dim,p.ind.finrank_vectorSpan p.card,p.card]

lemma full_card (p : Simple P) (i : Fin (Fintype.card P.V)) (n : ℕ) :
    Nat.card (Full P i.val n) = (n+(dim P-i.val)).choose (dim P) := by
  have h := i.isLt
  have hc := vertices_dim p
  by_cases hi : i.val ≤ n
  · rw [Nat.card_congr (split_equiv P hi),Nat.card_eq_fintype_card,
      Sym.card_sym_eq_choose]
    rw [show Fintype.card P.V+(n-i.val)-1=n+(dim P-i.val) by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
  haveI : IsEmpty (Full P i.val n) := ⟨fun f => by have := f.property;omega⟩
  rw [Nat.card_eq_zero.mpr (.inl this),Nat.choose_eq_zero_of_lt (by omega)]

theorem counting (p : Simple P) (n : ℕ) :
    Nat.card (Scene P n) = ∑ i : Fin (Fintype.card P.V),
      Nat.card (Base P i.val) * (n+(dim P-i.val)).choose (dim P) := by
  rw [←Nat.card_congr (scene_equiv p n),Nat.card_sigma]
  exact sum_congr rfl fun i _ => by rw [Nat.card_prod,full_card p i n]

end Persist.Joint.Ordinary.Box
