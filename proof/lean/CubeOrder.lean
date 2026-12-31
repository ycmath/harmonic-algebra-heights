import WgFinal
import Mathlib.NumberTheory.Multiplicity

noncomputable section
namespace Persist.Horizon.Audit.Cycle
open Polynomial
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000

lemma powers {r n : ℕ} (h : (3:ℤ)^(r+1) ∣ 2^n - 1) :
    2*3^r ∣ n := by
  have h3 : 3 ∣ (2:ℤ)^n - 1 :=
    dvd_trans (dvd_pow_self _ (by omega : r+1 ≠ 0)) h
  have en : Even n := by
    rcases Nat.even_or_odd n with h'|h'
    · exact h'
    have eq : (1:ℤ) ≡ (-1) [ZMOD 3] := by
      have k := (by decide : (2:ℤ) ≡ -1 [ZMOD 3]).pow n
      rw [h'.neg_pow,one_pow] at k
      exact (Int.modEq_iff_dvd.mpr h3).trans k
    exact False.elim ((by decide : ¬ (1:ℤ) ≡ -1 [ZMOD 3]) eq)
  obtain ⟨m,hm⟩ := en
  rw [hm,← two_mul,pow_mul] at h
  rw [hm,← two_mul]
  apply Nat.mul_dvd_mul_left
  have a := Int.emultiplicity_pow_sub_pow (p:=3) (x:=4) (y:=1)
    (by decide) (by decide) (by decide) (by decide) m
  have e : emultiplicity (3:ℤ) ((2:ℤ)^2-1) = ((1:ℕ):ℕ∞) :=
    emultiplicity_eq_coe.mpr (by decide)
  rw [one_pow] at a
  change emultiplicity (3:ℤ) (((2:ℤ)^2)^m-1) =
    emultiplicity (3:ℤ) ((2:ℤ)^2-1) + emultiplicity 3 m at a
  rw [pow_dvd_iff_le_emultiplicity,a,e, Nat.cast_add, add_comm (r:ℕ∞)] at h
  exact pow_dvd_iff_le_emultiplicity.mpr
    ((ENat.add_le_add_iff_left (by simp : ((1:ℕ):ℕ∞) ≠ ⊤)).mp h)

lemma injective_aux {r a b : ℕ} (ha : a ≤ b) (hb : b < 2*3^r)
    (h : (2:ℤ)^a ≡ 2^b [ZMOD 3^(r+1)]) : a=b := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ha
  have hc : IsCoprime (3:ℤ) 2 := ⟨1,-1,by decide⟩
  rw [Int.modEq_iff_dvd,pow_add (2:ℤ),← mul_sub_one] at h
  have h' : 2*3^r ∣ m := powers ((hc.pow).dvd_of_dvd_mul_left h)
  by_cases hm : 0 < m
  · have := Nat.le_of_dvd hm h'; omega
  omega

theorem injective {r a b : ℕ} (ha : a < 2*3^r) (hb : b < 2*3^r)
    (h : (2:ℤ)^a ≡ 2^b [ZMOD 3^(r+1)]) : a=b := by
  rcases le_total a b with h'|h'
  · exact injective_aux h' hb h
  exact (injective_aux h' ha h.symm).symm
end Persist.Horizon.Audit.Cycle
