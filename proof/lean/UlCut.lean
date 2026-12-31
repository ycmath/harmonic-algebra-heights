import UkBase

/-! Coefficient agreement through a given cost. This avoids taking
limits, since every coefficient can be checked with a finite sum. -/
noncomputable section
namespace Persist.Horizon.Book
open Finset
open scoped Classical
set_option maxHeartbeats 2200000

def Same (d : ℕ) (F G : PS) := ∀ n ≤ d, cf n F = cf n G

namespace Same
variable {d : ℕ} {F G H K : PS}

lemma refl (F : PS) : Same d F F := fun _ _ => rfl

lemma add (h : Same d F G) (g : Same d H K) : Same d (F+H) (G+K) := by
  intro n hn
  rw [map_add,map_add,h n hn,g n hn]

lemma mul (h : Same d F G) (g : Same d H K) : Same d (F*H) (G*K) := by
  intro n hn
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  refine sum_congr rfl fun ij hij => ?_
  have he : ij.1+ij.2=n := mem_antidiagonal.mp hij
  rw [h ij.1 (by omega),g ij.2 (by omega)]

lemma prod {ι : Type} (s : Finset ι) (f g : ι → PS) (h : ∀ i, Same d (f i) (g i)) :
    Same d (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact refl _
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i).mul ih

lemma remove (a j : ℕ) (ha : 0 < a) (h : Same d (F * den a j) G) :
    Same d F (G * factor a j) := by
  have h' := h.mul (refl (factor a j))
  rwa [mul_assoc,den_factor a j ha,mul_one] at h'

end Same

@[simp] lemma mono_unit : mono 0 0 = 1 := by
  rw [mono,pow_zero,PowerSeries.monomial_zero_eq_C_apply,map_one]

lemma mono_cf (n a j : ℕ) : cf n (mono a j) = if n=a then q^j else 0 :=
  PowerSeries.coeff_monomial _ _ _

lemma mono_cf_mul (n a j : ℕ) (F : PS) :
    cf n (mono a j * F) = if a ≤ n then q^j * cf (n-a) F else 0 := by
  rw [PowerSeries.coeff_mul]
  by_cases h : a ≤ n
  · rw [if_pos h,sum_eq_single (a,n-a)]
    · rw [mono_cf,if_pos rfl]
    · intro ij hij hne
      have he : ij.1+ij.2=n := mem_antidiagonal.mp hij
      have hm : ij.1 ≠ a := fun eq => hne (Prod.ext eq (by dsimp; omega))
      rw [mono_cf,if_neg hm,zero_mul]
    · intro hn
      exact (hn (mem_antidiagonal.mpr (Nat.add_sub_of_le h))).elim
  rw [if_neg h]
  refine sum_eq_zero fun ij hij => ?_
  have he : ij.1+ij.2=n := mem_antidiagonal.mp hij
  rw [mono_cf,if_neg (by omega),zero_mul]

lemma slack_cf (n : ℕ) : cf n (factor 1 0) = 1 := by
  let F : PS := PowerSeries.mk (fun _ => 1)
  have he : den 1 0 * F = 1 := by
    ext1 k
    rw [den,sub_mul,one_mul,map_sub,mono_cf_mul,PowerSeries.coeff_one]
    cases k <;> simp [cf,F,PowerSeries.coeff_mk]
  have hh : factor 1 0 = F := by
    calc
      _ = factor 1 0 * (den 1 0 * F) := by rw [he,mul_one]
      _ = F := by rw [←mul_assoc,factor_den _ _ (by decide),one_mul]
  rw [hh]
  exact PowerSeries.coeff_mk _ _

lemma slack_mono (n a j : ℕ) :
    cf n (factor 1 0 * mono a j) = if a ≤ n then q^j else 0 := by
  rw [mul_comm,mono_cf_mul,slack_cf,mul_one]

lemma prefix_den (a m : ℕ) :
    (∑ i ∈ range m, mono (a*i) i) * den a 1 = den (a*m) m := by
  induction m with
  | zero => simp [den]
  | succ m ih =>
    rw [sum_range_succ,add_mul,ih,den,den,den,mul_sub,mul_one,
        mono_mul,Nat.mul_succ]
    abel

lemma linear_cut (a m d : ℕ) (ha : 0 < a) (hm : d < m) :
    Same d (∑ i ∈ range m, mono (a*i) i) (p a) := by
  have h : Same d ((∑ i ∈ range m, mono (a*i) i) * den a 1) 1 := by
    rw [prefix_den]
    intro n hn
    have he : n < a*m := (hn.trans_lt hm).trans_le (Nat.le_mul_of_pos_left _ ha)
    rw [den,map_sub,mono_cf,if_neg he.ne,sub_zero]
  simpa only [one_mul,p] using Same.remove a 1 ha h

end Persist.Horizon.Book
