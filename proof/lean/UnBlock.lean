import UkActions

/-! Normalize each side of a high switch by factors of the form
1 − z^d Q^j. The two residual products agree through charge d. -/
noncomputable section
namespace Persist.Horizon.Book.Mixed
open PowerSeries
set_option maxHeartbeats 2200000

def common (r a : ℕ) : PS := p a ^ r * p (r*a) * p 1 ^ (r*a)
def top (d r a : ℕ) : PS := common r a * den (d+a) (d/a+1) ^ r
def bot (d r a : ℕ) : PS := common r a * den (d+r*a) (d/(r*a)+1)

lemma top_one {d : ℕ} (hd : 0<d) (r a : ℕ) : constantCoeff (top d r a) = 1 := by
  simp [top,common,den_zero _ _ (show 0<d+a by omega)]
lemma bot_one {d : ℕ} (hd : 0<d) (r a : ℕ) : constantCoeff (bot d r a) = 1 := by
  simp [bot,common,den_zero _ _ (show 0<d+r*a by omega)]

lemma difference (d r a : ℕ) : top d r a - bot d r a = normDiff d r a := by
  rw [top,bot,←mul_sub]; rfl

lemma clean (d a : ℕ) (hd : 0<d) :
    attach a d * den d (d/a+1) = p a * p 1 ^ a * den (d+a) (d/a+1) := by
  rw [attach,step,mul_assoc,mul_assoc (den _ _),factor_den _ _ hd,mul_one]

lemma word_top (d r a : ℕ) (hd : 0<d) :
    word (high d r a).1 * den d (d/a+1) ^ r = top d r a := by
  change word (List.replicate r (a,d) ++ [(r*a,0)]) * _ = _
  rw [word_append,word_cons,word_nil,mul_one]
  have he : word (List.replicate r (a,d)) = (attach a d)^r := by
    simp [word,sym,ne_of_gt hd]
  rw [he,show sym (r*a,0) = p (r*a) from rfl]
  calc
    _ = (attach a d * den d (d/a+1)) ^ r * p (r*a) := by rw [mul_pow];ring
    _ = _ := by
      rw [clean d a hd,mul_pow,mul_pow,←pow_mul,mul_comm a r,top,common]
      ring

lemma word_bot (d r a : ℕ) (hd : 0<d) :
    word (high d r a).2 * den d (d/(r*a)+1) = bot d r a := by
  change word (List.replicate r (a,0) ++ [(r*a,d)]) * _ = _
  rw [word_append,word_cons,word_nil,mul_one]
  have he : word (List.replicate r (a,0)) = (p a)^r := by simp [word,sym]
  rw [he,show sym (r*a,d) = attach (r*a) d by simp [sym,ne_of_gt hd],
    mul_assoc,clean d _ hd,bot,common]
  ring

lemma mono_div (i j m : ℕ) (h : m ≤ i) : (X:PS)^m ∣ mono i j := by
  rw [mono,monomial_eq_C_mul_X_pow]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _

lemma den_div (i j m r : ℕ) (h : m ≤ i) : (X:PS)^m ∣ den i j ^ r - 1 := by
  have h0 : (X:PS)^m ∣ den i j - 1 := by
    rw [den,sub_right_comm,sub_self,zero_sub]
    exact dvd_neg.mpr (mono_div _ _ _ h)
  simpa only [one_pow] using dvd_trans h0 (sub_dvd_pow_sub_pow (den i j) 1 r)

lemma norm_div (d r a : ℕ) (hr : 2≤r) (ha : 0<a) :
    (X:PS)^(d+1) ∣ normDiff d r a := by
  have h1 := den_div (d+a) (d/a+1) (d+1) r (by omega)
  have h2 := den_div (d+r*a) (d/(r*a)+1) (d+1) 1 (by
    have := Nat.mul_pos (show 0<r by omega) ha
    omega)
  rw [pow_one] at h2
  unfold normDiff
  apply dvd_mul_of_dvd_right
  simpa only [sub_sub_sub_cancel_right] using dvd_sub h1 h2

lemma all_div (d r : ℕ) (hr : 2≤r) (A : List ℕ) (ha : ∀ a ∈ A, 0<a) :
    (X:PS)^((d+1)*A.length) ∣ (A.map (normDiff d r)).prod := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.length_cons,mul_add,mul_one,add_comm,pow_add,List.map_cons,List.prod_cons]
    exact mul_dvd_mul (norm_div d r a hr (ha a List.mem_cons_self))
      (ih (fun i hi => ha i (List.mem_cons_of_mem _ hi)))

end Persist.Horizon.Book.Mixed
