import UjRoom

/-! Arithmetic of a high selection and the low split. At fixed high
selection t, absorb its cost into rem and leave the bundle count n
unchanged. -/
namespace Persist.Horizon.Range
set_option maxHeartbeats 1800000

def spare (a b k w t : ℕ) := 2*b - (t+(k-t)*a+w)
def firstGrade (a b p q k n w : ℕ) :=
  n*(p+1) + spare a b k w 0 + k*(q+1)
def highStep (a q l : ℕ) := l-q+(a-1)
def lowStep (b p : ℕ) := 2*b-p

namespace Room
variable {a b p q l k n : ℕ} (R : Room a b p q l k n)
include R

lemma a_room : 2*a ≤ b := le_trans (Nat.mul_le_mul_right _ (by omega)) R.small

lemma k_room : k*a + 8 ≤ b := by
  have hx := R.small
  rw [add_mul,mul_assoc 6] at hx
  have := R.a_pos
  omega

lemma k_le : k ≤ b := by
  have := R.k_room
  have := Nat.le_mul_of_pos_right k R.a_pos
  omega

lemma pos : 0<n := by
  have := R.many
  have := R.b_pos
  omega

lemma p_pos : 0<p := by
  have hper := R.per
  have := R.b_pos
  by_contra! h
  have he : p=0 := by omega
  rw [he,mul_zero] at hper
  omega

lemma p_le : p≤2*b :=
  (Nat.le_mul_of_pos_left _ R.a_pos).trans R.per.le

lemma n_le : n ≤ q :=
  (Nat.le_succ n).trans ((Nat.le_mul_of_pos_left _ R.p_pos).trans R.height.le)

lemma q_le : q ≤ l := by
  rw [←R.height,←R.cap_eq]
  exact Nat.mul_le_mul_right _ R.p_le

lemma spare_le (w t : ℕ) (hw : w≤3) (ht : t≤k) : t+(k-t)*a+w ≤ 2*b := by
  have he : t+(k-t)*a ≤ k*a := by
    calc
      _ ≤ t*a+(k-t)*a := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ R.a_pos) _
      _ = k*a := by rw [←add_mul,Nat.add_sub_of_le ht]
  have := R.k_room
  omega

lemma full (w t : ℕ) (hw : w≤3) (ht : t≤k) :
    2*b*n+spare a b k w t+(t+(k-t)*a)+w=l := by
  have he := Nat.sub_add_cancel (R.spare_le w t hw ht)
  rw [←R.cap_eq,mul_add,mul_one]
  unfold spare
  omega

lemma budget (w t : ℕ) : 2*n*a+spare a b k w t+6*k*a+8 ≤ l := by
  have hs : 2*n*a ≤ n*b := by
    rw [mul_comm 2 n,mul_assoc]
    exact Nat.mul_le_mul_left _ R.a_room
  have hc : 6*k*a+8 ≤ b := by
    have he := R.small
    rw [add_mul] at he
    have := R.a_pos
    omega
  have hb := Nat.le_mul_of_pos_left b R.pos
  rw [←R.cap_eq, mul_add,mul_one, mul_assoc 2 b n, mul_comm b n]
  unfold spare
  omega

lemma high_overlap : highStep a q l ≤ n*lowStep b p+n := by
  have he : l-q = n*lowStep b p+lowStep b p := by
    rw [←R.cap_eq,←R.height,←Nat.mul_sub_right_distrib,lowStep,mul_add,mul_one,mul_comm _ n]
  have hu : lowStep b p ≤ 2*b := Nat.sub_le ..
  have := R.many
  have := R.a_room
  unfold highStep
  omega

lemma low_overlap : lowStep b p ≤ n := by
  have := R.many
  unfold lowStep
  omega

lemma grade {w t s : ℕ} (v : ℕ) (hw : w≤3) (ht : t≤k) (hs : s≤n) :
    firstGrade a b p q k n w + t*highStep a q l + s*lowStep b p + v =
    s*(2*b+1)+(n-s)*(p+1)+v+spare a b k w t+t*(l+1)+(k-t)*(q+1) := by
  have h₀ := R.spare_le w 0 hw (Nat.zero_le _)
  simp only [zero_add,Nat.sub_zero] at h₀
  have h₁ := R.spare_le w t hw ht
  unfold firstGrade spare highStep lowStep
  simp only [zero_add,Nat.sub_zero]
  zify [ht,hs,h₀,h₁,R.q_le,R.p_le,R.a_pos]
  ring

end Room
end Persist.Horizon.Range
