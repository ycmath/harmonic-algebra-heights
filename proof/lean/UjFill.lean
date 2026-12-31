import UjSlots

/-! Two discrete interval fills. High choices shift a whole block;
low choices shift a subinterval whose final coordinate is free. -/
namespace Persist.Horizon.Range
set_option maxHeartbeats 2000000

lemma fill {lo jump copies width j : ℕ} (hov : jump ≤ width+1)
    (hlo : lo ≤ j) (hhi : j ≤ lo + copies*jump + width) :
    ∃ t : ℕ, t ≤ copies ∧ lo+t*jump ≤ j ∧ j ≤ lo+t*jump+width := by
  induction copies with
  | zero =>
    rw [zero_mul,add_zero] at hhi
    exact ⟨0,le_rfl,by simpa,by simpa⟩
  | succ n ih =>
    by_cases h : j ≤ lo+n*jump+width
    · obtain ⟨t,ht,h₁,h₂⟩ := ih h
      exact ⟨t,ht.trans (Nat.le_succ _),h₁,h₂⟩
    exact ⟨n+1,le_rfl,by rw [Nat.succ_mul];omega,hhi⟩

namespace Room
variable {a b p q l k n : ℕ} (R : Room a b p q l k n)
include R

lemma first_le (w : ℕ) : firstGrade a b p q k n w ≤ (k+4)*q := by
  have hnp : n*p ≤ q := by
    rw [←R.height,mul_add,mul_one,mul_comm p n]
    omega
  have hk := R.k_le
  have hn := R.many
  have hq := R.n_le
  have hs : spare a b k w 0 ≤ 2*b := Nat.sub_le ..
  unfold firstGrade
  rw [mul_add n,mul_one,mul_add k,mul_one,add_mul]
  omega

lemma last_ge {w : ℕ} (hw : w≤3) :
    (k+1)*l+(n+1) ≤ firstGrade a b p q k n w+k*highStep a q l+n*lowStep b p+n := by
  rw [R.grade n hw le_rfl le_rfl]
  have he := R.full w k hw le_rfl
  simp only [Nat.sub_self,zero_mul,add_zero] at he ⊢
  have hn := R.many
  have hb := R.b_pos
  rw [add_mul k,one_mul,mul_add n,mul_one,mul_add k,mul_one]
  rw [mul_comm (2*b) n] at he
  omega

lemma choose {w j : ℕ} (hw : w≤3)
    (hlo : (k+4)*q ≤ j) (hhi : j ≤ (k+1)*l+(n+1)) :
    ∃ t s v r : ℕ, t ≤ k ∧ s ≤ n ∧ v ≤ n ∧
      2*b*n+r+(t+(k-t)*a)+w=l ∧
      j=s*(2*b+1)+(n-s)*(p+1)+v+r+t*(l+1)+(k-t)*(q+1) ∧
      2*n*a+r+6*k*a+8 ≤ l := by
  have hv := hhi.trans (R.last_ge hw)
  rw [add_assoc _ (n*lowStep b p) n] at hv
  obtain ⟨t,ht,htl,hth⟩ := fill (Nat.le_succ_of_le R.high_overlap)
    ((R.first_le w).trans hlo) hv
  rw [←add_assoc _ (n*lowStep b p) n] at hth
  obtain ⟨s,hs,hsl,hsh⟩ := fill (Nat.le_succ_of_le R.low_overlap) htl hth
  let v := j-(firstGrade a b p q k n w + t*highStep a q l + s*lowStep b p)
  refine ⟨t,s,v,spare a b k w t,ht,hs,by unfold v;omega,
    R.full w t hw ht,?_,R.budget w t⟩
  rw [←R.grade v hw ht hs]
  exact (Nat.add_sub_of_le hsl).symm

end Room
end Persist.Horizon.Range
