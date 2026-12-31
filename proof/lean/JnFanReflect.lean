import JnFanEdge

/-! Reflection of the interior and closed residue cubes. The bulk
terms agree for every residue word. The two boundary columns differ
by a single unit of degree. -/
noncomputable section
namespace Persist.Fan
open GeoJoin Reeve Finset

open scoped Classical
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 170000
namespace Edge
variable {M : ℕ} {J : ℕ → Bool} {t q : ℂ}

lemma complement {x y d : ℕ} (hM : 0 < M) (h : x+y=d*M+1) :
    up M x + up M y = d+1 := by
  have hx := Nat.div_add_mod (x+M-1) M
  have hy := Nat.div_add_mod (y+M-1) M
  have h1 := Nat.mod_lt (x+M-1) hM
  have h2 := Nat.mod_lt (y+M-1) hM
  unfold up
  apply le_antisymm
  · suffices (x+M-1)/M+(y+M-1)/M < d+2 from by omega
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le M)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm M d]
    omega
  have hb : d < (x+M-1)/M+(y+M-1)/M := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le M)
    rw [Nat.mul_add,Nat.mul_comm M d]
    omega
  omega

lemma pow_flip {a b d : ℕ} (ht : t≠0) (h : a+b=d) :
    t^d * (t⁻¹)^a = t^b := by
  rw [←h,pow_add,inv_pow,mul_right_comm,mul_inv_cancel₀ (pow_ne_zero _ ht),one_mul]

end Edge
end Persist.Fan
