import UcAtoms

/-! Recover a packet of atoms from every actual integer point. In
particular the owner assignment is used before splitting the packet. -/
noncomputable section
namespace Persist.Horizon.Geometry.Atoms
open GeoJoin Finset
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000

variable (t : Data) (s : Bool)

def quotients (v : Lane t → ℤ) (i : Lane t) : ℤ := v i / (t.q i:ℤ)

lemma q_positive (i : Lane t) : 0 < (t.q i:ℤ) := by
  exact_mod_cast (show 0<t.q i from q_pos t i)

lemma quotients_ge {v : Lane t → ℤ} (hv : ∀ i,0≤v i) (i : Lane t) :
    0 ≤ quotients t v i :=
  Int.ediv_nonneg (hv i) (q_positive t i).le

lemma remainder_ge (v : Lane t → ℤ) (i : Lane t) :
    0 ≤ v i - (t.q i:ℤ)*quotients t v i := by
  rw [sub_nonneg,mul_comm]
  exact (Int.le_ediv_iff_mul_le (q_positive t i)).mp le_rfl

lemma slack_ge (v : Lane t → ℤ) (h : Slots t → ℤ)
    (e : ∀ j, ((t.q (t.p j):ℤ)-1)*v (t.p j) ≤ (t.q (t.p j):ℤ)*h j)
    (j : Slots t) : 0 ≤ h j - v (t.p j) + quotients t v (t.p j) := by
  have hu : v (t.p j) - h j ≤ quotients t v (t.p j) := by
    apply (Int.le_ediv_iff_mul_le (q_positive t (t.p j))).mpr
    linear_combination e j
  omega

def collect (x y z u : ℤ) (v : Lane t → ℤ) (h : Slots t → ℤ) : Count t :=
  let a := if s then x/3 else 0
  let A := quotients t v
  Sum.elim (fun i => i.elim a.toNat
    (pack (x-3*a).toNat (y+a).toNat (z+a).toNat u.toNat
      (fun j => (v j-(t.q j:ℤ)*A j).toNat)
      (fun j => (h j-v (t.p j)+A (t.p j)).toNat)))
    (fun i => (A i).toNat)

lemma main_collect (x y z u : ℤ) (v : Lane t → ℤ) (h : Slots t → ℤ)
    (hv : ∀ i,0≤v i) : main t (collect t s x y z u v h) = v := by
  funext i
  change (t.q i:ℤ)*(quotients t v i).toNat +
    ((v i-(t.q i:ℤ)*quotients t v i).toNat:ℤ) = v i
  rw [Int.toNat_of_nonneg (quotients_ge t hv i),Int.toNat_of_nonneg (remainder_ge t v i)]
  ring

lemma side_collect (x y z u : ℤ) (v : Lane t → ℤ) (h : Slots t → ℤ)
    (hv : ∀ i,0≤v i)
    (e : ∀ j, ((t.q (t.p j):ℤ)-1)*v (t.p j) ≤ (t.q (t.p j):ℤ)*h j) :
    side t (collect t s x y z u v h) = h := by
  funext j
  rw [side,main_collect t s _ _ _ _ _ _ hv]
  change v (t.p j)-(quotients t v (t.p j)).toNat +
    ((h j-v (t.p j)+quotients t v (t.p j)).toNat:ℤ) = h j
  rw [Int.toNat_of_nonneg (quotients_ge t hv _),Int.toNat_of_nonneg (slack_ge t v h e j)]
  ring

lemma gather (n : ℕ) (x y z u : ℤ) (v : Lane t → ℤ) (h : Slots t → ℤ)
    (hf : fits t s n x y z u v h) :
    item t s (collect t s x y z u v h) = pack x y z u v h ∧
    Joint.pay (price t s) (collect t s x y z u v h) ≤ L*n := by
  obtain ⟨hx,hu,hv,hs,he⟩ := hf
  let f := collect t s x y z u v h
  let a := if s then x/3 else 0
  have h₀ : (f top:ℤ)=a := Int.toNat_of_nonneg (by split <;> omega)
  have h₁ : (f (link ix):ℤ)=x-3*a := Int.toNat_of_nonneg (by split <;> omega)
  have h₂ : (f (link iy):ℤ)=y+a := Int.toNat_of_nonneg (by
    cases s <;> simp only [if_true,Bool.false_eq_true,if_false] at he ⊢ <;> omega)
  have h₃ : (f (link iz):ℤ)=z+a := Int.toNat_of_nonneg (by
    cases s <;> simp only [if_true,Bool.false_eq_true,if_false] at he ⊢ <;> omega)
  have h₄ : (f (link iu):ℤ)=u := Int.toNat_of_nonneg hu
  have h₅ : main t f=v := main_collect t s _ _ _ _ _ _ hv
  have h₆ : side t f=h := side_collect t s _ _ _ _ _ _ hv hs
  constructor
  · change item t s f = _
    have ea : (if s then (f top:ℤ) else 0)=a := by
      rw [h₀]
      unfold a
      split <;> rfl
    simp only [item,ea,h₁,h₂,h₃,h₄,h₅,h₆]
    rw [add_sub_cancel,add_sub_cancel_right,add_sub_cancel_right]
  change Joint.pay (price t s) f ≤ L*n
  have ht : (Joint.pay (price t s) f:ℤ) ≤ (L:ℤ)*n := by
    rw [charge,h₀,h₁,h₂,h₃,h₄,h₅,h₆]
    unfold a
    cases s <;> norm_num [w] at he ⊢ <;> omega
  exact_mod_cast ht

end Persist.Horizon.Geometry.Atoms
