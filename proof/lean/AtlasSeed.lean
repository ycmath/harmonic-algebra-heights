import AtlasCost

/-! On each seed the axis witnesses are actual harmonic monomials.
Their complementary support bound uses the proved full part basis. -/
noncomputable section
namespace Persist.Horizon.Audit.Cone.Atlas
open GeoJoin Harmonic MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000
variable [sc : Scale]

lemma fits_seed (t : Data) (s : Bool) (n j : ℕ) (f : Form (body t s))
    (hf : f ∈ part (body t s) n j) : Fits (seedE t s) (seedJ t s) n f := by
  rw [part_basis t s n j] at hf
  refine fits_span ?_ hf
  rintro _ ⟨v,rfl⟩ α hα
  change coeff α (monomial (tag t v.val) (1:ℝ)) ≠ 0 at hα
  rw [coeff_monomial] at hα
  have e : tag t v.val = α := by
    by_contra h
    exact hα (if_neg h)
  subst α
  exact seed_estimate t s v.val n v.property.1

lemma present_axis (t : Data) (s : Bool) (i : Ax t) (k n : ℕ)
    (h : charge t s (Pi.single i k) ≤ L*n) :
    (X i : Form (body t s))^k ∈ part (body t s) n k := by
  have w := Nodes.mono s (Pi.single i k) h
  have hs : size (Pi.single i k : Label t) = k := by simp [size,Pi.single_apply]
  have ht : tag t (Pi.single i k) = Finsupp.single i k := by
    ext r
    simp only [tag,Finsupp.equivFunOnFinite_symm_apply_apply,Pi.single_apply,Finsupp.single_apply,eq_comm]
  rw [hs,base,ht] at w
  rw [X_pow_eq_monomial]
  exact w

lemma regular_charge (t : Data) (s : Bool) (i : Reg t) (k : ℕ) :
    charge t s (Pi.single (some i) k) = bill (coin t s i) k := by
  have z : Horizon.take s 0 = 0 := by cases s <;> rfl
  rw [charge,Pi.single_eq_of_ne (by simp : (none:Ax t) ≠ some i),z,zero_add,pay,
    Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h,bill]
  simp

lemma horizontal_charge (t : Data) (s : Bool) (k : ℕ) :
    charge t s (Pi.single none k) = Horizon.take s k := by
  simp [charge,pay,bill]

def seed (t : Data) (s : Bool) : Chart (body t s) (if s then 1 else 0) where
  e := seedE t s
  J := seedJ t s
  pos := seed_pos t s
  count := by cases s <;> simp [seedJ]
  fit := fits_seed t s
  present := by
    intro i hi
    apply present_axis
    change Ax t at i
    cases i with
    | none =>
      have he : s = false := by cases s <;> simp [seedJ] at hi ⊢
      subst s
      rw [horizontal_charge,mul_one]
      exact (Nat.mul_div_cancel' two_dvd).le
    | some r =>
      rw [regular_charge,mul_one]
      have w := Pack.step _ (coin_ok t s r) 0
      rw [zero_add,show bill (coin t s r) 0=0 by simp [bill],zero_add] at w
      exact w.le
  shifts := by
    intro i hi m
    obtain ⟨rfl,rfl⟩ : s=true ∧ i=(none:Ax t) := by
      cases s <;> simp [seedJ] at hi ⊢
      exact hi
    apply present_axis
    rw [horizontal_charge,Nat.mul_succ]
    change L*m+(if L*m=0 then 0 else 1) ≤ L*m+L
    have := L_pos
    split <;> omega

end Persist.Horizon.Audit.Cone.Atlas
