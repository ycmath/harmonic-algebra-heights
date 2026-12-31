import UniformLow

/-! Exact reduction to a finitely generated group of low-grade tables.
No choice of a basis or finite search bound for the image is assumed. -/
noncomputable section
namespace Persist.Horizon.Audit.Uniform
open GeoJoin Harmonic Finset Growth CentralJoin PowerSeries
open Book Book.Paired Range
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

variable {J : Property} {n m : ℕ} {z : ℤ} {p r : PS}

lemma build_divisible [Closed J] (hn : 1 ≤ n) (hm : minimal n ≤ m)
    (z : ℤ) (hp : Conforming n p) (h : ∀ i, i≤n → q^m ∣ cf i p) :
    Built J n 0 z p := by
  have all (i : ℕ) : ∃ t : Pol, i≤n → cf i p = q^m*t := by
    by_cases hi : i≤n
    · obtain ⟨t,ht⟩ := h i hi
      exact ⟨t,fun _ => ht⟩
    exact ⟨0,fun h => False.elim (hi h)⟩
  choose f hf using all
  let u : PS := PowerSeries.mk f
  have e (i : ℕ) (hi : i≤n) : cf i p = q^m * cf i u := by
    rw [show cf i u=f i from coeff_mk ..]
    exact hf _ hi
  have nz : q^m ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hu : Conforming n u := by
    refine ⟨?_,?_,?_⟩
    · apply (mul_eq_zero.mp _).resolve_left nz
      rw [←e _ (Nat.zero_le n),hp.1]
    · apply (mul_eq_zero.mp _).resolve_left nz
      rw [←e _ hn,hp.2.1]
    intro i hi
    have w := hp.2.2 i hi
    rwa [e i hi,Polynomial.eval_mul,Polynomial.eval_pow,q,Polynomial.eval_X,one_pow,one_mul] at w
  have a : Built J n m z u := ⟨hu,uniform_pair hn hm z hu⟩
  have v : Built J n 0 z (C (q^m)*u) := by
    refine a.replace ?_ ?_
    · rw [mul_comm]
      exact conform_right hu _
    simp only [targetSeries,pow_zero,map_one,one_mul]
  refine ⟨hp,pair_of_prefix v hp ?_⟩
  intro i hi
  rw [e i hi,cf,coeff_C_mul]

lemma zero_target [Closed J] (hn : 1 ≤ n) (z : ℤ) : Built J n 0 z 0 :=
  build_divisible hn (le_refl (minimal n)) z (by simp [Conforming]) (by intro i _;simp)

/-- A table is in the image precisely when it belongs to a genuine
member pair, possibly with some other signed obstruction. -/
def lowGroup (n m : ℕ) (hn : 1 ≤ n) : AddSubgroup (Table n m) where
  carrier := {v | ∃ z p, Built Reader.membership n 0 z p ∧ code n m p = v}
  zero_mem' := by
    refine ⟨0,0,zero_target hn 0,?_⟩
    funext i j
    simp [code,targetSeries,jet]
  add_mem' := by
    rintro _ _ ⟨z,p,hp,rfl⟩ ⟨y,r,hr,rfl⟩
    exact ⟨_,_,hp.combine_pair hn hr,code_add hp.valid hr.valid m⟩
  neg_mem' := by
    rintro _ ⟨z,p,hp,rfl⟩
    exact ⟨_,_,hp.reverse_pair hn,code_neg hp.valid m⟩

theorem lowGroup_fg (n m : ℕ) (hn : 1 ≤ n) :
    (lowGroup n m hn).toIntSubmodule.FG :=
  IsNoetherian.noetherian _

/-- Agreement with a realizable low table suffices. All remaining rows
and grades, and the signed obstruction, can be changed independently
subject to the original first-row and ordinary-mass constraints. -/
theorem low_iff (hn : 1 ≤ n) (hm : minimal n ≤ m) (z : ℤ) (p : PS) :
    Built Reader.membership n 0 z p ↔ Conforming n p ∧ code n m p ∈ lowGroup n m hn := by
  constructor
  · intro a
    exact ⟨a.valid,z,p,a,rfl⟩
  rintro ⟨hp,y,r,hr,he⟩
  have b := hr.reverse_pair hn
  have hu := conform_combine hp b.valid
  have ez : code n m (combine 0 p (reverse r)) = 0 := by
    rw [code_add hp b.valid,code_neg hr.valid,he,add_neg_cancel]
  have u : Built Reader.membership n 0 (z-y) (combine 0 p (reverse r)) :=
    build_divisible hn hm (z-y) hu (zero_code_divides hu ez)
  have v := u.combine_pair hn hr
  rw [sub_add_cancel] at v
  refine v.replace hp ?_
  rw [target_combine,target_combine,mul_assoc,target_cancel hr.valid,mul_one]

end Persist.Horizon.Audit.Uniform
