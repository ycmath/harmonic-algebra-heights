import MomentDiff
import WmBound
import Mathlib.NumberTheory.Bertrand

/-! A one-row, linear-height reader for the actual family.
    The input is the first harmonic-degree moment, not evaluation at a fixed integer. -/
noncomputable section
namespace Persist.Horizon.Audit.Moment
open GeoJoin Reeve Polynomial Growth CentralJoin Reader Cycle
open scoped fwdDiff
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

variable {P : Body} {d a p : ℕ}

/-- M_P(n) is the derivative of the actual graded row at q = 1. -/
def reading (P : Body) (n : ℕ) : ℤ :=
  (derivative (PowerSeries.coeff n (grades P))).eval 1

/-- Direct link with the rank jumps of real evaluation spaces. -/
theorem reading_ranks (P : Body) (n : ℕ) :
    reading P n = ∑ j ∈ (PowerSeries.coeff n (grades P)).support,
      (((Module.finrank ℝ (realEvaluation P n j) -
         if j=0 then 0 else Module.finrank ℝ (realEvaluation P n (j-1))) : ℕ) : ℤ) * j := by
  rw [reading,derivative_apply,Polynomial.sum]
  change evalRingHom (1:ℤ) _ = _
  rw [map_sum]
  simp only [coe_evalRingHom,eval_mul,eval_pow,eval_X,eval_C,one_pow,mul_one,actual_coeff]

lemma first_zero : first (extended P d a) 0 0 = (a:ℤ) := by
  rw [first,Nat.zero_add,extended,map_add,PowerSeries.coeff_zero_X_mul,add_zero,
      PowerSeries.coeff_zero_C,weight,derivative_X_pow,eval_mul,eval_C,eval_pow,eval_X,
      one_pow,mul_one]

lemma first_succ (n : ℕ) : first (extended P d a) 0 (n+1) =
    (d:ℤ) * ((-1:ℤ)^d * sample P 1 n) + (-1:ℤ)^d * reading P n := by
  rw [first,Nat.add_zero,extended,map_add,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C,if_neg (Nat.succ_ne_zero n),zero_add,weight,
      show (-1:ℤ[X])^d = C ((-1:ℤ)^d) by simp,
      derivative_mul,derivative_mul,derivative_C,derivative_X_pow]
  simp only [sample,reading,zero_mul,zero_add,eval_add,eval_mul,eval_C,eval_pow,eval_X,one_pow]
  ring

/-- The recurrence of the shifted actual series also bounds the
    differences of its derivative sequence. -/
lemma shifted (g : Family P) (h : Reader.Certified P d a) :
    Δ_[1] ^[d+1] (mass (extended P d a) 0) = 0 ∧
    Δ_[1] ^[d+2] (first (extended P d a) 0) = 0 := by
  obtain ⟨l,N,hl,_,hn,hc⟩ := family_poles g
  rw [h.real.2.2.1] at hl hn
  have hd := pole_degree l
  rw [hl] at hd
  have key := differences (0::l) (extended P d a) 0 (fun n => by
    rw [Nat.add_zero,List.length_cons,hl,←Nat.add_assoc,denomList_cons]
    exact beyond h hc hn hd _ (by omega))
  rw [List.length_cons,hl] at key
  exact key

theorem observe (g : Family P) (h : Reader.Certified P d a)
    (hp : p.Prime) (hl : d+1 < p) :
    (a:ℤ) ≡ (d:ℤ) + (-1:ℤ)^d * reading P (p-1) [ZMOD (p:ℤ)] := by
  obtain ⟨hx,hy⟩ := shifted g h
  have hv := return_prime hp hl.le hx
  have hw := return_prime hp hl hy
  have he : p-1+1=p := Nat.sub_add_cancel hp.pos
  rw [mass,mass,Nat.add_zero,Nat.add_zero,extend_zero,one_pow] at hv
  rw [←he] at hv hw
  rw [extend_succ,he] at hv
  rw [first_succ,first_zero,he] at hw
  have hi := (hv.mul_left (d:ℤ)).add_right ((-1:ℤ)^d * reading P (p-1))
  rw [mul_one] at hi
  exact hw.symm.trans hi

def Answer (d p : ℕ) (u : ℤ) (b : ℕ) : Prop :=
  6*b ≤ d ∧ (b:ℤ) ≡ (d:ℤ) + (-1:ℤ)^d * u [ZMOD (p:ℤ)]

lemma unique {b : ℕ} {u : ℤ} (hl : d+1 < p)
    (ha : Answer d p u a) (hb : Answer d p u b) : a=b := by
  have hh := Int.natCast_modEq_iff.mp (ha.2.trans hb.2.symm)
  have h₁ := ha.1
  have h₂ := hb.1
  exact hh.eq_of_lt_of_lt (by omega) (by omega)

/-- Every prime exceeding d+1 works. The congruence and the dimension
    bound uniquely identify both actual obstructions. -/
theorem single_moment (g : Family P) (hd : dim P=d) (hp : p.Prime) (hl : d+1 < p) :
    let u := reading P (p-1)
    (∃! a, Answer d p u a) ∧ (∀ a, Answer d p u a ↔ Exhibits P a a) := by
  obtain ⟨a,h,ha⟩ := g.size
  rw [hd] at h ha
  have k : Answer d p (reading P (p-1)) a := ⟨ha,observe g h hp hl⟩
  have e : Exhibits P a a := h.real.2.2.2.2.2.2.2
  refine ⟨⟨a,k,fun _ hk => unique hl hk k⟩,fun b => ?_⟩
  exact ⟨fun hb => (unique hl k hb) ▸ e,fun hb => (e.unique hb).1 ▸ k⟩

/-- Formula in geometric terms, with no expansion or chosen certificate in the input. -/
theorem residue (g : Family P) (hd : dim P=d) (hp : p.Prime) (hl : d+1 < p) :
    ∃ (hc : RationalAt false P) (hi : RationalAt true P),
      let z := ((d:ℤ) + (-1:ℤ)^d *
        (derivative (PowerSeries.coeff (p-1) (grades P))).eval 1) % (p:ℤ)
      Growth.amount false P hc = z ∧ Growth.amount true P hi = z ∧ 0 ≤ 6*z ∧ 6*z ≤ (d:ℤ) := by
  obtain ⟨a,h,ha⟩ := g.size
  rw [hd] at h ha
  obtain ⟨hc,hi,ec,ei⟩ := h.real.2.2.2.2.2.2.2
  have eq := observe g h hp hl
  unfold Int.ModEq reading at eq
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at eq
  refine ⟨hc,hi,?_⟩
  dsimp only
  rw [← eq,ec,ei]
  omega

/-- The choice of prime is independent of the geometric input. -/
theorem linear_height (d : ℕ) :
    ∃ p : ℕ, p.Prime ∧ d+1 < p ∧ p ≤ 2*(d+1) ∧
      ∀ P : Body, Family P → dim P = d →
        let u := reading P (p-1)
        (∃! a, Answer d p u a) ∧ (∀ a, Answer d p u a ↔ Exhibits P a a) := by
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (d+1) (by omega)
  exact ⟨p,hp,lo,hi,fun _ g hd => single_moment g hd hp lo⟩

end Persist.Horizon.Audit.Moment
