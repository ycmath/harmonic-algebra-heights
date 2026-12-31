import WgLinear

/-! Recovery from the finite vector of height readings. Given v,
solve the coefficient equations in Fit with last denominator
coefficient nonzero. Every solution returns the same integer through
the identity in read_value. The case x=2 uses ordinary integers alone. -/
noncomputable section
namespace Persist.Horizon.Reader
open GeoJoin Harmonic Reeve Polynomial Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000

variable {P : Body} {d a : ℕ} {x : ℤ} {N D : Polynomial ℤ}

theorem fit_exists (ha : Expansion P d a) (hx : 1<x) :
    ∃ A B, Fit (readings P d x) A B := by
  obtain ⟨w,A,B,hf,hA,hB⟩ := ha
  exact ⟨_,_,fit_of_record hf hA hB hx⟩

theorem read_value (ha : Expansion P d a) (hx : 1<x)
    (h : Fit (readings P d x) N D) :
    N.coeff d * ((-1)^d*x^d) = D.coeff d * x^a := by
  obtain ⟨w,A,B,hf,hA,hB⟩ := ha
  have he := h.cross (fit_of_record hf hA hB hx)
  rw [coeff_map,coeff_map,hA.coeff,hB.coeff] at he
  simp only [coe_evalRingHom,eval_mul,eval_pow,eval_X,eval_neg,eval_one,pow_add] at he
  apply mul_right_cancel₀ (show x^w ≠ 0 from pow_ne_zero _ (by omega))
  linear_combination he

/-- The finite criterion does not quantify over bodies, building blocks,
capacities or unobserved series coefficients. -/
def Answers {d : ℕ} (v : Input d) (x : ℤ) (b : ℕ) : Prop :=
  ∃ N D, Fit v N D ∧ N.coeff d * ((-1)^d*x^d) = D.coeff d * x^b

theorem answer_iff (ha : Expansion P d a) (hx : 1<x) (b : ℕ) :
    Answers (readings P d x) x b ↔ b=a := by
  constructor
  · rintro ⟨A,B,h,he⟩
    have eq := he.symm.trans (read_value ha hx h)
    exact (pow_right_strictMono₀ hx).injective (mul_left_cancel₀ h.last eq)
  intro e
  subst b
  obtain ⟨A,B,h⟩ := fit_exists ha hx
  exact ⟨A,B,h,read_value ha hx h⟩

theorem finite_reader (p : Family P) (hd : dim P=d) (hx : 1<x) :
    ∃ a : ℕ, Realizes P d a ∧
      (∃ N D, Fit (readings P d x) N D) ∧
      (∀ N D, Fit (readings P d x) N D →
        N.coeff d * ((-1)^d*x^d) = D.coeff d * x^a) ∧
      (∀ b, Answers (readings P d x) x b ↔ b=a) := by
  obtain ⟨a,h⟩ := p.at_dim hd
  exact ⟨a,h.real,fit_exists h.fraction hx,fun _ _ => read_value h.fraction hx,
    answer_iff h.fraction hx⟩

/-- The unique answer obtained from H_0(2),...,H_{2d}(2) is the common
value of the closed and interior obstructions. -/
theorem reader_two (p : Family P) (hd : dim P=d) :
    let v : Input d := fun i => (PowerSeries.coeff i.val (grades P)).eval (2:ℤ)
    (∃! a : ℕ, Answers v 2 a) ∧ (∀ a, Answers v 2 a ↔ Exhibits P a a) := by
  obtain ⟨a,hp,_,_,h⟩ := finite_reader p hd (by decide : (1:ℤ)<2)
  have he : Exhibits P a a := hp.2.2.2.2.2.2.2
  refine ⟨⟨a,(h a).mpr rfl,fun b hb => (h b).mp hb⟩,fun b => ?_⟩
  exact (h b).trans ⟨fun e => e.symm ▸ he,fun e => (e.unique he).1⟩

end Persist.Horizon.Reader
