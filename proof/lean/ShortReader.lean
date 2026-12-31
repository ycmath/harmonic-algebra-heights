import ShortFit

/-! Same family and the same obstruction. The reader's entire input
has 2d slots. At d=0 no samples are requested. -/
noncomputable section
namespace Persist.Horizon.Audit
open GeoJoin Finset Reeve Polynomial Growth CentralJoin Reader
open scoped Classical
set_option maxHeartbeats 2000000

def Possible {d : ℕ} (x : ℤ) (v : Prefix d) (b : ℕ) :=
  ∃ N D, ShortFit x v N D ∧ N.coeff d * ((-1)^d*x^d) = D.coeff d * x^b

variable {P Q : Body} {d a b : ℕ} {x : ℤ} {N D : ℤ[X]}

theorem short_value (h : Persist.Horizon.Reader.Certified P d a) (hx : 1<x)
    (c : ShortFit x (before P d x) N D) :
    N.coeff d * ((-1)^d*x^d) = D.coeff d * x^a := by
  obtain ⟨w,A,B,hf,hA,hB⟩ := h.fraction
  have he := c.cross (short_actual h.real.1 h.real.2.2.1 hf hA hB hx)
  rw [coeff_map,coeff_map,hA.coeff,hB.coeff] at he
  simp only [coe_evalRingHom,eval_mul,eval_pow,eval_X,eval_neg,eval_one,pow_add] at he
  apply mul_right_cancel₀ (show x^w ≠ 0 from pow_ne_zero _ (by omega))
  linear_combination he

theorem short_reader (p : Family P) (hd : dim P=d) (hx : 1<x) :
    ∃ a, Realizes P d a ∧
      (∃ N D, ShortFit x (before P d x) N D) ∧
      (∀ N D, ShortFit x (before P d x) N D →
        N.coeff d * ((-1)^d*x^d) = D.coeff d * x^a) ∧
      (∀ b, Possible x (before P d x) b ↔ b=a) := by
  obtain ⟨a,r⟩ := p.at_dim hd
  obtain ⟨w,A,B,hf,hA,hB⟩ := r.fraction
  have ok := short_actual r.real.1 hd hf hA hB hx
  refine ⟨a,r.real,⟨_,_,ok⟩,fun _ _ => short_value r hx,?_⟩
  intro y
  constructor
  · rintro ⟨N,D,h,e⟩
    exact (pow_right_strictMono₀ hx).injective
      (mul_left_cancel₀ h.last (e.symm.trans (short_value r hx h)))
  rintro rfl
  exact ⟨_,_,ok,short_value r hx ok⟩

end Persist.Horizon.Audit
