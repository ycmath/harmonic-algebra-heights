import JpRegular

/-! A denominator chosen for a proof can vanish at a regular point.
For fixed q, clear the inverse powers of t and use polynomial cancellation,
as in JpRegular. Here the denominators and the dimension are arbitrary. -/
noncomputable section
namespace Persist.Growth
open Reeve Polynomial
open scoped Classical
set_option maxHeartbeats 2500000

/-- Extend a cross identity across the two possibly removable divisors.
The hypothesis at harmonic parameter q is needed only off the divisors. -/
theorem extend_cross {A B G H D F : BiPoly} {q t : ℂ} {d : ℕ}
    (hD : D.coeff 0 = 1) (hF : F.coeff 0 = 1)
    (h : ∀ x : ℂ, x ≠ 0 → ev x q F ≠ 0 → ev x⁻¹ q⁻¹ D ≠ 0 →
      q^d * ev x q B * ev x⁻¹ q⁻¹ G = (-1:ℂ)^(d+1) * ev x⁻¹ q⁻¹ H * ev x q A)
    (ht : t ≠ 0) :
    q^d * ev t q B * ev t⁻¹ q⁻¹ G = (-1:ℂ)^(d+1) * ev t⁻¹ q⁻¹ H * ev t q A := by
  let V := C (q^d) * B.map (qe q) * G.reverse.map (qe q⁻¹) * X^H.natDegree
  let W := C ((-1:ℂ)^(d+1)) * A.map (qe q) * H.reverse.map (qe q⁻¹) * X^G.natDegree
  have he (x : ℂ) (hx : x≠0) :
      V.eval x = (q^d*ev x q B*ev x⁻¹ q⁻¹ G)*(x^G.natDegree*x^H.natDegree) ∧
      W.eval x = ((-1:ℂ)^(d+1)*ev x⁻¹ q⁻¹ H*ev x q A)*(x^G.natDegree*x^H.natDegree) := by
    simp only [V,W,eval_mul,eval_C,eval_pow,eval_X,Exchange.flipped _ _ _ hx]
    rw [eval_map,eval_map]
    change q^d*ev x q B*(ev x⁻¹ q⁻¹ G*x^G.natDegree)*x^H.natDegree = _ ∧
      (-1:ℂ)^(d+1)*ev x q A*(ev x⁻¹ q⁻¹ H*x^H.natDegree)*x^G.natDegree = _
    constructor <;> ring
  have hf : F.map (qe q) ≠ 0 := by
    intro e
    have hh := congrArg (fun f : Polynomial ℂ => f.coeff 0) e
    simp [coeff_map,hF] at hh
  have hd : D.reverse.map (qe q⁻¹) ≠ 0 := by
    intro e
    have hh := congrArg (fun f : Polynomial ℂ => f.coeff D.natDegree) e
    simp [coeff_map,coeff_reverse,hD] at hh
  have hw : V = W := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero X_ne_zero hf) hd)
    apply Polynomial.funext
    intro x
    rw [eval_mul,eval_mul (q:=W),eval_mul,eval_mul,eval_X]
    by_cases hx : x = 0
    · simp [hx]
    rw [Exchange.flipped _ _ _ hx,eval_map]
    change x * ev x q F * _ * V.eval x = x * ev x q F * _ * W.eval x
    by_cases h1 : ev x q F = 0
    · simp [h1]
    by_cases h2 : ev x⁻¹ q⁻¹ D = 0
    · simp [h2]
    rw [(he x hx).1,(he x hx).2,h x hx h1 h2]
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero G.natDegree ht) (pow_ne_zero H.natDegree ht))
  rw [←(he t ht).1,←(he t ht).2,hw]

theorem values_of_cross {E I : GradedSeries} {D N F M : BiPoly} {d : ℕ}
    (hD : D.coeff 0 = 1) (hF : F.coeff 0 = 1)
    (hc : (D:GradedSeries)*E=(N:GradedSeries)) (ho : (F:GradedSeries)*I=(M:GradedSeries))
    (hx : ∀ t q : ℂ, t≠0 → q≠0 → ev t q F≠0 → ev t⁻¹ q⁻¹ D≠0 →
      q^d * ev t q M * ev t⁻¹ q⁻¹ D = (-1:ℂ)^(d+1) * ev t⁻¹ q⁻¹ N * ev t q F) :
    ∀ t q u v : ℂ, t≠0 → q≠0 → Value I t q u → Value E t⁻¹ q⁻¹ v →
      q^d*u = (-1:ℂ)^(d+1)*v := by
  rintro t q u v ht hq ⟨A,B,hB,ha,hu⟩ ⟨G,H,hH,hg,hv⟩
  have h : q^d * ev t q B * ev t⁻¹ q⁻¹ G =
      (-1:ℂ)^(d+1) * ev t⁻¹ q⁻¹ H * ev t q A := by
    refine extend_cross hD hF ?_ ht
    intro x h1 h2 h3
    apply mul_left_cancel₀ (mul_ne_zero h2 h3)
    linear_combination
      q^d * ev x⁻¹ q⁻¹ G * ev x⁻¹ q⁻¹ D * Nested.cross ho hB x q
      + ev x q A * ev x⁻¹ q⁻¹ G * hx x q h1 hq h2 h3
      - (-1:ℂ)^(d+1) * ev x q F * ev x q A * Nested.cross hc hH x⁻¹ q⁻¹
  rw [hu,hv] at h
  apply mul_left_cancel₀ (mul_ne_zero ha hg)
  linear_combination h

end Persist.Growth
