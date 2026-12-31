import UniformMenu

/-! Integral logarithmic derivative coordinates distinguish exactly the
same low grades as the quotient itself. No rational saturation is taken. -/
noncomputable section
namespace Persist.Horizon.Audit.Uniform
open GeoJoin Harmonic Finset Growth CentralJoin PowerSeries
open Book Book.Paired Range
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

variable {n m : ℕ} {p r : PS}

lemma target_zero (p : PS) : targetSeries 0 p = 1+p := by
  rw [targetSeries,pow_zero,map_one,one_mul]

lemma conform_reverse (hr : Conforming n r) : Conforming n (reverse r) := by
  have h := target_cancel hr
  rw [target_zero,target_zero] at h
  have e : reverse r = r * (-(1+reverse r)) := by
    linear_combination h
  rw [e]
  exact conform_right hr _

lemma code_eq_divides (hp : Conforming n p) (hr : Conforming n r)
    (h : code n m p = code n m r) (i : ℕ) (hi : i≤n) :
    q^m ∣ cf i p - cf i r := by
  have hneg := conform_reverse hr
  have hz : code n m (combine 0 p (reverse r)) = 0 := by
    rw [code_add hp hneg,code_neg hr,h,add_neg_cancel]
  have hd := zero_code_divides (conform_combine hp hneg) hz
  have e : p-r = combine 0 p (reverse r) * (1+r) := by
    have t := target_cancel hr
    rw [target_zero,target_zero] at t
    rw [combine,pow_zero,map_one,one_mul]
    linear_combination -(1+p)*t
  rw [←map_sub,e,cf,coeff_mul]
  refine Finset.dvd_sum ?_
  intro x hx
  have := mem_antidiagonal.mp hx
  exact dvd_mul_of_dvd_left (hd x.1 (by omega)) _

lemma jet_match_map {R : Type} [CommRing R] (φ : Pol →+* R)
    {F G : PS} (hf : constantCoeff F=1) (hg : constantCoeff G=1)
    (h : ∀ i, i≤n → φ (cf i F) = φ (cf i G)) (i : ℕ) (hi : i≤n) :
    φ (cf i (jet F)) = φ (cf i (jet G)) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [jet_rec _ hf,jet_rec _ hg,map_sub,map_sub,map_mul,map_mul,h _ hi,map_sum,map_sum]
    congr 1
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    rw [map_mul,map_mul,ih k this (by omega),h _ (by omega)]

lemma code_of_divides (hp : Conforming n p) (hr : Conforming n r)
    (h : ∀ i, i≤n → q^m ∣ cf i p - cf i r) : code n m p = code n m r := by
  let I : Ideal Pol := Ideal.span {q^m}
  let φ := Ideal.Quotient.mk I
  have iff (a b : Pol) : φ a = φ b ↔ q^m ∣ a-b := by
    rw [←sub_eq_zero,←map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have he (i : ℕ) (hi : i≤n) : φ (cf i (targetSeries 0 p)) = φ (cf i (targetSeries 0 r)) := by
    rw [target_zero,target_zero,map_add,map_add,map_add,map_add,(iff _ _).mpr (h _ hi)]
  funext i j
  have v := (iff _ _).mp (jet_match_map φ (target_constant hp _) (target_constant hr _) he
    i.val (Nat.le_of_lt_succ i.isLt))
  have c := Polynomial.X_pow_dvd_iff.mp v j.val j.isLt
  rw [Polynomial.coeff_sub,sub_eq_zero] at c
  exact c

theorem code_eq_iff (hp : Conforming n p) (hr : Conforming n r) (m : ℕ) :
    code n m p = code n m r ↔
      ∀ i, i≤n → ∀ j, j < m → (cf i p).coeff j = (cf i r).coeff j := by
  constructor
  · intro h i hi j hj
    have e := Polynomial.X_pow_dvd_iff.mp (code_eq_divides hp hr h i hi) j hj
    rwa [Polynomial.coeff_sub,sub_eq_zero] at e
  intro h
  apply code_of_divides hp hr
  intro i hi
  apply Polynomial.X_pow_dvd_iff.mpr
  intro j hj
  rw [Polynomial.coeff_sub,h _ hi _ hj,sub_self]

/-- Low-quotient membership can be tested abstractly by the existence of
one actual pair with those finitely many low coefficients. -/
theorem transfer_low (hn : 1 ≤ n) (hm : minimal n ≤ m)
    (hp : Conforming n p) (z : ℤ) :
    Built Reader.membership n 0 z p ↔
      ∃ w r, Built Reader.membership n 0 w r ∧
        ∀ i, i≤n → ∀ j, j < m → (cf i r).coeff j = (cf i p).coeff j := by
  constructor
  · exact fun h => ⟨z,p,h,fun _ _ _ _ => rfl⟩
  rintro ⟨w,r,h,e⟩
  exact (low_iff hn hm z p).mpr ⟨hp,w,r,h,(code_eq_iff h.valid hp m).mpr e⟩

end Persist.Horizon.Audit.Uniform
