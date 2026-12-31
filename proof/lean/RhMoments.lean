import GradedCore
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Arbitrary finite variable sets in the factorial pairing and product.
The leading ideal and the degree quotient of GradedCore are already
polymorphic. This extends the moment calculation of ApolarCore from
three coordinates to a finite family, including no coordinates. -/
noncomputable section
namespace Persist.Harmonic.Moments
open _root_.Referee.Graded MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 2000000
variable {σ : Type} [Fintype σ]

variable {ι κ : Type} {Z : ι → (σ → ℝ)} {W : κ → (σ → ℝ)} {F G : R σ} {d e : ℕ}

def fac (a : σ →₀ ℕ) : ℝ := ∏ i, ((a i).factorial:ℝ)

def test (F : R σ) : R σ →ₗ[ℝ] ℝ where
  toFun H := ∑ a ∈ F.support, fac a * coeff a F * coeff a H
  map_add' H K := by simp only [coeff_add,mul_add,sum_add_distrib]
  map_smul' c H := by
    simp only [coeff_smul,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

def Harm (Z : ι → (σ → ℝ)) (d : ℕ) (F : R σ) : Prop :=
  IsHomogeneous F d ∧ ∀ H ∈ grI Z, test F H = 0

lemma test_hom (h : IsHomogeneous F d) (H : R σ) :
    test F (homogeneousComponent d H) = test F H := by
  change (∑ a ∈ F.support, fac a * coeff a F * coeff a (homogeneousComponent d H)) = _
  apply sum_congr rfl
  intro a ha
  have he : a.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact h (mem_support_iff.mp ha)
  rw [coeff_homogeneousComponent,if_pos he]

lemma Harm.on_zero (h : Harm Z d F) {H : R σ} (hd : totalDegree H ≤ d) (hz : vanishes Z H) :
    test F H = 0 := (pairing_iff d _ (test_hom h.1)).mp h.2 H hd hz

def power (x : σ → ℝ) (a : σ →₀ ℕ) := ∏ j, x j ^ a j

lemma test_monomial (F : R σ) (a : σ →₀ ℕ) :
    test F (monomial a 1) = fac a * coeff a F := by
  change (∑ b ∈ F.support, fac b * coeff b F * coeff b (monomial a 1)) = _
  by_cases h : a ∈ F.support
  · rw [sum_eq_single_of_mem a h]
    · rw [coeff_monomial,if_pos rfl,mul_one]
    intro b _ hba
    rw [coeff_monomial,if_neg (Ne.symm hba),mul_zero]
  have hz : coeff a F = 0 := not_not.mp (mt mem_support_iff.mpr h)
  rw [hz,mul_zero]
  refine sum_eq_zero fun b hb => ?_
  rw [coeff_monomial,if_neg (by intro e;exact h (e.symm ▸ hb)),mul_zero]

lemma same_values (h : Harm Z d F) {f g : R σ} (hf : totalDegree f ≤ d)
    (hg : totalDegree g ≤ d) (he : ∀ i, eval (Z i) f = eval (Z i) g) :
    test F f = test F g := by
  rw [←sub_eq_zero,←map_sub]
  exact h.on_zero ((totalDegree_sub ..).trans (max_le hf hg))
    (fun i => by rw [map_sub,he i,sub_self])

lemma extension (h : Harm Z d F) : ∃ L : (ι → ℝ) →ₗ[ℝ] ℝ,
    ∀ f : R σ, f.totalDegree ≤ d → L (fun i => eval (Z i) f) = test F f := by
  have rep (g : flag Z d) : ∃ f : R σ, totalDegree f ≤ d ∧ ∀ i, eval (Z i) f = g.val i :=
    g.property
  let r (g) := (rep g).choose
  have hr (g) : (r g).totalDegree ≤ d ∧ ∀ i, eval (Z i) (r g) = g.val i :=
    (rep g).choose_spec
  let K : flag Z d →ₗ[ℝ] ℝ := {
    toFun := fun g => test F (r g)
    map_add' := by
      intro f g
      rw [← map_add]
      apply same_values h (hr _).1 ((totalDegree_add ..).trans (max_le (hr f).1 (hr g).1))
      intro i
      rw [(hr _).2,map_add,(hr _).2,(hr _).2]
      rfl
    map_smul' := by
      intro c g
      rw [RingHom.id_apply,←map_smul]
      apply same_values h (hr _).1
      · rw [smul_eq_C_mul]
        exact (totalDegree_mul ..).trans (by simpa using (hr g).1)
      intro i
      rw [(hr _).2,smul_eq_C_mul,map_mul,eval_C,(hr _).2]
      rfl }
  obtain ⟨L,hL⟩ := K.exists_extend
  refine ⟨L,fun f hf => ?_⟩
  let g : flag Z d := ⟨fun i => eval (Z i) f,⟨f,hf,fun _ => rfl⟩⟩
  change (L.comp (flag Z d).subtype) g = _
  rw [hL]
  exact same_values h (hr g).1 hf (hr g).2

def moment [Fintype ι] (Z : ι → (σ → ℝ)) (w : ι → ℝ) (a : σ →₀ ℕ) :=
  ∑ i, w i * power (Z i) a

lemma moments [Fintype ι] (h : Harm Z d F) :
    ∃ w : ι → ℝ, ∀ a : σ →₀ ℕ, a.degree ≤ d → moment Z w a = fac a * coeff a F := by
  obtain ⟨L,hL⟩ := extension h
  let b := Pi.basisFun ℝ ι
  refine ⟨fun i => L (b i),fun a ha => ?_⟩
  have hm : totalDegree ((monomial a 1):(R σ)) ≤ d :=
    (totalDegree_monomial_le ..).trans ha
  let g : ι → ℝ := fun i => eval (Z i) (monomial a 1)
  have he : L (∑ i, g i • b i) = fac a * coeff a F := by
    have hx : ∑ i, g i • b i = g := by
      simpa only [b,Pi.basisFun_repr] using b.sum_repr g
    rw [hx,←test_monomial]
    exact hL _ hm
  rw [map_sum] at he
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]
  have hv : g i = power (Z i) a := by
    simp only [g,eval_monomial,one_mul,power]
    exact Finsupp.prod_fintype _ _ (by simp)
  rw [hv]

def choose (a b : σ →₀ ℕ) : ℝ := ∏ j, ((a j).choose (b j):ℝ)

lemma fac_split (a b : σ →₀ ℕ) : choose (a+b) a * fac a * fac b = fac (a+b) := by
  unfold choose fac
  rw [←prod_mul_distrib,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [Finsupp.add_apply]
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (a i) (b i))
  rw [Nat.add_sub_cancel_left] at h
  exact_mod_cast h

lemma power_add (x y : σ → ℝ) (a : σ →₀ ℕ) :
    power (x+y) a = ∑ p ∈ antidiagonal a, power x p.1 * power y p.2 * choose a p.1 := by
  simp only [power,Pi.add_apply,add_pow]
  rw [prod_univ_sum]
  let key (u : σ → ℕ) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm u
  have hk (u : σ → ℕ) (i : σ) : key u i = u i :=
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply u) i
  refine sum_bij (fun u _ => (key u,a-key u)) ?_ ?_ ?_ ?_
  · intro u hu
    apply mem_antidiagonal.mpr
    apply add_tsub_cancel_of_le
    intro i
    rw [hk]
    exact Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hu i))
  · intro u _ v _ h
    exact Finsupp.equivFunOnFinite.symm.injective (congrArg Prod.fst h)
  · rintro ⟨p,q⟩ h
    have hpq : p+q=a := mem_antidiagonal.mp h
    subst a
    refine ⟨fun i => p i,Fintype.mem_piFinset.mpr ?_,?_⟩
    · intro i
      rw [mem_range,Finsupp.add_apply]
      omega
    have he : key (fun i => p i) = p := Finsupp.equivFunOnFinite.symm_apply_apply _
    simp [he]
  · intro u _
    simp only [choose,←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [Finsupp.tsub_apply,hk]

omit [Fintype σ] in
lemma homogeneous_coeff (h : IsHomogeneous F d) (a : σ →₀ ℕ)
    (ha : a.degree < d) : coeff a F = 0 := by
  by_contra hn
  apply ha.ne
  rw [Finsupp.degree_eq_weight_one]
  exact h hn

lemma test_alt (F H : R σ) :
    test F H = ∑ a ∈ H.support, coeff a H * (fac a * coeff a F) := by
  conv_lhs => rw [H.as_sum,map_sum]
  refine sum_congr rfl fun a _ => ?_
  have he : (monomial a (coeff a H):(R σ)) = coeff a H • (monomial a 1:(R σ)) := by
    rw [smul_monomial,smul_eq_mul,mul_one]
  rw [he,map_smul,smul_eq_mul,test_monomial]

section Finite
variable [Fintype ι] [Fintype κ] {w : ι → ℝ} {v : κ → ℝ}

lemma moment_split (a : σ →₀ ℕ) (hd : a.degree ≤ d+e)
    (hf : Harm Z d F) (hg : Harm W e G)
    (hw : ∀ b : σ →₀ ℕ, b.degree ≤ d → moment Z w b = fac b * coeff b F)
    (hv : ∀ b : σ →₀ ℕ, b.degree ≤ e → moment W v b = fac b * coeff b G) :
    ∑ i, ∑ j, w i * v j * power (Z i + W j) a = fac a * coeff a (F*G) := by
  calc
    _ = ∑ i, ∑ p ∈ antidiagonal a, ∑ j,
        w i * v j * (power (Z i) p.1 * power (W j) p.2 * choose a p.1) := by
      refine sum_congr rfl fun i _ => ?_
      simp_rw [power_add,mul_sum]
      rw [sum_comm]
    _ = ∑ p ∈ antidiagonal a, moment Z w p.1 * moment W v p.2 * choose a p.1 := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      unfold moment
      rw [sum_mul,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum,sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [coeff_mul,mul_sum]
      refine sum_congr rfl ?_
      rintro ⟨p,q⟩ hpq
      have h : p+q=a := mem_antidiagonal.mp hpq
      subst a
      rw [map_add] at hd
      change moment Z w p * moment W v q * choose (p+q) p =
        fac (p+q) * (coeff p F * coeff q G)
      by_cases hp : p.degree < d
      · rw [hw _ hp.le,homogeneous_coeff hf.1 p hp]
        ring
      by_cases hq : q.degree < e
      · rw [hv _ hq.le,homogeneous_coeff hg.1 q hq]
        ring
      rw [hw p (by omega),hv q (by omega),←fac_split p q]
      ring

/-- Weighted sums of evaluations on the two factors yield the factorial
    pairing with the product on all polynomials of the required degree. -/
theorem test_product (hf : Harm Z d F) (hg : Harm W e G)
    (H : R σ) (hd : H.totalDegree ≤ d+e)
    (hz : ∀ i j, eval (Z i + W j) H = 0) : test (F*G) H = 0 := by
  obtain ⟨w,hw⟩ := moments hf
  obtain ⟨v,hv⟩ := moments hg
  rw [test_alt]
  calc
    _ = ∑ a ∈ H.support, ∑ i, ∑ j, w i * v j * (coeff a H * power (Z i + W j) a) := by
      refine sum_congr rfl fun a ha => ?_
      rw [←moment_split a ((le_totalDegree ha).trans hd) hf hg hw hv,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun i _ => ?_
      rw [sum_comm]
      refine sum_eq_zero fun j _ => ?_
      rw [←mul_sum]
      change w i * v j * (∑ a ∈ H.support, coeff a H * ∏ k, (Z i + W j) k ^ a k) = 0
      rw [←eval_eq',hz i j,mul_zero]

end Finite

/-- The product theorem works whenever the target contains all sums.
    Points may be repeated in the indexing sets. -/
theorem product {τ : Type} {T : τ → (σ → ℝ)} [Finite ι] [Finite κ]
    (hf : Harm Z d F) (hg : Harm W e G)
    (hs : ∀ i j, ∃ k, T k = Z i + W j) : Harm T (d+e) (F*G) := by
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite κ
  have hh := hf.1.mul hg.1
  refine ⟨hh,(pairing_iff _ _ (test_hom hh)).mpr ?_⟩
  intro H hd hz
  apply test_product hf hg H hd
  intro i j
  obtain ⟨k,hk⟩ := hs i j
  rw [←hk]
  exact hz k

end Persist.Harmonic.Moments
