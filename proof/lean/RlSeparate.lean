import RgAll
import RhFace

/- Polynomial independence in separate variables, with an additional
summand divisible by the variable for the joining coordinate. -/
noncomputable section
namespace Persist.Harmonic.Face
open GeoJoin MvPolynomial
open scoped Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 210000

variable {P Q : Body}

def sample (P Q : Body) (x : P.A → ℝ) (y : Q.A → ℝ) : (fuse P Q).A → ℝ :=
  fun u => Option.elim u 0 (Sum.elim x y)

lemma value_left (x : P.A → ℝ) (y : Q.A → ℝ) (F : Form P) :
    eval (sample P Q x y) (left P Q F)=eval x F := by
  rw [left,eval_rename]; rfl

lemma value_right (x : P.A → ℝ) (y : Q.A → ℝ) (F : Form Q) :
    eval (sample P Q x y) (right P Q F)=eval y F := by
  rw [right,eval_rename]; rfl

lemma eval_scalar (P : Body) (x : P.A → ℝ) (F : Form P) (r : ℝ) :
    eval x (r • F)=r * eval x F := by
  rw [←C_mul',map_mul,eval_C]

variable {I : Type} {J : I → Type} [Fintype I] [∀ i, Fintype (J i)]

theorem double_ind {F : I → Form P} {G : ∀ i, J i → Form Q}
    (hf : LinearIndependent ℝ F) (hg : ∀ i, LinearIndependent ℝ (G i))
    (c : (Σ i,J i) → ℝ) (he : ∀ x y,
      ∑ p, c p * (eval x (F p.1) * eval y (G p.1 p.2)) = 0) :
    ∀ p, c p=0 := by
  have hu (y : Q.A → ℝ) : ∑ i, (eval y (∑ l, c ⟨i,l⟩ • G i l)) • F i = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    refine Eq.trans ?_ (he x y)
    rw [Fintype.sum_sigma]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_scalar P,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [eval_scalar Q]
    ring
  rintro ⟨i,l⟩
  have hx : ∑ z,c ⟨i,z⟩ • G i z = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [map_zero]
    exact Fintype.linearIndependent_iff.mp hf _ (hu y) i
  exact Fintype.linearIndependent_iff.mp (hg i) _ hx l

abbrev term (P Q : Body) : Form (fuse P Q) := X (none:(fuse P Q).A)

def combine {K : Type} (P Q : Body) (H : K → Form (fuse P Q))
    (F : I → Form P) (G : ∀ i, J i → Form Q) :
    K ⊕ (Σ i,J i) → Form (fuse P Q) :=
  Sum.elim (fun i => term P Q * H i)
    (fun p => left P Q (F p.1) * right P Q (G p.1 p.2))

theorem combine_ind {K : Type} [Fintype K] {H : K → Form (fuse P Q)}
    {F : I → Form P} {G : ∀ i, J i → Form Q}
    (hh : LinearIndependent ℝ H) (hf : LinearIndependent ℝ F)
    (hg : ∀ i, LinearIndependent ℝ (G i)) : LinearIndependent ℝ (combine P Q H F G) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h
  rw [Fintype.sum_sum_type] at h
  simp only [combine,Sum.elim_inl,Sum.elim_inr] at h
  have hv : ∀ p : Σ i,J i, c (.inr p)=0 := by
    apply double_ind hf hg
    intro x y
    have ht := congrArg (eval (sample P Q x y)) h
    have h0 : eval (sample P Q x y) (term P Q) = 0 := by rw [term,eval_X];rfl
    simp only [map_add,map_sum,eval_scalar (fuse P Q),map_mul,h0,zero_mul,mul_zero,
      Finset.sum_const_zero,zero_add,value_left,value_right,map_zero] at ht
    exact ht
  have hu : ∑ i,c (.inl i) • H i = 0 := by
    simp only [hv,zero_smul,Finset.sum_const_zero,add_zero] at h
    apply (mul_eq_zero.mp (show term P Q * (∑ i,c (.inl i) • H i) = 0 by
      simpa only [Finset.mul_sum,mul_smul_comm] using h)).resolve_left
    exact X_ne_zero _
  exact fun i => Sum.rec (fun j => Fintype.linearIndependent_iff.mp hh _ hu j) hv i

end Persist.Harmonic.Face
