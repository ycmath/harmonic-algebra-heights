import AttachImage

noncomputable section
namespace Persist.Horizon.Audit.Cone
open GeoJoin Harmonic MvPolynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

open Finset
variable {ι : Type} [Fintype ι]

/-- A polynomial preimage whose restriction to the omitted-coordinate
    face is constant. The shear is injective. -/
def CanLift (e : ι → ℕ) (J : Finset ι) (f : Polynomial (MvPolynomial ι ℝ)) : Prop :=
  ∃ u : Mult ι, shear (tick e) u = inflate (lengthD e) f ∧
    ∃ c : ℝ, face (bad J) u = C c

variable {e : ι → ℕ} {J : Finset ι} {f g : Polynomial (MvPolynomial ι ℝ)}

lemma CanLift.zero : CanLift e J 0 :=
  ⟨0,by rw [map_zero,map_zero],0,by rw [map_zero,map_zero]⟩

lemma CanLift.plus (hf : CanLift e J f) (hg : CanLift e J g) : CanLift e J (f+g) := by
  obtain ⟨a,ha,c,hc⟩ := hf
  obtain ⟨b,hb,t,ht⟩ := hg
  exact ⟨a+b,by rw [map_add,map_add,ha,hb],c+t,by rw [map_add,map_add,hc,ht]⟩

lemma CanLift.smul (hf : CanLift e J f) (a : ℝ) : CanLift e J (a • f) := by
  obtain ⟨u,hu,c,hc⟩ := hf
  refine ⟨a • u,by rw [map_smul,map_smul,hu],a*c,?_⟩
  rw [map_smul,hc,map_mul]
  exact Algebra.smul_def a _

lemma one_term {n : ℕ} (α : ι →₀ ℕ) (c : ℝ) (h : weight e α ≤ n*lengthD e)
    (h' : weight e α = n*lengthD e → ∀ i ∈ J, α i=0) :
    CanLift e J (Polynomial.monomial n (monomial α c)) := by
  refine ⟨rename some (monomial α c) * X none ^ (n*lengthD e - weight e α),?_,?_⟩
  · rw [map_mul,shear_term,map_pow,shear_z,inflate_mono,mul_assoc,←pow_add,Nat.add_sub_of_le h]
  rcases h.eq_or_lt with eq|lt
  · rw [eq,Nat.sub_self,pow_zero,mul_one]
    exact select_term J α c (h' eq)
  have hz : face (bad J) (X none) = 0 := by simp [face]
  refine ⟨0,?_⟩
  rw [map_mul,map_pow,hz,zero_pow (Nat.sub_pos_of_lt lt).ne',mul_zero,map_zero]

lemma term_sum {n : ℕ} (he : ∀ i, 0 < e i) {F : MvPolynomial ι ℝ} (hf : Fits e J n F) :
    CanLift e J (Polynomial.monomial n F) := by
  rw [F.as_sum,map_sum]
  apply Finset.sum_induction
  · exact fun _ _ => CanLift.plus
  · exact CanLift.zero
  intro α ha
  obtain ⟨l,eq⟩ := cost_bound he hf ha
  exact one_term _ _ l eq

lemma all_lift {P : Body} {a : ℕ} (c : Chart P a) (F : algebra P) :
    CanLift c.e c.J F.val := by
  rcases F with ⟨u,hp⟩
  change CanLift c.e c.J u
  have h : u ∈ Submodule.span ℝ (pieces P) := by
    rw [←algebra_span]
    exact hp
  clear hp
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨n,j,H,hh,rfl⟩ := h
    exact term_sum c.pos (c.fit n j H hh)
  | zero => exact CanLift.zero
  | add _ _ _ _ hf hg => exact hf.plus hg
  | smul s _ _ hf => exact hf.smul s
end Persist.Horizon.Audit.Cone
