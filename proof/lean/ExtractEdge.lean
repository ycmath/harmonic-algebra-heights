import Extract

noncomputable section
namespace Persist.Horizon.Audit.Cone
open GeoJoin Harmonic MvPolynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

open Finset
variable {ι : Type} [Fintype ι]

namespace Boundary

def Edge (e : ι → ℕ) (J : Finset ι) (f : Polynomial (MvPolynomial ι ℝ)) : Prop :=
  ∃ u : Mult ι, shear (tick e) u = inflate (lengthD e) f ∧ X none ∣ u - proj J u

variable {e : ι → ℕ} {J : Finset ι} {f g : Polynomial (MvPolynomial ι ℝ)}

lemma Edge.zero : Edge e J 0 :=
  ⟨0,by rw [map_zero,map_zero],by rw [map_zero,sub_zero]; exact dvd_zero _⟩

lemma Edge.plus (hf : Edge e J f) (hg : Edge e J g) : Edge e J (f+g) := by
  obtain ⟨a,ha,hc⟩ := hf
  obtain ⟨b,hb,ht⟩ := hg
  refine ⟨a+b,by rw [map_add,map_add,ha,hb],?_⟩
  rw [map_add,add_sub_add_comm]
  exact dvd_add hc ht

lemma Edge.smul (hf : Edge e J f) (a : ℝ) : Edge e J (a • f) := by
  obtain ⟨u,hu,hc⟩ := hf
  refine ⟨a • u,by rw [map_smul,map_smul,hu],?_⟩
  rw [map_smul,←smul_sub,Algebra.smul_def]
  exact dvd_mul_of_dvd_right hc _

lemma edge_mono {n : ℕ} (α : ι →₀ ℕ) (c : ℝ) (h : weight e α ≤ n*lengthD e)
    (h' : weight e α = n*lengthD e → ∀ i ∈ J, α i=0) :
    Edge e J (Polynomial.monomial n (monomial α c)) := by
  refine ⟨rename some (monomial α c) * X none ^ (n*lengthD e - weight e α),?_,?_⟩
  · rw [map_mul,shear_term,map_pow,shear_z,inflate_mono,mul_assoc,←pow_add,Nat.add_sub_of_le h]
  rcases h.eq_or_lt with eq|lt
  · rw [eq,Nat.sub_self,pow_zero,mul_one,fix_term (h' eq),sub_self]
    exact dvd_zero _
  have hpos := (Nat.sub_pos_of_lt lt).ne'
  rw [map_mul,map_pow,proj_zero,zero_pow hpos,mul_zero,sub_zero]
  exact dvd_mul_of_dvd_right (dvd_pow_self _ hpos) _

lemma edge_sum {n : ℕ} (he : ∀ i, 0 < e i) {F : MvPolynomial ι ℝ} (hf : Fits e J n F) :
    Edge e J (Polynomial.monomial n F) := by
  rw [F.as_sum,map_sum]
  apply Finset.sum_induction
  · exact fun _ _ => Edge.plus
  · exact Edge.zero
  intro α ha
  obtain ⟨l,eq⟩ := cost_bound he hf ha
  exact edge_mono _ _ l eq

lemma edge_all {P : Body} {a : ℕ} (c : Chart P a) (F : algebra P) :
    Edge c.e c.J F.val := by
  rcases F with ⟨u,hp⟩
  change Edge c.e c.J u
  have h : u ∈ Submodule.span ℝ (pieces P) := by
    rw [←algebra_span]
    exact hp
  clear hp
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨n,j,H,hh,rfl⟩ := h
    exact edge_sum c.pos (c.fit n j H hh)
  | zero => exact Edge.zero
  | add _ _ _ _ hf hg => exact hf.plus hg
  | smul s _ _ hf => exact hf.smul s

lemma kernel_dvd {P : Body} {r : ℕ} (c : Chart P r) (f : algebra P)
    (hf : extract c.J (c.into f) = 0) :
    X none ∣ c.into f := by
  obtain ⟨y,hy,dv⟩ := edge_all c f
  have eq : y = c.into f := shear_inj _ (hy.trans (c.equation f).symm)
  rw [eq,proj,AlgHom.comp_apply,hf,map_zero,sub_zero] at dv
  exact dv

end Boundary
end Persist.Horizon.Audit.Cone
