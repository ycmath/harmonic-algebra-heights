import JoinModel

noncomputable section
namespace GeoJoin
open Finset Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
variable {n j k d m L : ℕ}

theorem group_ind {I J R : Type} [DecidableEq I] {a : I → R → ℂ} (hi : LinearIndependent ℂ a)
    (s : Finset J) (f : J → I) (c : J → ℂ)
    (h : ∀ x,∑ j ∈ s,c j * a (f j) x=0) (i : J) (hi' : i∈s) :
    ∑ j ∈ s with f j=f i,c j=0 := by
  let S := s.image f
  let g := fun z => ∑ j ∈ s with f j=z,c j
  have he : ∑ z ∈ S,g z • a z=0 := by
    funext x
    simp only [sum_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,g,sum_mul]
    rw [←h x,←sum_fiberwise_of_maps_to (g:=f) (t:=S) (s:=s) (fun j hj => mem_image_of_mem _ hj)
      (fun j => c j*a (f j) x)]
    refine sum_congr rfl (fun z _ => sum_congr rfl fun j hj => ?_)
    rw [(mem_filter.mp hj).2]
  exact (linearIndependent_iff'.mp hi) S g he (f i) (mem_image_of_mem _ hi')

theorem powers_ind : LinearIndependent ℂ (fun i : ℕ => fun z : ℂ => z^i) := by
  rw [linearIndependent_iff']
  intro s g h i hi
  have he : (∑ j ∈ s, C (g j)*X^j : ℂ[X])=0 := by
    apply Polynomial.funext
    intro x
    simpa only [Polynomial.eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,eval_zero,sum_apply,Pi.smul_apply,
      Pi.zero_apply,smul_eq_mul] using congrFun h x
  have hf := congrArg (fun p : ℂ[X] => p.coeff i) he
  simp [Polynomial.finset_sum_coeff, coeff_C_mul,coeff_X_pow,hi] at hf
  exact hf

variable {P Q : Body} {A : Code P} {B : Code Q}
theorem joined_ind (ha : Basis A) (hb : Basis B)
    (F : ℕ → A.D × B.D × ℂ → Poly (fuse P Q)) :
    LinearIndependent ℂ (joined A B F).sym := by
  rw [linearIndependent_iff']
  change ∀ (s : Finset (A.I × B.I × ℕ)) (g : A.I × B.I × ℕ → ℂ), _ → _
  intro s g h i hi
  have h₁ (x : A.D) (y : B.D) (z : ℂ) :
      ∑ j ∈ s,g j * (A.sym j.1 x * B.sym j.2.1 y * z^j.2.2)=0 := by
    have he := congrFun h (x,y,z)
    simpa only [joined,sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using he
  let s₁ := s.filter (fun j => j.1=i.1)
  let s₂ := s₁.filter (fun j => j.2.1=i.2.1)
  have hi₁ : i∈s₁ := mem_filter.mpr ⟨hi,rfl⟩
  have hi₂ : i∈s₂ := mem_filter.mpr ⟨hi₁,rfl⟩
  have h₂ (y : B.D) (z : ℂ) :
      ∑ j ∈ s₁,(g j*z^j.2.2)*B.sym j.2.1 y=0 := by
    apply group_ind ha.independent s Prod.fst (fun j => (g j*z^j.2.2)*B.sym j.2.1 y) _ i hi
    intro x
    rw [←h₁ x y z]
    exact sum_congr rfl (fun j _ => by ring)
  have h₃ (z : ℂ) : ∑ j ∈ s₂,g j*z^j.2.2=0 :=
    group_ind hb.independent s₁ (fun j => j.2.1) (fun j => g j*z^j.2.2) (fun y => h₂ y z) i hi₁
  have hh := group_ind powers_ind s₂ (fun j => j.2.2) g h₃ i hi₂
  symm
  refine hh.symm.trans ?_
  apply sum_eq_single
  · intro j hj hn
    obtain ⟨hj,hz⟩ := mem_filter.mp hj
    obtain ⟨hj,hy⟩ := mem_filter.mp hj
    exact False.elim (hn (Prod.ext (mem_filter.mp hj).2 (Prod.ext hy hz)))
  exact fun hn => False.elim (hn (mem_filter.mpr ⟨hi₂,rfl⟩))

end GeoJoin
