import H0Base

noncomputable section
namespace Persist.UnitGap
open GeoJoin Harmonic Finset Growth
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

open MvPolynomial Stack
namespace Stairs
variable {σ : Type} [Fintype σ] {d : ℕ}
def site (u : ℤ) (y : σ → ℤ) : Option σ → ℤ := fun i => i.elim u y
def add (a : σ → ℤ) (v : σ → ℕ) : σ → ℤ := fun i => a i + v i
def nodeAt (x : ℕ → ℤ) (y : ℕ → σ → ℤ) (i : ℕ) (v : σ → ℕ) :=
  site (x i) (add (y i) v)

lemma grid (a : σ → ℤ) (F : Mp σ) (hd : F.totalDegree ≤ d)
    (hz : ∀ p : σ → ℕ, (∑ i,p i) ≤ d → eval (realAt (add a p)) F=0) : F=0 := by
  obtain ⟨G,hg,he⟩ := Growth.Grid.pull (LinearMap.id : (σ → ℝ) →ₗ[ℝ] (σ → ℝ)) (realAt a) F
  have ht : G=0 := by
    by_contra h
    obtain ⟨p,hp,hv⟩ := Growth.Grid.witness h
    apply hv
    rw [he]
    have e : (LinearMap.id : (σ → ℝ) →ₗ[ℝ] (σ → ℝ)) (fun i => (p i:ℝ))+realAt a=realAt (add a p) := by
      funext i
      simp [realAt,add,add_comm]
    rw [e]
    exact hz _ (hp.trans (hg.trans hd))
  refine MvPolynomial.funext fun x => ?_
  have hx := he (x-realAt a)
  rw [ht,map_zero,LinearMap.id_apply,sub_add_cancel] at hx
  rw [map_zero,hx]

def v (t : ℤ) (a : Option σ) : Mp σ := a.elim (C (t:ℝ)) X

omit [Fintype σ] in
lemma evaluated (t : ℤ) (F : Mp (Option σ)) :
    Polynomial.eval (C (t:ℝ)) (optionEquivLeft ℝ σ F) = aeval (v t) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g a b => rw [map_add,Polynomial.eval_add,a,b,map_add]
  | mul_X f i a =>
    rw [map_mul,Polynomial.eval_mul,a,map_mul,aeval_X]
    cases i <;> simp [v]

lemma first_zero (a : ℤ) (y : σ → ℤ) (F : Mp (Option σ)) (hd : F.totalDegree ≤ d)
    (hz : ∀ p : σ → ℕ, (∑ i,p i) ≤ d → eval (realAt (site a (add y p))) F = 0) :
    (X none-C (a:ℝ)) ∣ F := by
  let e : σ ↪ Option σ := ⟨some,Option.some_injective _⟩
  have hi : Face.Axis.Fixed e (v a) := fun _ => rfl
  have ho : Face.Axis.Outside e (v a) := by
    rintro (_|i) h
    · exact ⟨_,rfl⟩
    exact (h ⟨i,rfl⟩).elim
  have hm : aeval (v a) F = 0 := by
    apply grid y _ ((Face.Axis.degree hi ho F).trans hd)
    intro p hp
    rw [Face.eval_sub]
    have eq : (fun i => eval (realAt (add y p)) (v a i)) = realAt (site a (add y p)) := by
      funext i
      cases i <;> simp [realAt,v,site]
    rw [eq]
    exact hz p hp
  obtain ⟨G,hG⟩ := Polynomial.dvd_iff_isRoot.mpr (show Polynomial.IsRoot
    (optionEquivLeft ℝ σ F) (C (a:ℝ)) by rw [Polynomial.IsRoot,evaluated,hm])
  refine ⟨(optionEquivLeft ℝ σ).symm G,?_⟩
  apply (optionEquivLeft ℝ σ).injective
  rw [map_mul,AlgEquiv.apply_symm_apply,map_sub,optionEquivLeft_X_none,optionEquivLeft_C,hG]

omit [Fintype σ] in
lemma factor_degree (a : ℤ) (G : Mp (Option σ)) (hne : G≠0) :
    ((X none - C (a:ℝ))*G).totalDegree = 1 + G.totalDegree := by
  have hn : (X none - C (a:ℝ) : Mp (Option σ)).totalDegree = 1 := by
    have e := totalDegree_add (X none - C (a:ℝ) : Mp (Option σ)) (C (a:ℝ))
    have f := totalDegree_sub (X none : Mp (Option σ)) (C (a:ℝ))
    rw [sub_add_cancel,totalDegree_X,totalDegree_C] at e
    rw [totalDegree_X,totalDegree_C] at f
    omega
  have h : (X none-C (a:ℝ) : Mp (Option σ)) ≠ 0 := by
    intro e;rw [e,totalDegree_zero] at hn;omega
  rw [totalDegree_mul_of_isDomain h hne,hn]

theorem moving (x : ℕ → ℤ) (y : ℕ → σ → ℤ) (hx : Function.Injective x)
    (F : Mp (Option σ)) (hd : F.totalDegree ≤ d)
    (hz : ∀ i p, i+(∑ j,p j) ≤ d → eval (realAt (nodeAt x y i p)) F=0) : F=0 := by
  induction d generalizing x y F with
  | zero =>
    have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)
    have h := hz 0 0 (by simp)
    rw [he,eval_C] at h
    rw [he,h,map_zero]
  | succ d ih =>
    obtain ⟨G,rfl⟩ := first_zero (x 0) (y 0) F hd (fun p hp => hz 0 p (by omega))
    by_cases hg : G=0
    · rw [hg,mul_zero]
    rw [factor_degree _ G hg] at hd
    have eq := ih (fun i => x (i+1)) (fun i => y (i+1))
      (fun i j h => Nat.add_right_cancel (hx h)) G (by omega) (by
        intro i p he
        have h := hz (i+1) p (by omega)
        rw [map_mul,map_sub,eval_X,eval_C] at h
        exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Int.cast_injective.ne
          (hx.ne (Nat.succ_ne_zero i)))))
    rw [eq,mul_zero]
end Stairs

end Persist.UnitGap
