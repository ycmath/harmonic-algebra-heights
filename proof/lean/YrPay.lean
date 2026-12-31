import YrCloud
import YrMarks

/-! Splitting one exponent of a profile is additive exactly when
both the selected coordinate and the other coordinates split
additively. Subadditivity forbids compensation across coordinates. -/
noncomputable section
namespace Persist.Twelve.Read
open Finset
open scoped Classical
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 210000

variable {σ : Type} [Fintype σ] {i : σ} {v : σ → ℕ}

lemma pay_zero (c : σ → Shape) : pay c 0=0 := by simp [pay,zero_bill]
lemma size_zero : size (0 : σ → ℕ)=0 := by simp [size]

lemma size_le_pay (c : σ → Shape) (h : ∀ i, OK (c i)) (v : σ → ℕ) :
    size v ≤ pay c v := sum_le_sum fun i _ => Pack.ge _ (h i) _

lemma pay_sub (c : σ → Shape) (h : ∀ i, OK (c i)) (x y : σ → ℕ) :
    pay c (x+y) ≤ pay c x + pay c y := by
  rw [pay,pay,pay,←sum_add_distrib]
  exact sum_le_sum fun i _ => Pack.subadd _ (h i) _ _

lemma pay_set (c : σ → Shape) (a : ℕ) (hv : v i=0) :
    pay c (setAt v i a) = bill (c i) a + pay c v := by
  have e (j : σ) : bill (c j) (setAt v i a j) =
      (if j=i then bill (c i) a else 0) + bill (c j) (v j) := by
    by_cases h : j=i
    · subst j;simp [hv,zero_bill]
    rw [there _ _ _ _ h,if_neg h,zero_add]
  simp only [pay,e,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

lemma size_set (a : ℕ) (hv : v i=0) :
    size (setAt v i a)=a+size v := by
  have e (j : σ) : setAt v i a j = (if j=i then a else 0) + v j := by
    by_cases h : j=i
    · subst j;simp [hv]
    rw [there _ _ _ _ h,if_neg h,zero_add]
  simp only [size,e,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

def path (c : σ → Shape) (v : σ → ℕ) (z : ℕ) :=
  ∃ x y, x+y=v ∧ pay c x=z ∧ pay c x + pay c y = pay c v

lemma path_update (c : σ → Shape) (h : ∀ i,OK (c i)) (a z : ℕ) (hv : v i=0) :
    path c (setAt v i a) z ↔
    ∃ k u, k≤a ∧ bill (c i) k+bill (c i) (a-k)=bill (c i) a ∧
      z=u+bill (c i) k ∧ path c v u := by
  constructor
  · rintro ⟨x,y,hxy,hx,he⟩
    let x' := setAt x i 0
    let y' := setAt y i 0
    have hi : x i + y i = a := (congrFun hxy i).trans (here _ _ _)
    have heq : x'+y'=v := by
      funext j
      by_cases e : j=i
      · subst j;simp [x',y',hv]
      rw [Pi.add_apply,show x' j=x j from there _ _ _ _ e,
          show y' j=y j from there _ _ _ _ e]
      exact (congrFun hxy j).trans (there _ _ _ _ e)
    have h₁ : pay c x = bill (c i) (x i)+pay c x' :=
      (congrArg (pay c) (restore x i 0)).symm.trans (pay_set c _ (here x i 0))
    have h₂ : pay c y = bill (c i) (y i)+pay c y' :=
      (congrArg (pay c) (restore y i 0)).symm.trans (pay_set c _ (here y i 0))
    have hr := pay_sub c h x' y'
    rw [heq] at hr
    have hs := Pack.subadd _ (h i) (x i) (y i)
    rw [hi] at hs
    rw [pay_set c _ hv] at he
    refine ⟨x i,pay c x',by omega,?_,by omega,x',y',heq,rfl,by omega⟩
    rw [show a-x i=y i by omega]
    omega
  rintro ⟨k,u,hle,hk,rfl,x,y,hxy,rfl,he⟩
  have hi : x i + y i=0 := (congrFun hxy i).trans hv
  refine ⟨setAt x i k,setAt y i (a-k),?_,?_,?_⟩
  · funext j
    by_cases e : j=i
    · subst j;simp [Nat.add_sub_of_le hle]
    rw [Pi.add_apply,there _ _ _ _ e,there _ _ _ _ e,there _ _ _ _ e]
    exact congrFun hxy j
  · rw [pay_set c k (show x i=0 by omega),add_comm]
  rw [pay_set c k (show x i=0 by omega),pay_set c _ (show y i=0 by omega),
    pay_set c _ hv]
  omega

end Persist.Twelve.Read
