import YrRead

/-! The finite comparison box for a list of enabled coordinates.
The bound 17 suffices on both sides. Every disabled coordinate is zero. -/
noncomputable section
namespace Persist.Twelve.Read
open Finset
open scoped Classical
set_option maxHeartbeats 2100000

lemma sumTo_eq (f : ℕ → ℕ) (m : ℕ) : sumTo f m = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp [sumTo]
  | succ m ih => rw [sumTo,ih,sum_range_succ]

variable {σ : Type} [Fintype σ]

def cloud (E : List σ) : Finset (σ → ℕ) :=
  Fintype.piFinset (fun i => if i ∈ E then range 18 else {0})

lemma mem_cloud (E : List σ) (v : σ → ℕ) : v ∈ cloud E ↔
    ∀ i, (i ∈ E → v i ≤ 17) ∧ (i ∉ E → v i=0) := by
  rw [cloud,Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  by_cases h : i ∈ E
  · simp [h,Nat.lt_succ_iff]
  simp [h]

lemma cloud_nil : cloud ([] : List σ) = {0} := by
  ext v
  rw [mem_cloud,mem_singleton]
  constructor
  · exact fun h => funext fun i => (h i).2 (by simp)
  rintro rfl
  simp

lemma off {i : σ} {E : List σ} {v : σ → ℕ}
    (hi : i∉E) (hv : v ∈ cloud E) : v i=0 :=
  ((mem_cloud ..).mp hv i).2 hi

def setAt (v : σ → ℕ) (i : σ) (a : ℕ) := Function.update v i a

omit [Fintype σ] in
@[simp] lemma here (v : σ → ℕ) (i : σ) (a : ℕ) : setAt v i a i=a := by simp [setAt]
omit [Fintype σ] in
lemma there (v : σ → ℕ) (i : σ) (a : ℕ) (j : σ) (h : j≠i) :
    setAt v i a j = v j := Function.update_of_ne h _ _

omit [Fintype σ] in
@[simp] lemma restore (v : σ → ℕ) (i : σ) (b : ℕ) :
    setAt (setAt v i b) i (v i) = v := by simp [setAt]

lemma split_cloud (E : List σ) (i : σ) (hi : i∉E) (f : (σ → ℕ) → ℕ) :
    (∑ v ∈ cloud (i::E), f v) =
      ∑ a ∈ range 18, ∑ v ∈ cloud E, f (setAt v i a) := by
  rw [←sum_product (f:=fun p : ℕ × (σ → ℕ) => f (setAt p.2 i p.1))]
  symm
  refine sum_bij (fun p _ => setAt p.2 i p.1) ?_ ?_ ?_ ?_
  · rintro ⟨a,v⟩ h
    obtain ⟨ha,hv⟩ := mem_product.mp h
    change setAt v i a ∈ cloud (i::E)
    rw [mem_cloud]
    intro j
    by_cases e : j=i
    · subst j
      have hh : a < 18 := mem_range.mp ha
      exact ⟨fun _ => by rw [here];omega,fun w => (w List.mem_cons_self).elim⟩
    rw [there _ _ _ _ e]
    simpa [e] using (mem_cloud E v).mp hv j
  · rintro ⟨a,v⟩ h ⟨b,u⟩ g he
    have hi' := congrFun he i
    change setAt v i a i = setAt u i b i at hi'
    rw [here,here] at hi'
    refine Prod.ext hi' ?_
    funext j
    by_cases e : j=i
    · subst j
      exact (off hi (mem_product.mp h).2).trans (off hi (mem_product.mp g).2).symm
    exact (there v i a j e).symm.trans ((congrFun he j).trans (there u i b j e))
  · intro v hv
    refine ⟨(v i,setAt v i 0),mem_product.mpr ⟨?_,?_⟩,restore ..⟩
    · exact mem_range.mpr (Nat.lt_succ_of_le (((mem_cloud ..).mp hv i).1 List.mem_cons_self))
    rw [mem_cloud]
    intro j
    by_cases e : j=i
    · subst j;simp
    dsimp only
    rw [there _ _ _ _ e]
    simpa [e] using (mem_cloud (i::E) v).mp hv j
  · intro x _
    rfl

end Persist.Twelve.Read
