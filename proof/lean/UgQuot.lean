import UgRank

noncomputable section
namespace Persist.Horizon
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000
open MvPolynomial Nodes
namespace ProductCount

instance finite_fresh (t : Data) (s : Bool) (n j : ℕ) : Finite (Fresh t s n j) := by
  let f (v : Fresh t s n j) : Labels t s n j := ⟨v.val,v.property.1,v.property.2.1⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext
    (congrArg (fun w : Labels t s n j => w.val) h))

lemma add_grade (t : Data) (u v : Label t) : size (u+v) = size u + size v := by
  simp [size,sum_add_distrib]

lemma base_product (t : Data) (u v : Label t) : base t u * base t v = base t (u+v) := by
  rw [base,base,base,monomial_mul,tag_add,one_mul]

variable {t : Data} {s : Bool} {n j : ℕ}

abbrev BasisEq (t : Data) (s : Bool) : Prop :=
  ∀ a b, part (body t s) a b = Submodule.span ℝ (Set.range (rowForm t s a b))

lemma legal_mem (h : BasisEq t s) {v : Label t} (hv : charge t s v ≤ L*n) :
    base t v ∈ part (body t s) n (size v) := by
  rw [h]
  exact Submodule.subset_span ⟨⟨v,hv,rfl⟩,rfl⟩

lemma broken_mem (h : BasisEq t s) {v : Label t} (hv : broken t s n v) :
    base t v ∈ old (body t s) n (size v) := by
  obtain ⟨a,b,ha,hb,he,u,w,hu,hw,rfl⟩ := hv
  exact Submodule.subset_span ⟨a,b,size u,size w,ha,hb,he,(add_grade t u w).symm,
    base t u,legal_mem h hu,base t w,legal_mem h hw,(base_product t u w).symm⟩

def single (v : Fresh t s n j) : Form (body t s) := base t v.val
def see (v : Fresh t s n j) : Form (body t s) →ₗ[ℝ] ℝ := lcoeff ℝ (tag t v.val)

theorem spanning (h : BasisEq t s) (n j : ℕ) :
    part (body t s) n j = old (body t s) n j ⊔
      Submodule.span ℝ (Set.range (single (t:=t) (s:=s) (n:=n) (j:=j))) := by
  apply le_antisymm _ (sup_le (old_le ..) (Submodule.span_le.mpr ?_))
  · rw [h]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    by_cases hb : broken t s n v.val
    · have hu := broken_mem h hb
      rw [v.property.2] at hu
      exact Submodule.mem_sup_left hu
    let a : Fresh t s n j := ⟨v.val,v.property.1,v.property.2,hb⟩
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨a,rfl⟩)
  rintro _ ⟨v,rfl⟩
  have hx := legal_mem h v.property.1
  rw [v.property.2.1] at hx
  exact hx

theorem silent (h : BasisEq t s) (v : Fresh t s n j) {F : Form (body t s)}
    (hf : F ∈ old (body t s) n j) : see v F=0 := by
  refine Half.on_generators (v:=see v) ?_ hf
  rintro _ ⟨a,b,i,k,ha,hb,he,_,X,hX,Y,hY,rfl⟩
  rw [h] at hX hY
  let R (Y : Form (body t s)) := (see v).comp ((LinearMap.mul ℝ _).flip Y)
  let T (X : Form (body t s)) := (see v).comp (LinearMap.mul ℝ _ X)
  refine Half.on_generators (v:=R Y) ?_ hX
  rintro _ ⟨u,rfl⟩
  refine Half.on_generators (v:=T (base t u.val)) ?_ hY
  rintro _ ⟨w,rfl⟩
  change coeff (tag t v.val) (base t u.val * base t w.val)=0
  have hne : tag t (u.val+w.val) ≠ tag t v.val :=
    fun e => v.property.2.2 ⟨a,b,ha,hb,he,u.val,w.val,u.property.1,w.property.1,tag_inj t e⟩
  rw [base_product,base,coeff_monomial,if_neg hne]

end ProductCount

open ProductCount in
theorem counted_gen_of (t : Data) (s : Bool)
    (h : ∀ n j, Harmonic.part (body t s) n j =
      Submodule.span ℝ (Set.range (rowForm t s n j))) (n j : ℕ) :
    Harmonic.genCount (body t s) n j = Nat.card (Fresh t s n j) := by
  letI := Fintype.ofFinite (Fresh t s n j)
  rw [Nat.card_eq_fintype_card]
  refine Half.dual_count (P:=body t s) single see (spanning h n j) (fun i => silent h i) ?_
  intro i k
  change coeff (tag t i.val) (base t k.val) = _
  rw [base,coeff_monomial]
  by_cases he : i=k
  · subst k; simp
  rw [if_neg (fun e => he (Subtype.ext (tag_inj t e).symm)),if_neg he]

theorem counted_gen (t : Data) (s : Bool) (n j : ℕ) :
    genCount (body t s) n j = Nat.card (Fresh t s n j) :=
  counted_gen_of t s (part_basis t s) n j

end Persist.Horizon
