import ZhCost

/-! The unique integral and half-open parts of the homogeneous weights.
Everything is in the original lattice, with no saturation hypothesis. -/
noncomputable section
namespace Persist.Joint.Ordinary
open GeoJoin Finset
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000

namespace Box
variable {P : Body} {i n : ℕ}

structure Weights (P : Body) (x : Pt P) (i : ℕ) (c : P.V → ℝ) : Prop where
  pos : ∀ v, 0 ≤ c v
  height : (∑ v,c v) = i
  value : ∀ j,(x j:ℝ) = ∑ v,c v*node P v j

abbrev Base (P : Body) (i : ℕ) :=
  {x : Pt P // ∃ c : P.V → ℝ, Weights P x i c ∧ ∀ v,c v<1}

instance finiteBase (P : Body) (i : ℕ) : Finite (Base P i) := by
  haveI := scene_finite P i
  let f : Base P i → Scene P i := fun x => ⟨x.val,by
    obtain ⟨c,h,_⟩ := x.property
    exact ⟨c,h.pos,h.height,h.value⟩⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (congrArg (fun z : Scene P i => z.val) h))

abbrev Full (P : Body) (i n : ℕ) := {f : P.V → ℕ // i + (∑ v,f v)=n}
abbrev Index (P : Body) (n : ℕ) :=
  Σ i : Fin (Fintype.card P.V), Base P i.val × Full P i.val n

def vertices (P : Body) (f : P.V → ℕ) : Pt P := fun j => ∑ v,(f v:ℤ) * P.mat v j

lemma vertices_real (P : Body) (f : P.V → ℕ) (j : P.A) :
    (vertices P f j:ℝ) = ∑ v,(f v:ℝ) * node P v j := by
  simp [vertices,node]

lemma combine {c : P.V → ℝ} {x : Pt P} (h : Weights P x i c) (f : Full P i n) :
    Weights P (x+vertices P f.val) n (fun v => c v+f.val v) := by
  refine ⟨fun v => add_nonneg (h.pos v) (Nat.cast_nonneg _),?_,?_⟩
  · rw [sum_add_distrib,h.height,←Nat.cast_sum,←Nat.cast_add,f.property]
  intro j
  simp only [Pi.add_apply,Int.cast_add,h.value,vertices_real,add_mul,sum_add_distrib]

def fill (P : Body) (n : ℕ) (a : Index P n) : Scene P n :=
  ⟨a.2.1.val + vertices P a.2.2.val,by
    obtain ⟨c,h,_⟩ := a.2.1.property
    have w := combine h a.2.2
    exact ⟨_,w.pos,w.height,w.value⟩⟩

lemma integer_part {x y : ℝ} {m k : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x<1) (g : y<1) (he : x+m=y+k) : m=k := by
  rcases lt_trichotomy m k with h₁ | h₁ | h₁
  · have hp : (m:ℝ)+1 ≤ k := by exact_mod_cast (show m+1 ≤ k from h₁)
    linarith
  · exact h₁
  have hp : (k:ℝ)+1 ≤ m := by exact_mod_cast (show k+1 ≤ m from h₁)
  linarith

lemma fill_injective (p : Simple P) (n : ℕ) : Function.Injective (fill P n) := by
  rintro ⟨i,x,f⟩ ⟨k,y,g⟩ h
  obtain ⟨c,hc,pc⟩ := x.property
  obtain ⟨d,hd,pd⟩ := y.property
  have hu := combine hc f
  have hv := combine hd g
  have e : x.val+vertices P f.val = y.val+vertices P g.val := congrArg Subtype.val h
  have he := Cap.Cut.unique p.ind (hu.height.trans hv.height.symm)
    (fun j => (hu.value j).symm.trans (by rw [e];exact hv.value j))
  have hfg : f.val=g.val := funext fun v =>
    integer_part (hc.pos v) (hd.pos v) (pc v) (pd v) (congrFun he v)
  have hik : i=k := by
    have hl := f.property
    have hr := g.property
    rw [hfg] at hl
    exact Fin.ext (by omega)
  subst k
  have hf : f=g := Subtype.ext hfg
  rw [hf] at e
  have hx : x=y := Subtype.ext (add_right_cancel e)
  rw [hx,hf]

lemma fill_surjective (p : Simple P) (n : ℕ) : Function.Surjective (fill P n) := by
  haveI := p.ne
  rintro ⟨x,c,hc,hs,he⟩
  let f : P.V → ℕ := fun v => ⌊c v⌋₊
  let r : P.V → ℝ := fun v => c v - f v
  have hr (v : P.V) : 0≤r v := sub_nonneg.mpr (Nat.floor_le (hc v))
  have hu (v : P.V) : r v<1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)
  have hf : (∑ v,f v) ≤ n := by
    have h : ∑ v,(f v:ℝ) ≤ (n:ℝ) := (sum_le_sum fun v _ => Nat.floor_le (hc v)).trans_eq hs
    exact_mod_cast h
  let k := n - ∑ v,f v
  have hk : (∑ v,r v) = (k:ℝ) := by
    simp only [r,sum_sub_distrib,hs,←Nat.cast_sum,k,Nat.cast_sub hf]
  have hi : k < Fintype.card P.V := by
    have h : (∑ v,r v) < ∑ _v : P.V,(1:ℝ) :=
      sum_lt_sum_of_nonempty univ_nonempty fun v _ => hu v
    rw [hk,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    exact_mod_cast h
  have hw : Weights P (x-vertices P f) k r := by
    refine ⟨hr,hk,?_⟩
    intro j
    simp only [r,Pi.sub_apply,Int.cast_sub,he,vertices_real,sub_mul,sum_sub_distrib]
  refine ⟨⟨⟨k,hi⟩,⟨_,r,hw,hu⟩,⟨f,Nat.sub_add_cancel hf⟩⟩,?_⟩
  exact Subtype.ext (sub_add_cancel _ _)

def scene_equiv (p : Simple P) (n : ℕ) : Index P n ≃ Scene P n :=
  Equiv.ofBijective _ ⟨fill_injective p n,fill_surjective p n⟩

end Box
end Persist.Joint.Ordinary
