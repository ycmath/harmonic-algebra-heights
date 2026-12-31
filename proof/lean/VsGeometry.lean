import VsSites

noncomputable section
namespace Persist.Vertex
open GeoJoin Finset Growth Extension Growth.Parity
open CentralJoin (Quant)
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

variable {P Q : Body} {n m : ℕ} {x : Pt P} {y : Pt Q}

lemma left_split (v : P.V) (q : Quant Q) (hx : Splits P n x) :
    Splits (S P Q v) n (Sum.elim x 0) := by
  obtain ⟨u,hu,rfl⟩ := hx
  refine ⟨fun i => Sum.elim (u i) 0,fun i => site_P (s:=false) v q (hu i),?_⟩
  funext j
  change P.A ⊕ Q.A at j
  cases j <;> simp [sum_apply]

lemma right_split (v : P.V) (q : Quant Q) (hy : Splits Q m y) :
    Splits (S P Q v) m (Sum.elim (shift P v m) y) := by
  obtain ⟨f,hf,rfl⟩ := hy
  refine ⟨fun i => Sum.elim (shift P v 1) (f i),fun i => site_Q v q (hf i),?_⟩
  funext j
  change P.A ⊕ Q.A at j
  cases j <;> simp [sum_apply,shift]

theorem idp_S (v : P.V) (q : Quant Q) (hp : idp P) : idp (S P Q v) := by
  intro n z
  change _ ↔ Splits _ _ _
  refine ⟨?_,Splits.valid⟩
  intro hz
  obtain ⟨m,hm,hx,hy⟩ := split_site (s:=false) v q hz
  have hs := (left_split v q ((hp _ _).mp hx)).add (right_split v q ((q.idp _ _).mp hy))
  have e : Sum.elim (fst P Q v z - shift P v m) (0:Pt Q) +
      Sum.elim (shift P v m) (snd P Q v z) = z := by
    funext j
    change P.A ⊕ Q.A at j
    cases j <;> simp [fst,snd]
  rwa [Nat.sub_add_cancel hm,e] at hs

/-- Not only existence but every height-one interior lattice site is
preserved, and its Q coordinate is forced to zero. -/
theorem unit_iff (v : P.V) (q : Quant Q) (z : Pt (S P Q v)) :
    Center (S P Q v) 1 z ↔ Center P 1 (fst P Q v z) ∧ snd P Q v z = 0 := by
  haveI : Nonempty P.V := ⟨v⟩
  constructor
  · intro hz
    obtain ⟨m,hm,hx,hy⟩ := split_site (s:=true) v q hz
    have ha : 0 < 1-m := center_pos (P:=P) (n:=1-m) hx
    have e : m=0 := by omega
    subst m
    rw [Nat.sub_zero,shift_zero,sub_zero] at hx
    exact ⟨hx,zero_scene Q ⟨_,hy⟩⟩
  rintro ⟨hx,hy⟩
  refine (site_iff v q true 1 z).mpr ⟨0,by decide,?_,?_⟩
  · rw [shift_zero,sub_zero,Nat.sub_zero];exact hx
  rw [hy];exact inside_zero Q

theorem unit (v : P.V) (q : Quant Q) (hx : ∃ x,Center P 1 x) :
    ∃ z,Center (S P Q v) 1 z := by
  obtain ⟨x,hx⟩ := hx
  exact ⟨_,site_P (s:=true) v q hx⟩

theorem primitive (v : P.V) (q : Quant Q) (hp : Cap.Primitive P) :
    Cap.Primitive (S P Q v) := by
  intro m hm
  have lift (i : P.V) : ∃ j : (S P Q v).V,∀ k,(S P Q v).mat j (.inl k)=P.mat i k := by
    by_cases e : i=v
    · subst i
      exact ⟨.inr q.simple.ne.some,fun _ => rfl⟩
    exact ⟨.inl ⟨i,e⟩,fun _ => rfl⟩
  apply hp m
  intro i j k
  obtain ⟨a,ha⟩ := lift i
  obtain ⟨b,hb⟩ := lift j
  rw [←ha,←hb]
  exact hm a b _

theorem no_join (v : P.V) (q : Quant Q) (hx : ∃ x,Center P 1 x) :
    Unsplittable (S P Q v) ∧ NoFreeJoin (S P Q v) := by
  obtain ⟨z,hz⟩ := unit v q hx
  have hu := UnitGap.Geometry.interior_nocut hz
  exact ⟨hu,hu.noJoin⟩

end Persist.Vertex
