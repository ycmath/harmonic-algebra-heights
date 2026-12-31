import VsGeometry

noncomputable section
namespace Persist.Vertex
open GeoJoin Finset Growth
open CentralJoin (Quant)
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

variable {P Q : Body} {s : Bool} {n m : ℕ}

abbrev First (Q : Body) (m : ℕ) :=
  {y : Pt Q // inside Q m y ∧ ∀ l,inside Q l y → m ≤ l}

instance first_finite (Q : Body) (m : ℕ) : Finite (First Q m) := by
  haveI := scene_finite Q m
  exact Finite.of_injective (fun y : First Q m => (⟨y.val,y.property.1⟩ : Scene Q m))
    (fun _ _ h => Subtype.ext (congrArg (fun z : Scene Q m => z.val) h))

theorem first_zero (Q : Body) : Nat.card (First Q 0) = Nat.card (Scene Q 0) :=
  Nat.card_congr (Equiv.subtypeEquivRight (fun _ => and_iff_left (fun _ _ => Nat.zero_le _)))

def widen (q : Quant Q) (m : ℕ) : Scene Q m ⊕ First Q (m+1) → Scene Q (m+1) :=
  Sum.elim (fun y => ⟨y.val,q.enlarge (Nat.le_succ m) y.property⟩)
    (fun z => ⟨z.val,z.property.1⟩)

theorem widen_bij (q : Quant Q) (m : ℕ) : Function.Bijective (widen q m) := by
  constructor
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : Scene Q (m+1) => z.val) h))
    · have e : x.val=y.val := congrArg Subtype.val h
      exact (Nat.not_succ_le_self _ (y.property.2 _ (e ▸ x.property))).elim
    · have e : x.val=y.val := congrArg Subtype.val h
      exact (Nat.not_succ_le_self _ (x.property.2 _ (e.symm ▸ y.property))).elim
    exact congrArg Sum.inr (Subtype.ext (congrArg (fun z : Scene Q (m+1) => z.val) h))
  rintro ⟨y,hy⟩
  by_cases hm : inside Q m y
  · exact ⟨.inl ⟨y,hm⟩,rfl⟩
  refine ⟨.inr ⟨y,hy,?_⟩,rfl⟩
  intro l hl
  exact Nat.lt_of_not_ge (fun h => hm (q.enlarge h hl))

theorem first_succ (q : Quant Q) (m : ℕ) :
    Nat.card (Scene Q (m+1)) = Nat.card (Scene Q m) + Nat.card (First Q (m+1)) := by
  haveI := scene_finite Q m
  rw [←Nat.card_congr (Equiv.ofBijective _ (widen_bij q m)),Nat.card_sum]

abbrev Band (P Q : Body) (s : Bool) (n : ℕ) :=
  Σ i : Fin (n+1), First Q i.val × Subtype (sites s P (n-i.val))

def fill (v : P.V) (q : Quant Q) (s : Bool) (n : ℕ) (a : Band P Q s n) :
    Subtype (sites s (S P Q v) n) :=
  ⟨port P Q v a.1.val a.2.2.val a.2.1.val, by
    have h := site_port v q a.2.2.property a.2.1.property.1
    rwa [Nat.sub_add_cancel (Nat.le_of_lt_succ a.1.isLt)] at h⟩

lemma fill_inj (v : P.V) (q : Quant Q) (s : Bool) (n : ℕ) :
    Function.Injective (fill v q s n) := by
  rintro ⟨i,y,x⟩ ⟨j,t,z⟩ h
  have hw := congrArg Subtype.val h
  have e : y.val=t.val := congrArg (snd P Q v) hw
  have hi := y.property.2 j.val (e.symm ▸ t.property.1)
  have hj := t.property.2 i.val (e ▸ y.property.1)
  have he : i=j := Fin.ext (le_antisymm hi hj)
  subst j
  have hy : y=t := Subtype.ext e
  have hx : x=z := Subtype.ext (add_right_cancel
    (show x.val+shift P v i.val=z.val+shift P v i.val from congrArg (fst P Q v) hw))
  rw [hy,hx]

lemma first_site (v : P.V) (q : Quant Q) {z : Pt (S P Q v)}
    (hz : sites s (S P Q v) n z) :
    ∃ m : ℕ,m ≤ n ∧ sites s P (n-m) (fst P Q v z - shift P v m) ∧
      inside Q m (snd P Q v z) ∧ ∀ l,inside Q l (snd P Q v z) → m ≤ l := by
  obtain ⟨j,hj,hx,hy⟩ := split_site v q hz
  have he : ∃ l,inside Q l (snd P Q v z) := ⟨_,hy⟩
  let m := Nat.find he
  have hm : m ≤ j := Nat.find_min' he hy
  refine ⟨m,hm.trans hj,?_,Nat.find_spec he,fun _ h => Nat.find_min' he h⟩
  have hu := extend hx (shift_mem P v (j-m))
  have ee : fst P Q v z - shift P v j + shift P v (j-m) =
      fst P Q v z - shift P v m := by
    rw [show shift P v j=shift P v m+shift P v (j-m) by
      rw [←shift_add,Nat.add_sub_of_le hm]]
    abel
  rwa [show n-j+(j-m)=n-m by omega,ee] at hu

theorem fill_bij (v : P.V) (q : Quant Q) (s : Bool) (n : ℕ) :
    Function.Bijective (fill v q s n) := by
  refine ⟨fill_inj v q s n,?_⟩
  rintro ⟨z,hz⟩
  obtain ⟨m,hm,hx,hy,hl⟩ := first_site v q hz
  exact ⟨⟨⟨m,Nat.lt_succ_of_le hm⟩,⟨_,hy,hl⟩,⟨_,hx⟩⟩,Subtype.ext (repack P Q v m z)⟩

theorem card_sum (v : P.V) (q : Quant Q) (s : Bool) (n : ℕ) :
    Nat.card (Subtype (sites s (S P Q v) n)) =
      ∑ i : Fin (n+1), Nat.card (First Q i.val) * Nat.card (Subtype (sites s P (n-i.val))) := by
  haveI := Growth.sites_finite s P
  rw [←Nat.card_congr (Equiv.ofBijective _ (fill_bij v q s n)),Nat.card_sigma]
  simp only [Nat.card_prod]

end Persist.Vertex
