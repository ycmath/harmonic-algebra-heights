import UeRows

/-! Strip the full period of each regular coordinate. This is the
variable-period form of DcBox from the height-one construction. -/
noncomputable section
namespace Persist.Horizon.Corner
open GeoJoin Finset Reeve Polynomial Partners Growth
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000

variable {t : Data}

def tick (s : Bool) (i : Reg t) (x : Pair t) : Pair t :=
  (x.1,x.2+Pi.single i (radix t s i))

lemma self (s : Bool) (i : Reg t) (x : Pair t) :
    (tick s i x).2 i = x.2 i + radix t s i := by simp [tick]

lemma other (s : Bool) (x : Pair t) {i j : Reg t} (h : j ≠ i) :
    (tick s i x).2 j = x.2 j := by simp [tick,Pi.single_eq_of_ne h]

lemma cost_step (s : Bool) (i : Reg t) (x : Pair t) :
    fee t s (tick s i x) = 1 + fee t s x := by
  have hx : pay (coin t s) (tick s i x).2 = pay (coin t s) x.2 + L := by
    have e (j : Reg t) :
        bill (coin t s j) ((tick s i x).2 j) =
        bill (coin t s j) (x.2 j) + (if j=i then L else 0) := by
      by_cases h : j=i
      · subst j
        rw [self,if_pos rfl,radix,Pack.step _ (coin_ok ..)]
      rw [other _ _ h,if_neg h,add_zero]
    simp only [pay,e,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  rw [fee,fee,hx,show (tick s i x).1=x.1 from rfl,←add_assoc,level_step]

lemma ord_step (s : Bool) (i : Reg t) (x : Pair t) :
    ord t (tick s i x) = radix t s i + ord t x := by
  simp [ord,size,tick,sum_add_distrib,Pi.single_apply]
  omega

abbrev Clip (s : Bool) (S : Finset (Reg t)) :=
  {x : Pair t // ∀ i ∈ S, x.2 i < radix t s i}
def clip (s : Bool) (S : Finset (Reg t)) : Levels (Clip s S) :=
  (rows t s).restrict Subtype.val Subtype.val_injective

lemma step (s : Bool) (S : Finset (Reg t)) (i : Reg t) (hi : i ∉ S) :
    (bn 1 (radix t s i) : GradedSeries) * (clip s S).gen = (clip s (insert i S)).gen := by
  let f (x : Clip s S) : Clip s S :=
    ⟨tick s i x.val, fun j hj => by
       rw [other _ _ (show j ≠ i from fun h => hi (h ▸ hj))]
       exact x.property j hj⟩
  let g (x : Clip s (insert i S)) : Clip s S :=
    ⟨x.val,fun j hj => x.property j (mem_insert_of_mem hj)⟩
  have hinj : Function.Injective g :=
    fun _ _ h => Subtype.ext (congrArg (fun u : Clip s S => u.val) h)
  suffices (bn 1 (radix t s i) : GradedSeries) * (clip s S).gen =
      ((clip s S).restrict g hinj).gen from this
  refine Levels.strip (clip s S) f g ?_ hinj ?_ ?_ _ _
    (fun x => cost_step s i x.val) (fun x => ord_step s i x.val)
  · intro x y he
    have h : tick s i x.val = tick s i y.val := congrArg Subtype.val he
    have h1 := congrArg Prod.fst h
    exact Subtype.ext (Prod.ext h1
      (add_right_cancel (show x.val.2 + Pi.single i (radix t s i) =
        y.val.2 + Pi.single i (radix t s i) from congrArg Prod.snd h)))
  · intro x y he
    have ht : (tick s i x.val).2 i = y.val.2 i :=
      congrFun (congrArg Prod.snd (congrArg Subtype.val he)) i
    rw [self] at ht
    have := y.property i (mem_insert_self _ _)
    omega
  intro x
  by_cases hx : x.val.2 i < radix t s i
  · right
    refine ⟨⟨x.val,?_⟩,rfl⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact hx
    exact x.property _ h
  · left
    let z : Pair t := (x.val.1,fun j => if j=i then x.val.2 i - radix t s i else x.val.2 j)
    have hz : ∀ j ∈ S,z.2 j < radix t s j := by
      intro j hj
      have h : j ≠ i := fun h => hi (h ▸ hj)
      simpa only [z,if_neg h] using x.property j hj
    refine ⟨⟨z,hz⟩,Subtype.ext (Prod.ext rfl ?_)⟩
    change (tick s i z).2 = x.val.2
    funext j
    by_cases h : j=i
    · subst j
      simpa [self,z] using Nat.sub_add_cancel (le_of_not_gt hx)
    rw [other _ _ h]
    exact if_neg h

open CentralJoin.Seed.Periods (reindex)

lemma bounded (s : Bool) (S : Finset (Reg t)) :
    ((∏ i ∈ S, bn 1 (radix t s i) : BiPoly) : GradedSeries) * (rows t s).gen =
      (clip s S).gen := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty,Polynomial.coe_one,one_mul]
    exact (reindex (rows t s) (fun x : Clip (t:=t) s ∅ => x.val) Subtype.val_injective
      (fun x => ⟨⟨x,by simp⟩,rfl⟩)).symm
  | @insert i S hi ih =>
    rw [prod_insert hi,Polynomial.coe_mul,mul_assoc,ih,step s S i hi]

def push (t : Data) (s : Bool) (x : Strip t s) : Pair t := (x.1,fun i => (x.2 i).val)
lemma push_inj (t : Data) (s : Bool) : Function.Injective (push t s) := by
  intro x y h
  have h1 := congrArg Prod.fst h
  exact Prod.ext h1 (funext fun i => Fin.ext (congrFun (congrArg Prod.snd h) i))

def strip (t : Data) (s : Bool) : Levels (Strip t s) :=
  (rows t s).restrict (push t s) (push_inj t s)

theorem remove (t : Data) (s : Bool) :
    ((∏ i, bn 1 (radix t s i) : BiPoly) : GradedSeries) * (rows t s).gen =
      (strip t s).gen := by
  rw [bounded]
  let f (x : Strip t s) : Clip (t:=t) s univ := ⟨push t s x,fun i _ => (x.2 i).isLt⟩
  have hf : Function.Injective f := fun _ _ e => push_inj t s (congrArg Subtype.val e)
  have hs : Function.Surjective f := fun x =>
    ⟨(x.val.1,fun i => ⟨x.val.2 i,x.property i (mem_univ _)⟩),rfl⟩
  exact (reindex (clip s univ) f hf hs).symm

end Persist.Horizon.Corner
