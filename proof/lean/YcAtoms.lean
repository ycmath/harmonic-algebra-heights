import YbPass
import YcGeometry

/-! A lane is represented by blocks at price a*q-W and single
increments at price a. Each slot also has an independent excess. -/
noncomputable section
namespace Persist.Twelve.Geometry.Atoms
open GeoJoin Finset
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000

abbrev Kind (t : Data) := Vert t ⊕ Lane t
abbrev Count (t : Data) := Kind t → ℕ
abbrev top {t : Data} : Kind t := .inl none
abbrev link {t : Data} (i : Ax t) : Kind t := .inl (some i)
abbrev extra {t : Data} (i : Lane t) : Kind t := .inr i
variable (t : Data) (s : Bool)

def price : Kind t → ℕ
  | .inl none => 3
  | .inl (some none) => 2
  | .inl (some (some none)) => 1
  | .inl (some (some (some none))) => 1
  | .inl (some (some (some (some none)))) => w s
  | .inl (some (some (some (some (some (.inl i)))))) => t.a i
  | .inl (some (some (some (some (some (.inr j)))))) => t.w j
  | .inr i => block (lane t i)

lemma price_good (i : Kind t) : denom (price t s i) := by
  rcases i with (_|(_|(_|(_|(_|i|j)))))|k
  · exact (show denom 3 by unfold denom;decide)
  · exact (show denom 2 by unfold denom;decide)
  · exact (show denom 1 by unfold denom;decide)
  · exact (show denom 1 by unfold denom;decide)
  · change denom (w s)
    cases s <;> simp [w,denom]
  · exact (ok t i).1
  · exact t.aux j
  exact block_denom t k

def main (f : Count t) (i : Lane t) : ℤ :=
  (t.q i:ℤ)*f (extra i)+f (link (iv i))
def side (f : Count t) (j : Slots t) : ℤ :=
  main t f (t.p j)-f (extra (t.p j))+f (link (ih j))

lemma main_ge (f : Count t) (i : Lane t) : 0 ≤ main t f i := by
  unfold main;positivity

lemma slope_le (f : Count t) (j : Slots t) :
    ((t.q (t.p j):ℤ)-1)*main t f (t.p j) ≤ (t.q (t.p j):ℤ)*side t f j := by
  have h : (0:ℤ) ≤ f (link (iv (t.p j))) + (t.q (t.p j):ℤ)*f (link (ih j)) := by
    positivity
  unfold side main
  linear_combination h

lemma price_sum (f : Count t) :
    cost t (main t f) (side t f) =
      (∑ i : Lane t,(t.a i:ℤ)*f (link (iv i))) +
      (∑ j : Slots t,(t.w j:ℤ)*f (link (ih j))) +
      (∑ i : Lane t,(block (lane t i):ℤ)*f (extra i)) := by
  rw [cost]
  have h :
      (∑ j : Slots t,(t.w j:ℤ)*side t f j) =
      (∑ i : Lane t,(W t i:ℤ)*(main t f i-f (extra i))) +
        ∑ j : Slots t,(t.w j:ℤ)*f (link (ih j)) := by
    simp only [side,mul_add,sum_add_distrib]
    rw [group t (fun i => main t f i - (f (extra i):ℤ))]
  rw [h,←add_assoc,add_right_comm _ (∑ j : Slots t,(t.w j:ℤ)*f (link (ih j)))]
  apply congrArg (fun z : ℤ => z + ∑ j : Slots t,(t.w j:ℤ)*f (link (ih j)))
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [block_value,main]
  ring

def item (f : Count t) : Ax t → ℤ :=
  let a := if s then (f top:ℤ) else 0
  pack (3*a+f (link ix)) ((f (link iy):ℤ)-a) ((f (link iz):ℤ)-a)
    (f (link iu)) (main t f) (side t f)

lemma charge (f : Count t) :
    (Joint.pay (price t s) f:ℤ) =
      3*(f top:ℤ)+2*(f (link ix):ℤ)+f (link iy)+f (link iz)+
      (w s:ℤ)*f (link iu)+cost t (main t f) (side t f) := by
  rw [price_sum]
  simp only [Joint.pay,Kind,Vert,Ax,Reg,Rest,Fintype.sum_sum_type,Fintype.sum_option,
    price,top,link,extra,ix,iy,iz,iu,iv,ih]
  push_cast
  ring

lemma item_mem (f : Count t) (hc : Joint.pay (price t s) f ≤ 12) :
    inside (body t s) 1 (item t s f-centre t s) := by
  have hp : (Joint.pay (price t s) f:ℤ) ≤ 12 := by exact_mod_cast hc
  rw [charge] at hp
  rw [←one_smul ℕ (centre t s),item,geometry]
  refine ⟨?_,by positivity,main_ge t f,slope_le t f,?_⟩ <;>
    cases s <;> norm_num [w] at hp ⊢ <;> omega

lemma item_sum (n : ℕ) (f : Fin n → Count t) :
    ∑ i,item t s (f i) = item t s (∑ i,f i) := by
  funext a
  rcases a with _|(_|(_|(_|i|j)))
  all_goals cases s <;> simp [item,pack,main,side,sum_apply,
    sum_add_distrib,sum_sub_distrib,←mul_sum]

end Persist.Twelve.Geometry.Atoms
