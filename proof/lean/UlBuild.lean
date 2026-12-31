import UkAlphabet

/-! A word is realized by one auxiliary lane per letter. A letter with
positive second component has exactly a unit attachments. -/
noncomputable section
namespace Persist.Horizon.Book
open Finset
open scoped Classical
set_option maxHeartbeats 2000000

def copies (x : Letter) := if x.2 = 0 then 0 else x.1
def depth (x : Letter) := x.2 / x.1 + 1
def shape (x : Letter) : Shape := ⟨x.1, depth x, copies x⟩

abbrev Position (l : Word) := Fin l.length
abbrev Units (l : Word) := Σ i : Position l, Fin (copies (l.get i))
abbrev Amount (l : Word) := Fintype.card (Units l)
def owner (l : Word) (j : Fin (Amount l)) : Position l :=
  ((Fintype.equivFin (Units l)).symm j).1

lemma owner_count (l : Word) (i : Position l) :
    amount (owner l) (fun _ => 1) i = copies (l.get i) := by
  let f : Units l → ℕ := fun z => if z.1 = i then 1 else 0
  change (∑ j, f ((Fintype.equivFin (Units l)).symm j)) = _
  rw [Equiv.sum_comp, Fintype.sum_sigma]
  rw [sum_eq_single i]
  · simp [f]
  · intro j _ hji
    simp [f,hji]
  simp

lemma sum_price (l : Word) : (∑ i : Position l, (l.get i).1) = price l := by
  have h := List.map_ofFn l.get Prod.fst
  rw [List.ofFn_get] at h
  rw [price,h,List.sum_ofFn]
  rfl

lemma prod_word (l : Word) : (∏ i : Position l, sym (l.get i)) = word l := by
  have h := List.map_ofFn l.get sym
  rw [List.ofFn_get] at h
  rw [word,h,List.prod_ofFn]
  rfl

variable [cap : Scale]

lemma size_block (x : Letter) (h : permits x) :
    block (shape x) = if x.2=0 then x.1 else x.2 := by
  by_cases h0 : x.2=0
  · simp [shape,depth,copies,block,h0]
  have hd := (h.2.resolve_left h0).1
  simp [block,shape,depth,copies,h0,Nat.mul_add,Nat.mul_div_cancel' hd]

lemma long_chain (x : Letter) (h : permits x) : chain (block (shape x)) := by
  rw [size_block x h]
  split
  · exact h.1
  next h0 => exact (h.2.resolve_left h0).2

lemma shape_ok (x : Letter) (h : permits x) : OK (shape x) := by
  refine ⟨of_chain h.1,Nat.le_add_left ..,?_,of_chain (long_chain x h),?_⟩
  · change copies x ≤ x.1
    unfold copies
    split <;> omega
  rw [size_block x h]
  change depth x ≤ _
  unfold depth
  split
  next h0 => simp [h0]
  exact Nat.add_le_add_right (Nat.div_le_self ..) 1

lemma deep (l : Word) (h : legalWord l) (j : Fin (Amount l)) :
    2 ≤ depth (l.get (owner l j)) := by
  let x := l.get (owner l j)
  have hh : permits x := h.2 _ (l.get_mem _)
  have hp : 0 < copies x := Fin.pos ((Fintype.equivFin (Units l)).symm j).2
  have hn : x.2 ≠ 0 := by
    intro hx
    simp [copies,hx] at hp
  obtain ⟨hd,hb⟩ := hh.2.resolve_left hn
  have hdiv : 0 < x.2 / x.1 :=
    Nat.div_pos (Nat.le_of_dvd (of_chain hb).1 hd) (of_chain hh.1).1
  change 2 ≤ x.2 / x.1 + 1
  omega

def data (l : Word) (h : legalWord l) : Data where
  k := l.length
  l := Amount l
  a := fun i => (l.get i).1
  q := fun i => depth (l.get i)
  p := owner l
  w := fun _ => 1
  total := by
    rw [sum_price]
    have := h.1
    omega
  aux := fun _ => one_denom
  ok i := by
    rw [owner_count]
    exact shape_ok _ (h.2 _ (l.get_mem i))
  straight := fun i => (h.2 _ (l.get_mem i)).1
  long i := by
    rw [owner_count]
    exact long_chain _ (h.2 _ (l.get_mem i))
  small := fun _ => one_chain
  depth := deep l h

lemma lane_data (l : Word) (h : legalWord l) (i : Position l) :
    lane (data l h) i = shape (l.get i) := by
  change Shape.mk _ _ (amount (owner l) (fun _ => 1) i) = _
  rw [owner_count]
  rfl

end Persist.Horizon.Book
