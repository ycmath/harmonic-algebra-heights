import UeSplit

/-! The unique last term in the regular box and its grade. The weight
of the corner is different from its polynomial degree. -/
noncomputable section
namespace Persist.Horizon.Corner
open GeoJoin Finset Reeve Polynomial Partners Growth
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 180000

def endPoint (t : Data) (s : Bool) : Edge t s :=
  fun i => ⟨radix t s i-1,by have := rad_pos t s i;omega⟩
def tipPoint (t : Data) (s : Bool) : Block t s :=
  (⟨horizontal t s-1,by have := hor_pos t s;omega⟩,endPoint t s)
def total (t : Data) (s : Bool) := ∑ i, (radix t s i-1)
def bill (t : Data) (s : Bool) := pay (coin t s) (fun i => radix t s i-1)
def wtGrade (t : Data) (s : Bool) (p : Edge t s) := ∑ i,(p i).val

lemma end_grade (t : Data) (s : Bool) : wtGrade t s (endPoint t s) = total t s := rfl
lemma end_le (t : Data) (s : Bool) (p : Edge t s) : wtGrade t s p ≤ total t s := by
  refine sum_le_sum fun i _ => ?_
  have := (p i).isLt
  omega

lemma end_eq (t : Data) (s : Bool) (p : Edge t s)
    (h : total t s ≤ wtGrade t s p) : p = endPoint t s := by
  have hle : ∀ i ∈ univ, (p i).val ≤ (endPoint t s i).val := by
    intro i _
    change (p i).val ≤ radix t s i-1
    have := (p i).isLt
    omega
  have hh := (end_le t s p).antisymm h
  exact funext fun i => Fin.ext ((sum_eq_sum_iff_of_le hle).mp hh i (mem_univ _))

lemma face_q (t : Data) (s : Bool) (p : Edge t s) :
    (face t s).ord p = wtGrade t s p := by
  change 0 + wtGrade t s p = _
  rw [zero_add]
lemma block_q (t : Data) (s : Bool) (x : Block t s) :
    (block t s).ord x = x.1.val+1+wtGrade t s x.2 := rfl
lemma tip_size (t : Data) (s : Bool) :
    (block t s).ord (tipPoint t s) = horizontal t s + total t s := by
  rw [block_q]
  change horizontal t s - 1 + 1 + wtGrade t s (endPoint t s) = _
  rw [Nat.sub_add_cancel (hor_pos t s),end_grade]

lemma block_only (t : Data) (s : Bool) (x : Block t s)
    (h : (block t s).ord (tipPoint t s) ≤ (block t s).ord x) : x=tipPoint t s := by
  rw [tip_size,block_q] at h
  have := end_le t s x.2
  have := x.1.isLt
  refine Prod.ext (Fin.ext ?_) (end_eq _ _ _ (by omega))
  change x.1.val = horizontal t s-1
  omega

lemma face_only (t : Data) (s : Bool) (x : Edge t s)
    (h : (face t s).ord (endPoint t s) ≤ (face t s).ord x) : x=endPoint t s := by
  rw [face_q,end_grade,face_q] at h
  exact end_eq t s x h

lemma reg_count (t : Data) : Fintype.card (Reg t) = 3+t.k+t.l := by
  simp [Reg,Rest,Lane,Slots]
  omega

lemma sum_radix (t : Data) (s : Bool) :
    (∑ i, radix t s i) = total t s + Fintype.card (Reg t) := by
  have h (i : Reg t) : radix t s i = radix t s i-1+1 :=
    (Nat.sub_add_cancel (rad_pos t s i)).symm
  calc
    _ = ∑ i, (radix t s i-1+1) := sum_congr rfl (fun i _ => h i)
    _ = _ := by rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,total]

/-- The last step of a complete period carries a discount W. This
also covers q=1 and W=0, the ordinary linear coordinates. -/
def deficit (c : Shape) := c.a-c.W

lemma endpoint (c : Shape) (h : OK c) :
    Horizon.bill c (period c-1)+deficit c=L := by
  let M := L / Horizon.block c
  have hd : Horizon.block c ∣ L := h.2.2.2.1.2.1
  have hl : Horizon.block c ≤ L := Nat.le_of_dvd L_pos hd
  have hM : 1 ≤ M := Nat.div_pos hl h.2.2.2.1.1
  have hq : 1 ≤ c.q := h.2.1
  have hb : c.q ≤ c.q*M := Nat.le_mul_of_pos_right _ hM
  have e : period c-1 = c.q*(M-1)+(c.q-1) := by
    change c.q*M-1=_
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  rw [e,Pack.block_split c h _ _ (by omega),Nat.mul_sub,Nat.mul_sub,
    Nat.mul_one,Nat.mul_one,deficit]
  have h₀ : Horizon.block c * M = L := Nat.mul_div_cancel' hd
  have h₁ := Pack.exact_block c h
  have h₂ := h.2.2.1
  have h₃ : c.a ≤ c.a*c.q := Nat.le_mul_of_pos_right _ hq
  rw [h₀,←h₁]
  omega

lemma aux_sum (t : Data) :
    (∑ i : Lane t,deficit (lane t i)) + (∑ j : Slots t,t.w j) = L-8 := by
  have e : (∑ j : Slots t,t.w j) = ∑ i : Lane t,W t i := by
    exact_mod_cast Geometry.total_W t
  rw [e,←sum_add_distrib]
  refine Eq.trans (sum_congr rfl ?_) t.total
  intro i _
  exact Nat.sub_add_cancel (Geometry.W_le t i)

lemma total_tilt (t : Data) : (∑ i,deficit (coin t true i))=L := by
  simp only [Reg,Rest,Fintype.sum_option,Fintype.sum_sum_type]
  change 1+(1+(6+((∑ i : Lane t,deficit (lane t i))+
      ∑ j : Slots t,deficit (Horizon.pure (t.w j)))))=L
  have h (j : Slots t) : deficit (Horizon.pure (t.w j))=t.w j := by
    simp [deficit,Horizon.pure]
  simp_rw [h]
  rw [aux_sum]
  have := L_big
  omega

theorem bill_tilt (t : Data) : bill t true + L = L * Fintype.card (Reg t) := by
  have e : bill t true + (∑ i,deficit (coin t true i)) = ∑ _ : Reg t,(L:ℕ) := by
    rw [bill,pay,←sum_add_distrib]
    exact sum_congr rfl fun i _ => endpoint _ (coin_ok t true i)
  rw [total_tilt,sum_const,card_univ,smul_eq_mul,Nat.mul_comm] at e
  exact e

end Persist.Horizon.Corner
