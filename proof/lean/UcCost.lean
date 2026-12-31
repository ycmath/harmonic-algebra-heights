import UaBody

/-! The lane columns consume exactly the full capacity. Slots are
assigned to a single owner, without any assumption that it has a slot. -/
noncomputable section
namespace Persist.Horizon.Geometry
open GeoJoin Finset
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 230000

variable (t : Data)

abbrev ix {t : Data} : Ax t := none
abbrev iy {t : Data} : Ax t := some none
abbrev iz {t : Data} : Ax t := some (some none)
abbrev iu {t : Data} : Ax t := some (some (some none))
abbrev iv {t : Data} (i : Lane t) : Ax t := some (some (some (some (.inl i))))
abbrev ih {t : Data} (j : Slots t) : Ax t := some (some (some (some (.inr j))))

def lanes (p : Ax t → ℤ) : Lane t → ℤ := fun i => p (iv i)
def slots (p : Ax t → ℤ) : Slots t → ℤ := fun j => p (ih j)

lemma lanes_pack (x y z u : ℤ) (v : Lane t → ℤ) (h : Slots t → ℤ) :
    lanes t (pack x y z u v h)=v := rfl
lemma slots_pack (x y z u : ℤ) (v : Lane t → ℤ) (h : Slots t → ℤ) :
    slots t (pack x y z u v h)=h := rfl

lemma ok (i : Lane t) : OK (lane t i) := t.ok i
lemma q_pos (i : Lane t) : 1 ≤ t.q i := (t.ok i).2.1
lemma W_le (i : Lane t) : W t i ≤ t.a i := (t.ok i).2.2.1
lemma block_denom (i : Lane t) : denom (block (lane t i)) := (ok t i).2.2.2.1
lemma block_pos (i : Lane t) : 0 < L / block (lane t i) :=
  Nat.div_pos (Nat.le_of_dvd L_pos (block_denom t i).2.1) (block_denom t i).1
lemma period_pos (i : Lane t) : 0 < period (lane t i) :=
  Nat.mul_pos (q_pos t i) (block_pos t i)
lemma slot_pos (j : Slots t) : 0 < L / t.w j :=
  Nat.div_pos (Nat.le_of_dvd L_pos (t.aux j).2.1) (t.aux j).1

def slope (i : Lane t) : ℕ := (t.q i-1)*(L / block (lane t i))

lemma anchor (i : Lane t) :
    ((t.q i:ℤ)-1)*(period (lane t i):ℤ) = (t.q i:ℤ)*slope t i := by
  rw [slope,period,lane]
  push_cast [Nat.cast_sub (q_pos t i)]
  ring

lemma block_value (i : Lane t) :
    (block (lane t i):ℤ) = (t.a i:ℤ)*t.q i-W t i := by
  have e : W t i ≤ t.a i*t.q i :=
    (W_le t i).trans (Nat.le_mul_of_pos_right _ (q_pos t i))
  simp only [block,lane,Nat.cast_sub e,Nat.cast_mul]

lemma column_value (i : Lane t) :
    ((t.a i:ℤ)-W t i)*period (lane t i)+(W t i:ℤ)*slope t i=L := by
  have h : (block (lane t i):ℤ) * ((L / block (lane t i):ℕ):ℤ)=L := by
    exact_mod_cast Nat.mul_div_cancel' (block_denom t i).2.1
  rw [block_value] at h
  rw [slope,period]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (q_pos t i)]
  change ((t.a i:ℤ)-W t i)*(t.q i*_) + _ = _
  linear_combination h

lemma slot_value (j : Slots t) : (t.w j:ℤ)*((L / t.w j:ℕ):ℤ) = L := by
  exact_mod_cast Nat.mul_div_cancel' (t.aux j).2.1

lemma group (f : Lane t → ℤ) :
    (∑ j,(t.w j:ℤ)*f (t.p j)) = ∑ i,(W t i:ℤ)*f i := by
  simp only [W,amount,Nat.cast_sum,sum_mul,Nat.cast_ite,Nat.cast_zero,ite_mul,zero_mul]
  rw [sum_comm]
  simp

lemma total_W : (∑ j,(t.w j:ℤ)) = ∑ i,(W t i:ℤ) := by
  simpa using group t (fun _ => 1)

lemma cost_one : cost t (fun _ => 1) (fun _ => 1) = (L:ℤ)-8 := by
  have he : ∑ i,(t.a i:ℤ) = (L:ℤ)-8 := by
    rw [← Nat.cast_sum,t.total,Nat.cast_sub (le_trans (by decide : 8≤12) L_big)]
    norm_num
  simp only [cost,mul_one,sum_sub_distrib,total_W,he,sub_add_cancel]

lemma cost_column (i : Lane t) :
    cost t (fun k => if k=i then (period (lane t i):ℤ) else 0)
      (fun j => if t.p j=i then (slope t i:ℤ) else 0) = L := by
  rw [cost,group t (fun k => if k=i then (slope t i:ℤ) else 0)]
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,column_value]

lemma cost_slot (j : Slots t) :
    cost t 0 (fun k => if k=j then ((L / t.w j:ℕ):ℤ) else 0) = L := by
  simp only [cost,Pi.zero_apply,mul_zero,sum_const_zero,zero_add,mul_ite,
    sum_ite_eq',mem_univ,if_true,slot_value]

lemma cost_zero : cost t 0 0=0 := by simp [cost]

end Persist.Horizon.Geometry
