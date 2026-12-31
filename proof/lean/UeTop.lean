import UeEnd

/-! Compare the two terms in largest possible q-degree. For the tilted
choice they have consecutive height exponents. For the regular choice
the two polynomials cancel exactly there. -/
noncomputable section
namespace Persist.Horizon.Corner
open GeoJoin Finset Reeve Polynomial Partners Growth
open CentralJoin.Seed.Periods (plain_coeff shifted_coeff)
open Growth.LayerTop (term flip_bn)
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

def high (t : Data) (s : Bool) := level (Horizon.take s (horizontal t s) + bill t s)
def low (t : Data) (s : Bool) := 1 + level (bill t s)

lemma tip_cost (t : Data) (s : Bool) : (block t s).cost (tipPoint t s) = high t s := by
  change level (Horizon.take s (horizontal t s-1+1)+bill t s) = _
  rw [Nat.sub_add_cancel (hor_pos t s)]
  rfl

lemma max_cost (t : Data) (s : Bool) : 1 + (face t s).cost (endPoint t s) = low t s := by
  change 1+level (Horizon.take s 0+bill t s) = _
  have h : Horizon.take s 0=0 := by cases s <;> rfl
  rw [h,zero_add]
  rfl

lemma regular (t : Data) : high t false = low t false := by
  have he : Horizon.take false (horizontal t false) = L := Nat.mul_div_cancel' two_dvd
  rw [high,low,he,add_comm L,level_step]

lemma tilted (t : Data) :
    high t true = Fintype.card (Reg t) + 1 ∧ low t true = Fintype.card (Reg t) := by
  have he : Horizon.take true (horizontal t true)=L+1 := by
    simp [Horizon.take,horizontal,UnitGap.wob,ne_of_gt L_pos]
  have hb := bill_tilt t
  rw [high,low,he,show L+1+bill t true=L*Fintype.card (Reg t)+1 by omega,
    level_next,←level_step,hb,level_full]
  exact ⟨rfl,rfl⟩

theorem last (t : Data) (s : Bool) (n : ℕ) (hn : horizontal t s + total t s ≤ n) :
    (Growth.flip (top t s)).coeff n =
      if n = horizontal t s + total t s then X^(high t s)-X^(low t s) else 0 := by
  have := hor_pos t s
  have hu := plain_coeff (block t s) (tipPoint t s) n (block_only t s)
    (by rw [tip_size];omega)
  have hv := plain_coeff (face t s) (endPoint t s) n (face_only t s)
    (by rw [face_q,end_grade];omega)
  have hw := shifted_coeff (face t s) (endPoint t s) (horizontal t s) 1 n
    (face_only t s) (by rw [face_q,end_grade];omega)
  rw [tip_size,tip_cost] at hu
  rw [face_q,end_grade,if_neg (by omega)] at hv
  rw [face_q,end_grade,max_cost] at hw
  rw [top,map_add,map_mul,flip_bn,sub_mul,one_mul,coeff_add,coeff_sub,hu,hv,hw]
  split <;> simp [sub_eq_add_neg]

theorem short (t : Data) : qdeg (top t false) ≤ horizontal t false + total t false - 1 := by
  have := hor_pos t false
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro n hn
  rw [last t false n (by omega),regular,sub_self,ite_self]

theorem long (t : Data) : qdeg (top t true) = horizontal t true + total t true := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · refine natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro n hn
    rw [last t true n hn.le,if_neg (by omega)]
  rw [last _ _ _ (le_refl _),if_pos rfl,sub_ne_zero]
  intro h
  have he := congrArg (@Polynomial.natDegree ℤ _) h
  rw [natDegree_X_pow,natDegree_X_pow,(tilted t).1,(tilted t).2] at he
  omega

end Persist.Horizon.Corner
