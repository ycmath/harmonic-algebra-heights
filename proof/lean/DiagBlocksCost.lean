import LowDiagonal

/-! On a single seed all monomial labels through degree twice the
height are present. This assertion is not made on an assembly. -/
noncomputable section
namespace Persist.Horizon.Audit.Diagonal.Blocks
open GeoJoin Harmonic Growth CentralJoin Finset
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 230000
variable [sc : Scale]

lemma lane_half (t : Data) (i : Lane t) : 2*t.a i ≤ L := by
  have h : t.a i ≤ ∑ j, t.a j :=
    Finset.single_le_sum (f:=t.a) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [t.total] at h
  have hl := L_big
  obtain ⟨u,hu⟩ := (t.ok i).1.2.1
  change L = t.a i * u at hu
  have h2 : 2 ≤ u := by
    by_contra! he
    interval_cases u <;> simp at hu <;> omega
  have e := Nat.mul_le_mul_left (t.a i) h2
  rwa [←hu,mul_comm] at e

lemma slot_half (t : Data) (j : Slots t) : 2*t.w j ≤ L := by
  have h : t.w j ≤ W t (t.p j) := by
    have h₀ := Finset.single_le_sum
      (f:=fun k => if t.p k=t.p j then t.w k else 0) (fun _ _ => Nat.zero_le _) (mem_univ j)
    simp only [if_true] at h₀
    exact h₀
  exact (Nat.mul_le_mul_left _ (h.trans (Geometry.W_le t (t.p j)))).trans (lane_half t _)

lemma coin_half (t : Data) (s : Bool) (i : Reg t) : 2*(coin t s i).a ≤ L := by
  have hl := L_big
  rcases i with _|(_|(_|i|j))
  · exact show 2*1 ≤ L by omega
  · exact show 2*1 ≤ L by omega
  · cases s
    · exact show 2*3 ≤ L by omega
    exact show 2*6 ≤ L by omega
  · exact lane_half t i
  exact slot_half t j

lemma take_half (s : Bool) (x : ℕ) : 2*Horizon.take s x ≤ L*x := by
  have h : Horizon.take s x ≤ 2*x := by
    unfold Horizon.take UnitGap.wob
    split_ifs <;> omega
  calc
    2*Horizon.take s x ≤ 2*(2*x) := Nat.mul_le_mul_left _ h
    _ = 4*x := by ring
    _ ≤ L*x := Nat.mul_le_mul_right _ (by have := L_big; omega)

lemma seed_half (t : Data) (s : Bool) (v : Label t) :
    2 * charge t s v ≤ L * size v := by
  rw [charge,size,Fintype.sum_option,mul_add,mul_add,pay,Finset.mul_sum,Finset.mul_sum]
  apply Nat.add_le_add (take_half _ _)
  apply Finset.sum_le_sum
  intro i _
  calc
    2 * bill (coin t s i) (v (some i)) ≤
        2 * ((coin t s i).a * v (some i)) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    _ = 2*(coin t s i).a * v (some i) := (mul_assoc ..).symm
    _ ≤ L * v (some i) := Nat.mul_le_mul_right _ (coin_half ..)

theorem seed_full (t : Data) (s : Bool) (v : Label t) (n : ℕ)
    (h : size v ≤ 2*n) : charge t s v ≤ L*n := by
  have he := (seed_half t s v).trans (Nat.mul_le_mul_left L h)
  rw [mul_left_comm L 2] at he
  omega

theorem seed_count (t : Data) (s : Bool) (n j : ℕ) (h : j ≤ 2*n) :
    (PowerSeries.coeff n (grades (body t s))).coeff j =
      (Nat.card {v : Label t // size v=j} : ℤ) := by
  rw [counted t s n j]
  congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.refl (Label t))
  intro v
  exact ⟨fun hv => hv.2,fun hv => ⟨seed_full t s v n (hv.le.trans h),hv⟩⟩

/-- The linear piece is counted by the actual choices of axis. -/
lemma one_axis_card (t : Data) :
    Nat.card {v : Label t // size v=1} = 4+t.k+t.l := by
  let f : Ax t → {v : Label t // size v=1} :=
    fun i => ⟨Pi.single i 1,by simp [size,Pi.single_apply]⟩
  have hi : Function.Injective f := by
    intro i j he
    by_contra h
    have w := congrFun (congrArg Subtype.val he) i
    simp [f,Pi.single_eq_of_ne h] at w
  have hs : Function.Surjective f := by
    rintro ⟨v,hv⟩
    have h : (tag t v).sum (fun _ n => n) = 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact hv
    obtain ⟨i,he⟩ := (Finsupp.sum_eq_one_iff _).mp h
    refine ⟨i,Subtype.ext ?_⟩
    funext j
    change (Pi.single i 1 : Label t) j = tag t v j
    rw [he]
    simp only [Pi.single_apply,Finsupp.single_apply,eq_comm]
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩).symm,Nat.card_eq_fintype_card]
  change Fintype.card (Option (Reg t)) = _
  rw [Fintype.card_option,Corner.reg_count]
  omega

end Persist.Horizon.Audit.Diagonal.Blocks
