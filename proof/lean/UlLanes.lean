import UbBill
import UlCut
import UlLetters

/-! One full block of a lane shifts cost by its block price and
degree by its period length. The zero-cost exponent of the tilt
is separated before applying a geometric series. -/
noncomputable section
namespace Persist.Horizon.Book
open Finset
open scoped Classical
set_option maxHeartbeats 2400000

def bound (d : ℕ) := 2*d+3
def partialAxis (d : ℕ) (f : ℕ → ℕ) : PS :=
  ∑ i ∈ range (bound d), mono (f i) i

lemma tilt_cut (d : ℕ) (s : Bool) :
    Same d (partialAxis d (Horizon.take s)) (tilt s) := by
  cases s
  · exact linear_cut 2 (bound d) d (by decide) (by unfold bound; omega)
  have he : partialAxis d (Horizon.take true) =
      1 + mono 2 1 * ∑ i ∈ range (2*d+2), mono (1*i) i := by
    unfold partialAxis bound
    rw [sum_range_succ',show Horizon.take true 0 = 0 from rfl,mono_unit,
      add_comm,mul_sum]
    congr 1
    refine sum_congr rfl (fun i _ => ?_)
    rw [mono_mul,one_mul,show Horizon.take true (i+1) = 2+i by
      simp [Horizon.take,UnitGap.wob]; omega,add_comm 1 i]
  rw [he,tilt]
  exact (Same.refl 1).add ((Same.refl _).mul (linear_cut 1 _ _ (by decide) (by omega)))

variable [cap : Scale]

lemma bill_step (c : Shape) (h : OK c) (i : ℕ) :
    bill c (c.q+i) = bill c i + block c := by
  rw [add_comm c.q,Pack.normal c h,Pack.normal c h,Nat.add_div_right _ h.2.1,
    Nat.add_mod_right,Nat.mul_succ]
  omega

lemma axis_den (c : Shape) (h : OK c) (m : ℕ) :
    (∑ i ∈ range m, mono (bill c i) i) * den (block c) c.q =
    (∑ i ∈ range c.q, mono (bill c i) i) -
    (∑ i ∈ range c.q, mono (bill c (m+i)) (m+i)) := by
  let f (i : ℕ) := mono (bill c i) i
  have hshift : (∑ i ∈ range m, mono (bill c i) i * mono (block c) c.q) =
      ∑ i ∈ range m, f (c.q+i) := by
    refine sum_congr rfl (fun i _ => ?_)
    dsimp only [f]
    rw [mono_mul,bill_step c h,add_comm i c.q]
  rw [den,mul_sub,mul_one,sum_mul,hshift,sub_eq_sub_iff_add_eq_add]
  calc
    _ = ∑ i ∈ range (m+c.q), f i := (sum_range_add f m c.q).symm
    _ = _ := by rw [add_comm m c.q,sum_range_add]

lemma lane_cut (d : ℕ) (c : Shape) (h : OK c) :
    Same d (partialAxis d (bill c)) (laneSeries c) := by
  rw [laneSeries]
  apply Same.remove (block c) c.q h.2.2.2.1.1
  rw [partialAxis,axis_den c h]
  have hprefix : (∑ i ∈ range c.q, mono (bill c i) i) =
      den (c.a*c.q) c.q * p c.a := by
    rw [← prefix_den, mul_assoc, p, den_factor _ _ h.1.1,mul_one]
    refine sum_congr rfl (fun i hi => ?_)
    rw [bill,Nat.div_eq_of_lt (mem_range.mp hi),mul_zero,Nat.sub_zero]
  rw [hprefix]
  intro n hn
  rw [map_sub,map_sum]
  have he : (∑ i ∈ range c.q, cf n (mono (bill c (bound d+i)) (bound d+i))) = 0 := by
    refine sum_eq_zero (fun i _ => ?_)
    have hh := Pack.ge c h (bound d+i)
    rw [mono_cf,if_neg (by unfold bound at hh ⊢; omega)]
  rw [he,sub_zero]

end Persist.Horizon.Book
