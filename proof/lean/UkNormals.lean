import UkActions
import UkOrder

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

lemma den_power_start (n j r : ℕ) (hn : 0<n) :
    Starts (den n j ^ r - 1) n (-(r:Pol) * q^j) := by
  rw [←geom_sum_mul]
  have h : constantCoeff (∑ i ∈ range r, den n j ^ i) = (r:Pol) := by
    simp [hn]
  have eq : den n j - 1 = -mono n j := by rw [den];abel
  rw [eq]
  have g : Starts (-mono n j) n (-(q^j)) := by
    constructor
    · intro i hi
      rw [map_neg,(Starts.single _ _).below i hi,neg_zero]
    rw [map_neg,(Starts.single _ _).at_n]
  simpa using (Starts.const h).mul g

theorem normDiff_start (d r a : ℕ) (hr : 2≤r) (ha : 0<a) :
    Starts (normDiff d r a) (d+a) (-(r:Pol)*q^(d/a+1)) := by
  have hea : d+a < d+r*a := Nat.add_lt_add_left
    (lt_of_lt_of_le (show a<2*a by omega) (Nat.mul_le_mul_right _ hr)) d
  have c := den_power_start (d+a) (d/a+1) r (by omega)
  have e := den_power_start (d+r*a) (d/(r*a)+1) 1 (by omega)
  have h := c.sub e hea
  rw [pow_one,sub_sub_sub_cancel_right] at h
  exact h.mul_left (by simp)

def highExp (d a : ℕ) := d/a+1

theorem norm_prod_start (d r : ℕ) (hr : 2≤r) (l : List ℕ) (ha : ∀ a∈l, 0<a) :
    Starts (l.map (normDiff d r)).prod (l.length*d+l.sum)
      ((-(r:Pol))^l.length*q^(l.map (highExp d)).sum) := by
  induction l with
  | nil => simpa using Starts.one
  | cons a l ih =>
    have e := (normDiff_start d r a hr (ha _ List.mem_cons_self)).mul
      (ih fun i hi => ha _ (List.mem_cons_of_mem _ hi))
    simp only [List.map_cons,List.prod_cons,List.length_cons,List.sum_cons,highExp,
      Nat.succ_mul,pow_succ,pow_add]
    convert e using 1
    · omega
    · ring

end Persist.Horizon.Book
