import UjFinal
import UsFirst
import UwSpace

noncomputable section
namespace Persist.Horizon.Book
variable [zoom : Range.Stretch]
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

open Range
def stage (h k : ℕ) := Cells (cap h) (3*A h k) (B h k)
def window (h k : ℕ) := Changes (stage h k) (cap h) k

lemma expand_stage (h k : ℕ) (hp : 0<k) (hk : k≤h) : stage h (k-1) ≤ stage h k := by
  apply cells_mono
  · exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (A_pos h k) (A_prev_dvd _ _ hp))
  · exact Nat.le_of_dvd (B_pos h (k-1)) (B_dvd_prev _ _ hp hk)

omit zoom in
lemma bezout (V : Submodule ℤ Pol) (k : ℕ) (P : Pol)
    (h₂ : (-(2:Pol))^k * P ∈ V) (h₃ : (-(3:Pol))^k * P ∈ V) : P∈V := by
  have e : IsCoprime (-(2:ℤ)) (-3) := ⟨1,-1,by norm_num⟩
  obtain ⟨u,v,w⟩ := e.pow (m:=k) (n:=k)
  have a : (u:Pol)*(-(2:Pol))^k+(v:Pol)*(-(3:Pol))^k = 1 := by exact_mod_cast w
  have b := V.add_mem (V.smul_mem u h₂) (V.smul_mem v h₃)
  rwa [zsmul_eq_mul,zsmul_eq_mul,←mul_assoc,←mul_assoc (v:Pol),←add_mul,a,one_mul] at b

def target (h k j : ℕ) : Prop :=
  if k=0 then cap h/6 ≤ j ∧ j+3 ≤ cap h else band h k j

theorem target.band_in {h k j : ℕ} (g : target h k j) : band h k j := by
  by_cases e:k=0
  · simp [target,band,e] at *
    omega
  rwa [target,if_neg e] at g

theorem target.prepared {h k j n i r : ℕ} {a : List ℕ}
    (g : target h k j) (ha : a.length=k)
    (hn : n+a.sum+3=cap h) (hj : j=i+(a.map (highExp (cap h))).sum)
    (hr : 2≤r) (hpos : ∀ t∈a, 0<t) (x : List Switch) (hx : Front (lowProduct x) n i) (v : ℕ) :
    Band (cap h) k (pulse (cap h) r a x (fill v)).2.1 := by
  by_cases hp : a=[]
  · subst a
    simp only [List.length_nil] at ha
    subst k
    simp only [List.sum_nil, List.map_nil,Nat.add_zero] at hn hj
    subst j
    simp only [target,if_true] at g
    exact ⟨pulse_band _ _ hx hn g.1 (by omega) v, fun z => by omega⟩
  rw [pulse_tail_off (cap_pos h) hr hpos hp]
  exact band_zero _ _

end Persist.Horizon.Book
