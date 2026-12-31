import UoFinal
import UsPulse

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

variable {d r n i j : ℕ} {a : List ℕ} {x : List Switch}
theorem pulse_move (hd : 0<d) (hr : 2≤r) (ha : ∀ u∈a,0<u)
    (hx : Front (lowProduct x) n i)
    (hn : n+a.sum+3=d) (hj : j=i+(a.map (highExp d)).sum) (w : Word) :
    cf (a.length+1) (pulse d r a x w).2.2 =
       ((a.length+1:ℕ):Pol)*((-(r:Pol))^a.length*move j) := by
  rw [pulse_value hd hr ha]
  have e := (((core_start.mul (norm_prod_start d r hr a ha)).mul_right
    (word_zero w)).mul hx.1).at_n
  rw [show 3+(a.length*d+a.sum)+n=d*(a.length+1) by
    rw [mul_add,mul_one,mul_comm d];omega] at e
  rw [e,move,hj,pow_succ,pow_add]
  ring

theorem pulse_early (hd : 0<d) (hr : 2≤r)
    (hx : Front (lowProduct x) n i) (hn:n+1=d) (w : Word) :
    cf 1 (pulse d r [] x w).2.2 = 0 := by
  have e := pulse_value (a:=[]) hd hr (by simp) x w
  simp only [List.length_nil,zero_add,mul_one,List.map_nil,List.prod_nil,
    Nat.cast_one,one_mul] at e
  rw [e]
  exact ((core_start.mul_right (word_zero w)).mul hx.1).below d (by omega)

theorem pulse_tail (d r : ℕ) (hx : Front (lowProduct x) n i)
    (hn:n+1=d) (u : ℕ) : (pulse d r [] x (fill u)).2.1 = q^(d+i) := by
  rw [lone_tail]
  apply exact_of_front hn
  simpa using (front_fill u).mul hx

theorem pulse_band (d r : ℕ) (hx : Front (lowProduct x) n i)
    (hn:n+3=d) (lo:d/6 ≤ i) (hi:i≤n) (u : ℕ) :
    TailBand d (pulse d r [] x (fill u)).2.1 := by
  rw [lone_tail]
  apply band_of_front hn lo hi
  simpa using (front_fill u).mul hx

end Persist.Horizon.Book
