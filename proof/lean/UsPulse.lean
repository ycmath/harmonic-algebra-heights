import UkNormals
import UnFinal
import UpDelta
import UsTrace

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

variable {r d : ℕ} {a : List ℕ} {x : List Switch}

/-- The sign sum over all switches in one intervention, with a common filler. -/
def pulse (d r : ℕ) (a : List ℕ) (x : List Switch) (w : Word) :=
  compose d (a.map (high d r) ++ x) w

theorem pulse_mass (d r : ℕ) (a : List ℕ) (x : List Switch) (w : Word) (hx : x≠[]) :
    (pulse d r a x w).1=0 := mass_zero _ _ _ (by simp [hx])

lemma pulse_tail_off (hd : 0<d) (hr : 2≤r) (ha : ∀ i∈a,0 < i) (h : a≠[])
    (x : List Switch) (w : Word) : (pulse d r a x w).2.1=0 := by
  rw [pulse,read_tail,mix_append]
  simp only [List.append_assoc,mix_high_second d r hd hr a ha h]
  exact mix_all_zero x

lemma pulse_off (hd : 0<d) (hr : 2≤r) (ha : ∀ i∈a,0 < i)
    (x : List Switch) (w : Word) : silent a.length (pulse d r a x w) := by
  intro n hn he
  rw [pulse,read_signal,mix_append]
  simp only [List.append_assoc,mix_high_off d r hd hr a ha _ n hn he]
  exact mix_all_zero x

theorem pulse_value (hd : 0<d) (hr : 2≤r) (ha : ∀ i∈a,0 < i)
    (x : List Switch) (w : Word) :
    cf (a.length+1) (pulse d r a x w).2.2 =
      ((a.length+1:ℕ):Pol)*cf (d*(a.length+1))
        (deltaCore * (a.map (normDiff d r)).prod * word w * lowProduct x) := by
  rw [pulse,read_signal,mix_append]
  have h : 1≤a.length+1 := by omega
  simp only [List.append_assoc,mix_high d r hd hr a ha _ _ h le_rfl]
  rw [←mix_measure, mix_map x _ (fun p : Pol => ((a.length+1:ℕ):Pol)*p) (mul_sub _)]
  apply congrArg (mix x)
  funext v
  rw [word_append]
  ring_nf

lemma lone_tail (d r : ℕ) (x : List Switch) (w : Word) :
    (pulse d r [] x w).2.1 = second d (word w * lowProduct x) := by
  rw [pulse,read_tail,List.map_nil,List.nil_append,←mix_second]
  apply congrArg (mix x)
  funext v
  rw [word_append,mul_comm]

theorem core_start : Starts deltaCore 3 (q*(q-1)) := ⟨delta_low,delta_three⟩

end Persist.Horizon.Book
