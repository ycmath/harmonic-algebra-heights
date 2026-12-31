import YlFinal
import YrFinal

noncomputable section
namespace Persist.Twelve
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000
namespace Read

def laneIx (t : Data) (i : Lane t) : Reg t := some (some (some (.inl i)))
def auxIx (t : Data) (j : Slots t) : Reg t := some (some (some (.inr j)))
def roster (t : Data) : List (Reg t) :=
  some (some none) :: ((List.ofFn (laneIx t) ++ List.ofFn (auxIx t)) ++ [none,some none])

lemma unique (t : Data) : (roster t).Nodup := by
  have hl : Function.Injective (laneIx t) := by intro x y; simp [laneIx]
  have ha : Function.Injective (auxIx t) := by intro x y;simp [auxIx]
  rw [roster,List.nodup_cons,List.nodup_append,List.nodup_append,
    List.nodup_ofFn,List.nodup_ofFn]
  simp [hl,ha,List.mem_ofFn,laneIx,auxIx]
  rintro _ (⟨_,rfl⟩|⟨_,rfl⟩) <;> simp

lemma listed (t : Data) : ∀ a,a∈roster t := by
  rintro (_|(_|(_|i|j))) <;> simp [roster,List.mem_ofFn,laneIx,auxIx]

def inputs (t : Data) := List.ofFn (lane t) ++ List.ofFn (fun j => pure (t.w j))
def seq (s : Bool) (L : List Shape) := pure (w s) :: (L ++ [pure 1,pure 1])

lemma input_eq (t : Data) (s : Bool) :
    (roster t).map (coin t s)=seq s (inputs t) := by
  simp only [roster,seq,inputs,List.map_append,List.map_ofFn,List.map_cons,List.map_nil]
  rfl

theorem read_head (t : Data) (s : Bool) :
    initial s (seq s (inputs t)) = head t s := by
  rw [←input_eq,initial_eq _ (coin_ok t s) _ _ (unique _) (listed _),head]
  simp only [counted_gen,Factors.first]

theorem read_tail (t : Data) : periodic (seq true (inputs t))=tail t := by
  rw [←input_eq,periodic_eq _ (coin_ok t true) _ (unique _) (listed _),tail]
  apply sum_congr rfl
  intro d hd
  rw [mem_range] at hd
  rw [counted_gen,Factors.T_tail _ _ _ d (by decide) (by omega)]

def moved (L : List Shape) : ℤ :=
  (initial true (seq true L):ℤ) - (initial false (seq false L):ℤ)
def more (L : List Shape) := periodic (seq true L)

end Read

end Persist.Twelve
