import UgShrink

noncomputable section
namespace Persist.Horizon
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000
namespace Nodes
open Stack MvPolynomial Geometry UnitGap.Stairs
variable {t : Data} {s : Bool} {n m j : ℕ}

variable (s : Bool) (n : ℕ) (v : Label t) (p : Picks t v)
def lower (t : Data) (s : Bool) (l : Label t) (v : Lane t → ℤ) :=
  pack (atX s (l ix):ℤ) (off s (l ix)+l iy) (off s (l ix)+l iz)
    (l iu) v (anchors t (fun i => l (iv i)) (fun j => l (ih j)))

lemma lower_mem (l : Label t) (h : charge t s l ≤ L*n)
    (u : Lane t → ℕ) (hu : ∀ i,u i ≤ l (iv i)) :
    inside (body t s) n (lower t s l (fun i => u i) - n • centre t s) := by
  have e := (allowed t s n _).mpr h
  rw [draw,chart,geometry] at e
  rw [lower,geometry]
  exact fits_down t s n _ _ _ _ _ _ _ (fun i => ⟨by positivity,Int.ofNat_le.mpr (hu i)⟩) e

lemma combined :
    bundle (shift v) s n v univ p =
      lower t s (adjusted s v p) (fun i => ((p (iv i)).val.1:ℤ)) - n • centre t s := by
  funext a
  rw [bundle,Finset.sum_apply,Fintype.sum_option]
  rcases a with _|(_|(_|(_|i|j))) <;> cases s <;>
    simp [spot,bare,lower,pack,adjusted,off,atX,anchors,shift,ix,iy,iz,iu,iv,ih] <;> ring

theorem mono {n : ℕ} (h : charge t s v ≤ L*n) :
    base t v ∈ part (body t s) n (size v) := by
  change base t v ∈ piece (inside (body t s) n) (size v)
  have h₀ := all_power (shift v) s n v
  refine ⟨h₀.1,?_⟩
  intro H hd hz
  rw [Moments.symmetric]
  apply h₀.on_zero hd
  intro p
  dsimp only
  rw [combined]
  exact hz _ (lower_mem s n _ ((mass_adjust s v p).trans h)
    (fun i => (p (iv i)).val.1) (fun i => upper v p _))

end Nodes

end Persist.Horizon
