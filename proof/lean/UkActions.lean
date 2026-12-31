import UkBase

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

/-- The logarithmic derivative with the height variable included. -/
def jet (f : PS) : PS := X * PowerSeries.derivative Pol f * inv f

def signal (d : ℕ) (l : Word) : PS :=
  jet (output d true l) - jet (output d false l)

abbrev Switch := Word × Word

def mix {M : Type} [AddCommGroup M] : List Switch → (Word → M) → M
 | [], f => f []
 | u::us, f => mix us (fun w => f (u.1 ++ w) - f (u.2 ++ w))

def high (d r a : ℕ) : Switch :=
  (List.replicate r (a,d) ++ [(r*a,0)], List.replicate r (a,0) ++ [(r*a,d)])

def normDiff (d r a : ℕ) : PS :=
  p a ^ r * p (r*a) * p 1 ^ (r*a) *
    (den (d+a) (d/a+1) ^ r - den (d+r*a) (d/(r*a)+1))

def deltaCore : PS := packet true - packet false

def coeffSignal (d n : ℕ) (l : Word) : Pol := cf n (signal d l)

end Persist.Horizon.Book
