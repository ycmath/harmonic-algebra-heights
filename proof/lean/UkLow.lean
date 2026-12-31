import UkMix
import UkOrder

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

def low (d a b : ℕ) : Switch := ([(a,b)],[(a,d)])
def penny (d : ℕ) : Switch := ([(1,d)],[(1,0)])
def fill (n : ℕ) : Word := List.replicate n (1,0)

def TailBand (d : ℕ) (P : Pol) :=
  ∀ j, j < d+d/6 ∨ 2*d-1 < j → P.coeff j=0

/-- A unit step in the graded row. -/
def move (j : ℕ) : Pol := q^(j+1)*(q-1)

end Persist.Horizon.Book
