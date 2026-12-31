import YaBody
import ZhCost

noncomputable section
namespace Persist.Twelve.Join
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000

def inc (t : Data) (n j : ℕ) : ℤ :=
  (genCount (body t true) n j:ℤ) - genCount (body t false) n j

def balance (l : List (Data × ℤ)) (n j : ℕ) :=
  (l.map fun z => z.2 * inc z.1 n j).sum

def mass (l : List (Data × ℤ)) :=
  (l.map fun z => z.2.natAbs*(4+z.1.k+z.1.l)).sum

def plus (l : List (Data × ℤ)) := (l.map fun z => z.2.toNat).sum

def minus (l : List (Data × ℤ)) := (l.map fun z => (-z.2).toNat).sum

end Persist.Twelve.Join
