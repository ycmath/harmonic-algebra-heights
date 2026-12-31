import UaData

noncomputable section
namespace Persist.Horizon
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

/-- The second component vanishes for a pure axis. A positive value
is the cost of an activated block, with all attachments of weight one. -/
abbrev Letter := ℕ × ℕ
abbrev Word := List Letter
def price (l : Word) := (l.map Prod.fst).sum
def permits [cap : Scale] (x : Letter) :=
  chain x.1 ∧ (x.2 = 0 ∨ (x.1 ∣ x.2 ∧ chain x.2))
def legalWord [cap : Scale] (l : Word) : Prop :=
  price l + 8 = L ∧ ∀ x ∈ l, permits x

namespace Book
abbrev Pol := Polynomial ℤ
abbrev PS := PowerSeries Pol
abbrev q : Pol := Polynomial.X
abbrev cf := PowerSeries.coeff (R := Pol)
def mono (n j : ℕ) : PS := PowerSeries.monomial n (q ^ j)
def den (n j : ℕ) : PS := 1 - mono n j
def inv (F : PS) : PS := PowerSeries.invOfUnit F 1
def factor (n j : ℕ) : PS := inv (den n j)
def p (a : ℕ) := factor a 1
def step (a b : ℕ) : PS := den (b+a) (b/a+1) * factor b (b/a+1)
def attach (a b : ℕ) : PS := p a * p 1 ^ a * step a b
def sym (x : Letter) : PS := if x.2=0 then p x.1 else attach x.1 x.2
def word (l : Word) : PS := (l.map sym).prod
def straight : PS := p 1 ^ 2 * p 6
def packet : Bool → PS
  | true => factor 1 0 * straight * (1 + mono 2 1 * p 1)
  | false => factor 1 0 * p 1 ^ 2 * p 2 * p 3
def extractRows (d : ℕ) (F : PS) : PS := PowerSeries.mk fun n => cf (d*n) F
def output (d : ℕ) (s : Bool) (l : Word) := extractRows d (packet s * word l)
def second (d : ℕ) (F : PS) : Pol :=
  ∑ i ∈ range d, q ^ (2*d-1-i) * cf i (straight * F)
end Book

end Persist.Horizon
