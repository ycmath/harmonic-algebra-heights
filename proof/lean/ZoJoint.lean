import ZhHStar
import ZjWalls
import ZmCost

noncomputable section
namespace Persist.Joint
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

/-- With the same numerator of the ordinary Ehrhart series and the same
rational polynomial evaluated on the actual lattice sites. -/
def Shared (P Q : Body) := Ordinary.Equal P Q ∧
    Ordinary.polynomial P = Ordinary.polynomial Q ∧
    Ordinary.hstar P=Ordinary.hstar Q ∧
    (∃ f : Polynomial ℚ, ∀ n : ℕ,
       f.eval (n:ℚ)=(Nat.card (Scene P n):ℚ) ∧ f.eval (n:ℚ)=(Nat.card (Scene Q n):ℚ)) ∧
    Sheets.same P Q

theorem shared {P Q : Body} {d a b : ℕ} (p : Realizes P d a) (q : Realizes Q d b)
    (e : Ordinary.Equal P Q) (h : Sheets.same P Q) :
    Shared P Q := by
  exact ⟨e,Ordinary.same_polynomial p.1 q.1 e,
    Ordinary.same_hstar p.1 q.1 (p.2.2.1.trans q.2.2.1.symm) e,
    Ordinary.common_polynomial p.1 e,h⟩

end Persist.Joint
