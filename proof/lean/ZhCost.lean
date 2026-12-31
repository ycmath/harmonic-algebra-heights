import ZcChart

/-! An explicit cost-preserving bijection. Polynomial degrees on
the source and target of this bijection need not agree. -/
noncomputable section
namespace Persist.Joint.Ordinary
open GeoJoin Finset CentralJoin
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

def Equal (P Q : Body) : Prop := ∀ n,Nat.card (Scene P n)=Nat.card (Scene Q n)

def pair (k u : ℕ) : ℕ × ℕ :=
  let m := UnitGap.wob k
  (m/2-m%2,2*u+m%2)

def unpair (x y : ℕ) : ℕ × ℕ := (2*x+3*(y%2)-1,y/2)

lemma pair_price (k u : ℕ) :
    2*(pair k u).1+3*(pair k u).2 = UnitGap.wob k + 6*u := by
  simp only [pair,UnitGap.wob]
  split <;> omega

lemma unpair_pair (k u : ℕ) :
    unpair (pair k u).1 (pair k u).2=(k,u) := by
  simp only [pair,unpair,UnitGap.wob,Prod.mk.injEq]
  split <;> omega

lemma pair_unpair (x y : ℕ) :
    pair (unpair x y).1 (unpair x y).2=(x,y) := by
  simp only [pair,unpair,UnitGap.wob,Prod.mk.injEq]
  split <;> omega

end Persist.Joint.Ordinary
