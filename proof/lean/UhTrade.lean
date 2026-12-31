import UeFinal
import UgRank

noncomputable section
namespace Persist.Horizon
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000
namespace Match
open Joint.Ordinary Geometry
def changePair (t : Data) (p : ℕ → ℕ → ℕ × ℕ) (v : Label t) : Label t :=
  let a := p (v ix) (v iu)
  pack a.1 (v (some none)) (v (some (some none)))
    a.2 (fun i => v (iv i)) (fun j => v (ih j))

lemma undo_change (t : Data) (p q : ℕ → ℕ → ℕ × ℕ)
    (eq : ∀ k u, q (p k u).1 (p k u).2 = (k,u)) :
    Function.LeftInverse (changePair t q) (changePair t p) := by
  intro v
  funext i
  rcases i with _|(_|(_|(_|k|j)))
  · exact congrArg Prod.fst (eq (v ix) (v iu))
  · rfl
  · rfl
  · exact congrArg Prod.snd (eq (v ix) (v iu))
  · rfl
  rfl

lemma charge_change (t : Data) (v : Label t) :
    charge t false (changePair t pair v)=charge t true v := by
  have h := pair_price (v ix) (v iu)
  rw [Nodes.rawcost,Nodes.rawcost]
  simp only [changePair,pack,ix,iy,iz,iu,iv,ih,take,w,Bool.false_eq_true,if_true,if_false] at *
  omega

def key (t : Data) : Label t ≃ Label t where
  toFun := changePair t pair
  invFun := changePair t unpair
  left_inv := undo_change t _ _ unpair_pair
  right_inv := undo_change t _ _ pair_unpair

def rowEquiv (t : Data) (n : ℕ) :
    {v : Label t // charge t true v ≤ L*n} ≃
    {v : Label t // charge t false v ≤ L*n} :=
  Equiv.subtypeEquiv (key t) fun v => by
    change _ ↔ charge t false (changePair t pair v) ≤ _
    rw [charge_change]

theorem trade (t : Data) : Equal (body t true) (body t false) := by
  intro n
  exact Nat.card_congr ((Nodes.equivSites t true n).symm.trans
    ((rowEquiv t n).trans (Nodes.equivSites t false n)))

theorem legal (t : Data) (s : Bool) :
    Realizes (body t s) (4+t.k+t.l) (if s then 1 else 0) := by
  obtain ⟨p,i,d,walls,hi,hn⟩ := Geometry.realization t s
  exact ⟨p,i,d,walls,hi,UnitGap.Geometry.interior_nocut ((hi 0).mpr rfl),hn,
    (Corner.price t s (counted t s)).both (Geometry.quant t s)⟩

theorem realize (t : Data) :
    Realizes (body t true) (4+t.k+t.l) 1 ∧ Realizes (body t false) (4+t.k+t.l) 0 ∧
    Joint.Ordinary.Equal (body t true) (body t false) :=
  ⟨legal t true,legal t false,trade t⟩

end Match

end Persist.Horizon
