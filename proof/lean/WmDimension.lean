import WmBound

noncomputable section
namespace Persist.Horizon.Reader
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

lemma place_sixes (a : ℕ) : ∃ P, Family P ∧ Realizes P (6*a) a := by
  induction a with
  | zero => exact ⟨GeoJoin.pure,Family.point,Certified.point.real⟩
  | succ a ih =>
    obtain ⟨P,p,hp⟩ := ih
    have h := Book.Amplify.six_ok membership
    let v : P.V := hp.1.ne.some
    rw [Nat.mul_succ]
    exact ⟨_,Family.insert v p h.prop,Twelve.Join.joined v hp h.real⟩

theorem dimension (a d : ℕ) :
    (∃ P, Family P ∧ Realizes P d a) ↔ 6*a≤d := by
  constructor
  · rintro ⟨_,p,q⟩
    exact bound p q
  intro h
  obtain ⟨P,hp,p⟩ := place_sixes a
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction i with
  | zero => exact ⟨P,hp,p⟩
  | succ i ih =>
    obtain ⟨Q,hq,g⟩ := ih
    exact ⟨_,Family.double hq Family.point,Twelve.Join.padded g⟩

end Persist.Horizon.Reader
