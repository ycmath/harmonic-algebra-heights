import YsWalls

/-! The ordinary calculation uses cardinalities of first-occurrence
    layers. These depend only on ordinary point counts, even when the
    vertices chosen for the two insertions have unrelated coordinates. -/
noncomputable section
namespace Persist.Twelve.Join
open GeoJoin Harmonic Finset Growth CentralJoin
open Joint.Ordinary (Equal)
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000

variable {P Q R T : Body}

lemma first_count (q : Quant Q) (t : Quant T) (he : Equal Q T) (n : ℕ) :
    Nat.card (Vertex.First Q n)=Nat.card (Vertex.First T n) := by
  cases n with
  | zero => rw [Vertex.first_zero,Vertex.first_zero,he 0]
  | succ n =>
    have h := Vertex.first_succ q n
    rw [he (n+1),he n,Vertex.first_succ t n] at h
    omega

theorem ordinary (v : P.V) (w : R.V) (q : Quant Q) (t : Quant T)
    (ha : Equal P R) (hb : Equal Q T) :
    Equal (Vertex.S P Q v) (Vertex.S R T w) := by
  intro n
  change Nat.card (Subtype (sites false (Vertex.S P Q v) n)) =
    Nat.card (Subtype (sites false (Vertex.S R T w) n))
  rw [Vertex.card_sum v q,Vertex.card_sum w t]
  refine sum_congr rfl fun i _ => ?_
  rw [first_count q t hb]
  exact congrArg (_ * ·) (ha (n-i.val))

theorem delta (v : P.V) (w : R.V) (q : Quant Q) (t : Quant T)
    (n j : ℕ) (hn : 0<n) :
    (genCount (Vertex.S P Q v) n j:ℤ) - genCount (Vertex.S R T w) n j =
      ((genCount P n j:ℤ)-genCount R n j)+((genCount Q n j:ℤ)-genCount T n j) := by
  rw [Vertex.generator_law v q n j hn,Vertex.generator_law w t n j hn]
  ring

end Persist.Twelve.Join
