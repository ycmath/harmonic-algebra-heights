import Literal

noncomputable section
open GeoJoin Persist Persist.Horizon Persist.Horizon.Reader Persist.Horizon.Factors
open Persist.CentralJoin Persist.Harmonic
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000

namespace RefereeAudit

/-- The T-label with all auxiliary exponents zero is present at every
    later height. The proof uses an actual nonempty finite survivor
    subtype, excluding the Nat.card convention on infinite types. -/
theorem tilt_survives [c : Scale] (t : Data) (n : ℕ) (hn : 2 ≤ n) :
    0 < genCount (body t true) n (L*n-1) := by
  let v := combine t (L*n-1) 0
  have he : pay (coin t true) (rest t v) = 0 := by
    simp [v,pay,bill]
  have hl : size v = L*n-1 := by
    rw [Factors.length t v]
    simp [v,size]
  have hx := Nat.mul_pos L_pos (by omega : 0<n)
  have ha : charge t true v ≤ L*n ∧ ¬broken t true n v := by
    rw [exact_T t hn v,he]
    exact ⟨L_pos,by rw [show v none = L*n-1 from rfl];omega⟩
  haveI : Nonempty (Fresh t true n (L*n-1)) := ⟨⟨v,ha.1,hl,ha.2⟩⟩
  rw [counted_gen]
  exact Nat.card_pos

def active_row (P : Body) (n : ℕ) : Prop := ∃ j, 0 < genCount P n j

lemma active_add {P Q S : Body} {n : ℕ}
    (h : ∀ j, (genCount S n j:ℤ) = genCount P n j + (genCount Q n j : ℤ)) :
    active_row S n ↔ active_row P n ∨ active_row Q n := by
  constructor
  · rintro ⟨j,hj⟩
    by_cases he : 0 < genCount P n j
    · exact Or.inl ⟨j,he⟩
    exact Or.inr ⟨j,by have := h j;omega⟩
  rintro (⟨j,hj⟩|⟨j,hj⟩) <;> exact ⟨j,by have := h j;omega⟩

theorem sign_by_constructors {P : Body} (p : Family P) (n : ℕ) (hn : 2≤n) :
    ∃ a, Certified P (dim P) a ∧ (0<a ↔ active_row P n) := by
  induction p with
  | point =>
    refine ⟨0,Certified.point.actual_dimension,?_⟩
    constructor
    · omega
    rintro ⟨j,hj⟩
    rw [point_gen n j (by omega),if_neg (by omega)] at hj
    exact hj
  | seed t s =>
    refine ⟨_,(Certified.seed t s).actual_dimension,?_⟩
    cases s
    · constructor
      · simp
      rintro ⟨j,hj⟩
      rw [actual_R t n j hn] at hj
      exact False.elim ((lt_irrefl 0) hj)
    exact ⟨fun _ => ⟨_,tilt_survives t n hn⟩,fun _ => by decide⟩
  | @insert P Q v _ _ p q =>
    obtain ⟨a,ha,ea⟩ := p
    obtain ⟨b,hb,eb⟩ := q
    refine ⟨_,(ha.insert hb v).actual_dimension,?_⟩
    have he : active_row (Vertex.S P Q v) n ↔ active_row P n ∨ active_row Q n := by
      apply active_add
      intro j
      rw [Vertex.generator_law v (Joint.Trade.Threshold.from_realizes hb.real) n j
        (by omega),if_neg (by omega),sub_zero]
    rw [he,←ea,←eb]
    omega
  | @double P Q _ _ p q =>
    obtain ⟨a,ha,ea⟩ := p
    obtain ⟨b,hb,eb⟩ := q
    refine ⟨_,(ha.double hb).actual_dimension,?_⟩
    have he : active_row (D P Q) n ↔ active_row P n ∨ active_row Q n := by
      apply active_add
      intro j
      rw [CentralJoin.generator_law (Joint.Trade.Threshold.from_realizes ha.real)
        (Joint.Trade.Threshold.from_realizes hb.real) n j (by omega),if_neg (by omega),add_zero]
    rw [he,←ea,←eb]
    omega

/-- An exact limit of the ambiguity. Each single row at height n≥2
    determines positivity, even though the entire generator array cannot
    determine the positive magnitude. -/
theorem row_detects_positive {P : Body} (p : PrintedFamily P) {a : ℕ}
    (e : Growth.Exhibits P a a) (n : ℕ) (hn : 2≤n) :
    0<a ↔ ∃ j, 0 < genCount P n j := by
  obtain ⟨b,hb,h⟩ := sign_by_constructors ((same_family P).mp p) n hn
  have eq : a=b := (e.unique hb.real.2.2.2.2.2.2.2).1
  rw [eq]
  exact h

end RefereeAudit
