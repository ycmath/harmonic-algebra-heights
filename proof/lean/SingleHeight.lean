import CubeOrder
import CubeSequence
import NegativeRec
import WmBound
import Mathlib.Data.Nat.Log

/-! A single residue at a dimension-selected dilation. The promise of
    membership is essential. No observation of the generator counts or
    knowledge of the construction is used by the decoding congruence. -/
noncomputable section
namespace Persist.Horizon.Audit.Cycle
open Polynomial
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000
open GeoJoin Reeve Growth CentralJoin Reader
open scoped Classical
variable {P : Body} {d a : ℕ} {N D : BiPoly}

def stage (d : ℕ) := Nat.clog 3 (d+1)
def precision (d : ℕ) := Nat.clog 3 (d/12+1)
def height (d : ℕ) := period (stage d) (precision d) - 1
def alphabet (d : ℕ) : ℕ := 3^(precision d+1)

lemma stage_bound (d : ℕ) : d+1 ≤ 3^stage d := Nat.le_pow_clog (by decide) _
lemma range_eta (ha : 6*a ≤ d) : a < 2*3^precision d := by
  have h : d/12+1 ≤ 3^precision d := Nat.le_pow_clog (by decide) _
  omega

lemma stage_height_pos (s r : ℕ) : 0 < period s r := by unfold period; positivity

theorem observe (p : Family P) (h : Reader.Certified P d a) (r s : ℕ)
    (hs : d+1 ≤ 3^s) :
    (-2:ℤ)^d * sample P 2 (period s r - 1) ≡ (2:ℤ)^a [ZMOD 3^(r+1)] := by
  obtain ⟨l,hl,he⟩ := extended_recurrence p h 2
  have g := period_eq r (hl.trans_le hs) (atRow 2 (extended P d a)) he 0
  rw [zero_add,extend_zero] at g
  rw [←extend_succ,Nat.sub_add_cancel (stage_height_pos s r)]
  exact g

/-- Uses only d and a residue class of one integer. -/
def Answer (d : ℕ) (u : ℤ) (a : ℕ) : Prop :=
    6*a ≤ d ∧ (-2:ℤ)^d * u ≡ 2^a [ZMOD (alphabet d:ℤ)]

theorem unique {u : ℤ} {b : ℕ} (ha : Answer d u a) (hb : Answer d u b) : a=b := by
  have e := ha.2.symm.trans hb.2
  simp only [alphabet,Nat.cast_pow,Nat.cast_ofNat] at e
  exact injective (range_eta ha.1) (range_eta hb.1) e

theorem single_height (p : Family P) (hd : dim P=d) :
    let u := sample P 2 (height d)
    (∃! a, Answer d u a) ∧ (∀ a, Answer d u a ↔ Exhibits P a a) := by
  obtain ⟨a,h,ha⟩ := p.size
  rw [hd] at h ha
  have k : Answer d (sample P 2 (height d)) a := by
    refine ⟨ha,?_⟩
    rw [alphabet,Nat.cast_pow,Nat.cast_ofNat]
    exact observe p h _ _ (stage_bound d)
  have ex : Exhibits P a a := h.real.2.2.2.2.2.2.2
  refine ⟨⟨a,k,fun _ hk => unique hk k⟩,fun b => ?_⟩
  exact ⟨fun hb => (unique k hb) ▸ ex,fun hb => (ex.unique hb).1 ▸ k⟩

end Persist.Horizon.Audit.Cycle
