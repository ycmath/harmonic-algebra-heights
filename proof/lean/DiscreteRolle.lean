import WgFinal

noncomputable section
namespace Persist.Horizon.Audit
open GeoJoin Finset Reeve Polynomial Growth CentralJoin Reader
open scoped Classical
set_option maxHeartbeats 2000000

/-- Forward difference with a strictly positive characteristic value. -/
def step (r : ℤ) (f : ℕ → ℤ) (n : ℕ) : ℤ := f (n+1)-r*f n

def iter (x : ℤ) (l : List ℕ) (f : ℕ → ℤ) :=
   l.foldl (fun g e => step (x^e) g) f

/-- Weak alternating signs with either starting orientation. Zeros
    may witness both orientations at once. -/
def changes (m : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ s : ℤ, ∃ u : ℕ → ℕ,
    (∀ i, i+1 < m → u i < u (i+1)) ∧
    (∀ i, i < m → 0 ≤ (s * (-1)^i) * f (u i))

variable {f : ℕ → ℤ} {m : ℕ} {r : ℤ}

lemma between (hr : 0 < r) (s : ℤ) {a b : ℕ} (hab : a < b)
    (ha : s*f a ≤ 0) (hb : 0 ≤ s*f b) :
    ∃ n, a ≤ n ∧ n < b ∧ 0 ≤ s*step r f n := by
  by_contra! h
  have hs (j : ℕ) (l : a<j) (u : j ≤ b) : s*f j < 0 := by
    induction j with
    | zero => omega
    | succ j ih =>
      have he : s*f j ≤ 0 := by
        by_cases e : j=a
        · rwa [e]
        exact le_of_lt (ih (by omega) (by omega))
      have g := h j (by omega) (by omega)
      rw [step,mul_sub,mul_left_comm s,sub_neg] at g
      exact lt_of_lt_of_le g (mul_nonpos_of_nonneg_of_nonpos hr.le he)
  exact (hs b hab le_rfl).not_ge hb

lemma changes.next (h : changes (m+1) f) (hr : 0 < r) : changes m (step r f) := by
  intro s
  obtain ⟨u,hu,hf⟩ := h (-s)
  have hb : ∀ i : ℕ, ∃ w, i < m →
      u i ≤ w ∧ w < u (i+1) ∧ 0 ≤ (s*(-1)^i)*step r f w := by
    intro i
    by_cases e : i < m
    · have h1 := hf i (by omega)
      have h2 := hf (i+1) (by omega)
      rw [neg_mul,neg_mul,neg_nonneg] at h1
      rw [pow_succ, mul_neg_one,neg_mul_neg] at h2
      obtain ⟨w,hw⟩ := between hr _ (hu i (by omega)) h1 h2
      exact ⟨w,fun _ => hw⟩
    exact ⟨0,fun hi => False.elim (e hi)⟩
  choose w hw using hb
  refine ⟨w,fun i hi => lt_of_lt_of_le (hw i (by omega)).2.1 (hw (i+1) hi).1,
    fun i hi => (hw i hi).2.2⟩

lemma changes.zero (h : changes (m+1) f) (hr : 0 < r)
    (hz : ∀ n, step r f n = 0) : ∀ n, f n=0 := by
  have a : ∀ n, f n=r^n*f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sub_eq_zero.mp (hz n),ih,pow_succ',mul_assoc]
  have b : f 0=0 := by
    obtain ⟨u,_,hs⟩ := h (-(f 0))
    have e := hs 0 (Nat.succ_pos m)
    rw [pow_zero,mul_one,a (u 0),neg_mul,mul_left_comm,neg_nonneg] at e
    by_contra hne
    exact (mul_pos (pow_pos hr _) (mul_self_pos.mpr hne)).not_ge e
  intro n
  rw [a n,b,mul_zero]

theorem vanishes {x : ℤ} (hx : 0<x) (l : List ℕ)
    (h : changes l.length f) (he : ∀ n, iter x l f n = 0) : ∀ n, f n=0 := by
  induction l generalizing f with
  | nil => exact he
  | cons e l ih => exact h.zero (pow_pos hx e) (ih (h.next (pow_pos hx e)) he)

end Persist.Horizon.Audit
