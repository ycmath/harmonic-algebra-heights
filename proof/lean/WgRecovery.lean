import WgProof

/-! Equal readings at one integer x>1 on the stated finite range
determine the actual closed and interior obstructions. -/
noncomputable section
namespace Persist.Horizon.Reader
open GeoJoin Harmonic Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000

variable {P Q : Body} {d a b c e : ℕ}

theorem Family.equal_amounts (p : Family P) (q : Family Q)
    (hp : dim P=d) (hq : dim Q=d) {x : ℤ} (hx : 1<x)
    (h : ∀ i, i ≤ 2*d → sample P x i = sample Q x i)
    (pa : Exhibits P a b) (qa : Exhibits Q c e) : a=c ∧ b=e := by
  obtain ⟨t,hp',hq'⟩ := p.recover q hp hq hx h
  obtain ⟨h₁,h₂⟩ := pa.unique hp'.2.2.2.2.2.2.2
  obtain ⟨h₃,h₄⟩ := qa.unique hq'.2.2.2.2.2.2.2
  exact ⟨h₁.trans h₃.symm,h₂.trans h₄.symm⟩

theorem recover_two (p : Family P) (q : Family Q) (hd : dim P=dim Q)
    (h : ∀ n, n ≤ 2*dim P →
      (PowerSeries.coeff n (grades P)).eval (2:ℤ) =
      (PowerSeries.coeff n (grades Q)).eval (2:ℤ)) :
    ∃ a : ℕ, Exhibits P a a ∧ Exhibits Q a a := by
  obtain ⟨t,hp,hq⟩ := p.recover q rfl hd.symm (by decide : (1:ℤ)<2) h
  exact ⟨t,hp.2.2.2.2.2.2.2,hq.2.2.2.2.2.2.2⟩

theorem distinguish (p : Family P) (q : Family Q)
    (hp : dim P=d) (hq : dim Q=d) (pa : Exhibits P a b) (qa : Exhibits Q c e)
    (hne : a≠c ∨ b≠e) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 2*d ∧
      (PowerSeries.coeff n (grades P)).eval (2:ℤ) ≠
      (PowerSeries.coeff n (grades Q)).eval (2:ℤ) := by
  by_contra! hr
  have hh : ∀ i, i ≤ 2*d → sample P 2 i = sample Q 2 i := by
    intro i hi
    cases i with
    | zero => rw [sample,sample,(actual_grades P).at_zero,(actual_grades Q).at_zero]
    | succ i => exact hr _ (by omega) hi
  obtain ⟨ha,hb⟩ := p.equal_amounts q hp hq (by decide) hh pa qa
  exact hne.elim (fun h => h ha) (fun h => h hb)

end Persist.Horizon.Reader
