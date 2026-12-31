import Decision

/-! Both leading height coefficients for a single presentation with positive periods.
This eliminates the choice of an unrelated auxiliary numerator. -/
noncomputable section
namespace Persist.Horizon.Audit
open GeoJoin Growth CentralJoin Polynomial Reader
open scoped Classical
set_option maxHeartbeats 1500000

lemma sum_periods (l : List ℕ) (h : ∀ e ∈ l, 0 < e) :
    l.sum = (l.map (fun e => e-1)).sum + l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hz := h i (by simp)
    have he := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [List.sum_cons,List.map_cons,List.sum_cons,List.length_cons,he]
    omega

theorem period_ends {P : Body} {d a : ℕ} (g : Family P) (h : Realizes P d a) :
    ∃ (l : List ℕ) (N : Reeve.BiPoly),
      l.length = d ∧ (∀ e ∈ l, 0 < e) ∧
      Clearing (Reader.norm P) N (denomList l) ∧
      N.natDegree = d ∧ (denomList l).natDegree = d ∧
      let w := (l.map (fun e => e-1)).sum
      N.coeff d = X^(w+a) ∧ (denomList l).coeff d = (-1)^d * X^(w+d) := by
  have hd := h.2.2.1
  obtain ⟨c,hc⟩ := g.at_dim hd
  have he : c=a := (Exhibits.unique (x:=c) (y:=c) (u:=a) (v:=a)
      hc.real.2.2.2.2.2.2.2 h.2.2.2.2.2.2.2).1
  subst c
  obtain ⟨l,N,hl,ht,hn,hw⟩ := family_poles g
  rw [hd] at hl hn
  have hd' := (RefereeAudit.pole_ends l).2
  rw [sum_periods l ht,hl] at hd'
  let w := (l.map (fun e => e-1)).sum
  have hk := Cycle.end_value hc hw hn hd'.bound
  have htop : N.coeff d = X^(w+a) := by
    apply mul_right_cancel₀ (show (-1:ℤ[X])^d * X^d ≠ 0 from
      mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ X_ne_zero))
    rw [hk,hd'.coeff,pow_add,pow_add]
    dsimp [w]
    ring
  have hnz : N.coeff d ≠ 0 := htop.symm ▸ pow_ne_zero _ X_ne_zero
  have hdz : (denomList l).coeff d ≠ 0 := by
    rw [hd'.coeff]
    exact mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ X_ne_zero)
  exact ⟨l,N,hl,ht,hw,hn.antisymm (le_natDegree_of_ne_zero hnz),
    hd'.bound.antisymm (le_natDegree_of_ne_zero hdz),htop,hd'.coeff⟩

#print axioms period_ends
end Persist.Horizon.Audit
