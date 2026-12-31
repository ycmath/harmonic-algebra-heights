import UrTransfer

/-! A signed trace controls an exact first change in two adjacent
grades. The difference is measured on the actual subspaces of products. -/
noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

lemma step_coeff (j r : ℕ) :
    (move j).coeff r = (if r = j+2 then (1 : ℤ) else 0) -
      (if r = j+1 then (1 : ℤ) else 0) := by
  rw [move,mul_sub,mul_one,← pow_succ,Polynomial.coeff_sub,
    Polynomial.coeff_X_pow,Polynomial.coeff_X_pow]

def Conclusion (n j : ℕ) : Prop :=
  ∃ (P Q : Body) (d a : ℕ), Realizes P d (a+1) ∧ Realizes Q d a ∧
    Joint.Shared P Q ∧ Hidden.EqualTo P Q n ∧
    (∀ i r, 0 < i → i ≤ n → Module.finrank ℝ (old P i r)=Module.finrank ℝ (old Q i r)) ∧
    row P (n+1)-row Q (n+1) = move j ∧
    (∀ r, (Module.finrank ℝ (old P (n+1) r):ℤ) - Module.finrank ℝ (old Q (n+1) r) =
      (if r=j+2 then (1:ℤ) else 0) - (if r=j+1 then (1:ℤ) else 0)) ∧ 0 < a

theorem conclude {d M B n j : ℕ} {t : Trace}
    (hn : 1 ≤ n) (ht : t ∈ Cells d M B) (hw : t.1=1) (hg : t.2.1=0)
    (hs : silent n t) (he : cf (n+1) t.2.2 = ((n+1:ℕ):Pol) * move j) :
    Conclusion n j := by
  obtain ⟨P,Q,r,a,hp,hq,ho,hh,hr,hm,hc,ha⟩ := conclude_poly hn ht hw hg hs he
  exact ⟨P,Q,r,a,hp,hq,ho,hh,hr,hm,fun k => (hc k).trans (step_coeff j k),ha⟩

end Persist.Horizon.Book
