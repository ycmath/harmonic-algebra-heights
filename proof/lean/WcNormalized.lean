import WaRelative

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

theorem jet_cancel_top {F G : PS} (hf : constantCoeff F=1) (hg : constantCoeff G=1)
    (n : ℕ) (hr : ∀ i, i<n → cf i F=cf i G)
    (hs : ∀ i, 1 ≤ i → i<n → cf i (jet F)=cf i (jet G)) :
    cf n (jet F)-cf n (jet G)=(n:Pol)*(cf n F-cf n G) := by
  have hsum :
      (∑ i ∈ range n, cf i (jet F)*cf (n-i) F) =
      (∑ i ∈ range n, cf i (jet G)*cf (n-i) G) := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    by_cases e : i=0
    · subst i
      simp [cf,coeff_zero_eq_constantCoeff]
    rw [hs i (by omega) hi',hr _ (by omega)]
  rw [jet_rec _ hf,jet_rec _ hg,hsum,sub_sub_sub_cancel_right,mul_sub]

theorem jet_agree_rows {F G : PS} (hf : constantCoeff F=1) (hg : constantCoeff G=1)
    (n : ℕ) (hs : ∀ i, 1 ≤ i → i<n → cf i (jet F)=cf i (jet G)) :
    ∀ i, i<n → cf i F=cf i G := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hj
    by_cases e : i=0
    · subst i; rw [cf,coeff_zero_eq_constantCoeff,hf,hg]
    have he := jet_cancel_top hf hg i (fun k l => ih _ l (l.trans hj))
      (fun k hk l => hs _ hk (l.trans hj))
    rw [hs i (by omega) hj,sub_self] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr e))

variable {d M B n : ℕ} {t : Trace} {F : PS} {P Q : Body}

theorem agrees.cancel (a : agrees n t F) (hf : constantCoeff F=1)
    (hj : jet (grades P)-jet (grades Q)=t.2.2) :
    ∀ i, 1 ≤ i → i<n+1 → cf i (jet (grades P)) = cf i (jet (grades Q*F)) := by
  intro i hl hu
  have e := a i hl (by omega)
  rw [←hj,map_sub,sub_eq_iff_eq_add] at e
  rw [jet_mul _ _ (grades_unit Q) hf,map_add,e,add_comm]

end Persist.Horizon.Book
