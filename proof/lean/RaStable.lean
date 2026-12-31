import RaDirections

/- Ultimate Hilbert function of the filtration at fixed harmonic degree. -/
noncomputable section
namespace Persist.Growth.Grid
open GeoJoin MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 1600000
variable {P : Body} {s : Bool} {n j : ℕ}

def chartPts (χ : Chart P) (v : P.V) (x : Subtype (sites s P n)) : space P :=
  χ.take (realPt (P:=P) x.val - origin (P:=P) v n)

def toFlag (χ : Chart P) (v : P.V) (s : Bool) (n j : ℕ) :
    restrictTotalDegree (Fin (dim P)) ℝ j →ₗ[ℝ] evalOn P (sites s P n) j where
  toFun f := ⟨fun x => eval (chartPts (P:=P) χ v (s:=s) (n:=n) x) f.val,by
    obtain ⟨g,hg,he⟩ := pull χ.take (-χ.take (origin (P:=P) v n)) f.val
    refine ⟨g,hg.trans ((mem_restrictTotalDegree _ _ _).mp f.property),?_⟩
    intro x
    change eval (realPt (P:=P) x.val) g = eval (chartPts (s:=s) (n:=n) χ v x) f.val
    rw [he,chartPts,map_sub,sub_eq_add_neg]⟩
  map_add' _ _ := by ext; exact map_add _ _ _
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change eval _ (c • f.val) = c * eval _ f.val
    rw [smul_eq_C_mul,map_mul,eval_C]

theorem toFlag_surj (χ : Chart P) (v : P.V) (s : Bool) (n j : ℕ) :
    Function.Surjective (toFlag χ v s n j) := by
  rintro ⟨f,F,hF,hf⟩
  obtain ⟨g,hg,he⟩ := pull χ.put (origin (P:=P) v n) F
  refine ⟨⟨g,(mem_restrictTotalDegree _ _ _).mpr (hg.trans hF)⟩,?_⟩
  apply Subtype.ext
  funext x
  change eval (chartPts (s:=s) (n:=n) χ v x) g = f x
  rw [he,chartPts,χ.left _ (within _ _ _ x.property),sub_add_cancel]
  exact hf x

theorem toFlag_inj (χ : Chart P) (v : P.V) (s : Bool) (h : j + Fintype.card P.V ≤ n) :
    Function.Injective (toFlag χ v s n j) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  have hdeg := (mem_restrictTotalDegree _ _ _).mp f.property
  obtain ⟨g,hg,he⟩ := pull (χ.take.comp (delta (P:=P) v)) 0 f.val
  have hz : g=0 := by
    by_contra hne
    obtain ⟨k,hk,hn⟩ := witness hne
    obtain ⟨x,hx⟩ := grid_site (P:=P) s v n k (by omega)
    apply hn
    have hh := congrFun (congrArg Subtype.val hf) x
    change eval (chartPts (n:=n) (s:=s) χ v x) f.val = 0 at hh
    rw [chartPts,hx,add_sub_cancel_right] at hh
    rw [he,add_zero]
    exact hh
  apply Subtype.ext
  refine MvPolynomial.funext fun y => ?_
  obtain ⟨a,ha⟩ := delta_onto (P:=P) v _ (χ.here y)
  have ht := he a
  rw [LinearMap.comp_apply,ha,χ.right,add_zero,hz,map_zero] at ht
  simpa using ht.symm

theorem flag_rank (s : Bool) (P : Body) [Nonempty P.V]
    (h : j + Fintype.card P.V ≤ n) :
    Module.finrank ℝ (evalOn P (sites s P n) j) = (dim P + j).choose (dim P) := by
  obtain ⟨χ⟩ := chart P
  obtain ⟨v⟩ := (inferInstance : Nonempty P.V)
  exact (LinearEquiv.ofBijective (toFlag χ v s n j)
    ⟨toFlag_inj χ v s h,toFlag_surj χ v s n j⟩).finrank_eq.symm.trans
      (rank_poly (dim P) j)

end Persist.Growth.Grid

namespace Persist.Growth
open GeoJoin Reeve
variable {s : Bool} {P : Body} [Nonempty P.V] {F : GradedSeries} {n j : ℕ}

theorem SceneSeries.stable (hF : SceneSeries s P F) (hn : j + Fintype.card P.V ≤ n) :
    (PowerSeries.coeff n F).coeff j =
      PowerSeries.coeff j (PowerSeries.invOneSubPow ℤ (dim P)).val := by
  have h : (PowerSeries.invOneSubPow ℤ (dim P)).val =
      (1-PowerSeries.X) * (PowerSeries.invOneSubPow ℤ (dim P+1)).val := by
    simpa using (PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ
      (dim P) 1).symm
  rw [h,hF,sub_mul,one_mul,map_sub,PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.coeff_mk,rankJump, Grid.flag_rank s P hn]
  cases j with
  | zero => simp
  | succ l =>
    rw [if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,Grid.flag_rank s P (by omega),
      PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_mk]
    exact Nat.cast_sub (Nat.choose_le_choose _ (by omega))

end Persist.Growth
