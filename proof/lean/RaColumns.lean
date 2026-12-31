import RaFraction
import RaStable

/- For a fixed grade the first difference in dilation has finite
   support. Consequently (1-t)F can also be read in ℤ[t][[q]]. -/
noncomputable section
namespace Persist.Growth
open GeoJoin Reeve Polynomial Finset
open scoped Classical
set_option maxHeartbeats 1500000

variable {s : Bool} {P : Body} {F G : GradedSeries}

def Reflects (F G : GradedSeries) : Prop :=
  ∀ n j, (PowerSeries.coeff n F).coeff j = (PowerSeries.coeff j G).coeff n

theorem Reflects.symm (h : Reflects F G) : Reflects G F := fun _ _ => (h _ _).symm

theorem Reflects.flipPoly (p : BiPoly) : Reflects p (flip p) := by
  intro n j
  rw [coeff_coe,coeff_coe,flip_coeff]

theorem Reflects.mul {A B : GradedSeries} (h : Reflects F G) (g : Reflects A B) :
    Reflects (F*A) (G*B) := by
  intro n j
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul,finset_sum_coeff,finset_sum_coeff]
  simp only [coeff_mul,h _ _,g _ _]
  rw [sum_comm]

theorem Reflects.clearing {D N : BiPoly} (h : Reflects F G) (c : Clearing F N D) :
    Clearing G (flip N) (flip D) := by
  refine ⟨flip_ne.mpr c.nz,?_⟩
  ext n j
  rw [← ((Reflects.flipPoly D).mul h) j n,c.eq]
  exact Reflects.flipPoly N j n

def delta (F : GradedSeries) := (1-PowerSeries.X) * F

def columns (P : Body) (F : GradedSeries) : GradedSeries :=
  PowerSeries.mk fun j => ∑ n ∈ range (j+Fintype.card P.V+1),
    monomial n ((PowerSeries.coeff n (delta F)).coeff j)

lemma delta_eq (F : GradedSeries) : delta F = (bn 1 0:GradedSeries)*F := by simp [delta,bn]

variable [Nonempty P.V]

theorem SceneSeries.tail (h : SceneSeries s P F) (n j : ℕ)
    (hn : j + Fintype.card P.V < n) : (PowerSeries.coeff n (delta F)).coeff j = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [delta,sub_mul,one_mul,map_sub,PowerSeries.coeff_succ_X_mul,coeff_sub,
      h.stable (by omega),h.stable (by omega),sub_self]

theorem SceneSeries.reflects (h : SceneSeries s P F) :
    Reflects (delta F) (columns P F) := by
  intro n j
  rw [columns,PowerSeries.coeff_mk,finset_sum_coeff]
  by_cases hn : n < j + Fintype.card P.V + 1
  · simp [coeff_monomial,hn]
  · rw [h.tail _ _ (by omega)]
    simp [coeff_monomial,hn]

lemma delta_sum (F : GradedSeries) (m : ℕ) :
    ∑ n ∈ range (m+1), PowerSeries.coeff n (delta F) = PowerSeries.coeff m F := by
  induction m with
  | zero => simp [delta,sub_mul]
  | succ m ih =>
    rw [sum_range_succ,ih,delta,sub_mul,one_mul,map_sub,PowerSeries.coeff_succ_X_mul]
    ring

def atOne : (Polynomial ℤ) →+* ℤ := evalRingHom 1

theorem SceneSeries.col_value (h : SceneSeries s P F) (j : ℕ) :
    atOne (PowerSeries.coeff j (columns P F)) =
      PowerSeries.coeff j (PowerSeries.invOneSubPow ℤ (dim P)).val := by
  rw [← h.stable (n:=j+Fintype.card P.V) le_rfl,←delta_sum F (j+Fintype.card P.V),finset_sum_coeff]
  simp [columns,atOne,eval_monomial]

theorem SceneSeries.specialize (h : SceneSeries s P F) :
    PowerSeries.map atOne (columns P F) = (PowerSeries.invOneSubPow ℤ (dim P)).val := by
  ext j
  rw [PowerSeries.coeff_map,h.col_value]

theorem SceneSeries.col_ne (h : SceneSeries s P F) :
    (columns P F).coeff 0 ≠ 0 := by
  have hc := h.col_value 0
  have h1 : PowerSeries.coeff 0 (PowerSeries.invOneSubPow ℤ (dim P)).val = 1 := by
    cases dim P with
    | zero => rw [PowerSeries.invOneSubPow_zero]; simp
    | succ d => simp [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  rw [h1] at hc
  intro hz
  rw [hz,map_zero] at hc
  contradiction

theorem SceneSeries.nz (h : SceneSeries s P F) : F ≠ 0 := by
  intro he
  apply h.col_ne
  ext i
  rw [←h.reflects,he,delta,mul_zero,map_zero,coeff_zero,coeff_zero]

end Persist.Growth
