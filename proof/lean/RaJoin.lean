import RdBin
import RjSign
import RjRelative

/- Actual graded series and their rational degrees on either side. -/
noncomputable section
namespace Persist.Growth
open GeoJoin Reeve Polynomial
open scoped Classical
set_option maxHeartbeats 1800000

def series (s : Bool) (P : Body) : GradedSeries := Classical.choose (scene_exists s P)
theorem model (s : Bool) (P : Body) : SceneSeries s P (series s P) :=
  Classical.choose_spec (scene_exists s P)

theorem closed (P : Body) : series false P = grades P :=
  (model _ _).unique (actual P)

def RationalAt (s : Bool) (P : Body) := RationalSeries (series s P)
def amount (s : Bool) (P : Body) (h : RationalAt s P) : ℤ := obstruction P (F:=series s P) h

theorem open_coeff (P : Body) [Nonempty P.V] (n j : ℕ) :
    (PowerSeries.coeff (n+1) (series true P)).coeff j =
    (rankJump P (fun x => (fun k => (x k:ℝ)) ∈
      intrinsicInterior ℝ ((fun y => ((n+1 : ℕ) : ℝ) • y) ''
        convexHull ℝ (Set.range (node P)))) j : ℤ) := by
  rw [model true P]
  have he := funext fun x => propext (center_iff_relative P (n+1) (by omega) x)
  rw [sites,if_pos rfl]
  exact congrArg (fun Z => (rankJump P Z j : ℤ)) he

theorem open_zero (P : Body) [Nonempty P.V] : PowerSeries.coeff 0 (series true P) = 0 :=
  (model true P).zero

theorem actual_open {P : Body} (hp : Simple P) :
    ModelsOpen P (series true P) := by
  haveI := hp.ne
  refine ⟨open_zero P,?_⟩
  intro n j
  have he := funext fun x => propext (Layers.interior_center P hp _ (Nat.succ_pos n) x)
  rw [model true P,sites,if_pos rfl]
  exact congrArg (fun Z => (rankJump P Z j : ℤ)) he.symm

theorem amount_of {s : Bool} {P : Body} [Nonempty P.V] (h : RationalAt s P)
    {F : GradedSeries} (hm : SceneSeries s P F) {N D : BiPoly} (hc : Clearing F N D) :
    amount s P h = (dim P : ℤ) + ((qdeg N : ℤ) - qdeg D) := by
  obtain rfl := hm.unique (model _ _)
  exact congrArg ((dim P:ℤ) + ·) (hc.degree hm.nz h)

section join
variable {s : Bool} {P Q : Body} [Nonempty P.V] [Nonempty Q.V]
variable {F G H : GradedSeries}

end join
end Persist.Growth
