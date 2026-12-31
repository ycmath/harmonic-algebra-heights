import JoinCompose
import JoinReal

noncomputable section
namespace GeoJoin
open Finset Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
variable {n j k d m L : ℕ}

open Reeve (GradedSeries BiPoly formalDen counts)
open Reeve.Formal

def realGrade (P : Body) (n L : ℕ) :=
  Module.finrank ℝ (realEvaluation P n L) -
   if L=0 then 0 else Module.finrank ℝ (realEvaluation P n (L-1))

end GeoJoin
