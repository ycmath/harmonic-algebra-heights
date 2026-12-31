import HcRank
import VsGauge

/-! Total cardinalities for the two actual filtrations. At q=1 the
free vertex variable is removed exactly once. -/
noncomputable section
namespace Persist.Vertex
open GeoJoin Finset Polynomial
open Reeve (GradedSeries binomialFactor)
open CentralJoin (Quant)
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

variable {P Q : Body}

def births (Q : Body) : GradedSeries := binomialFactor 1 0 * grades Q
def predicted (P Q : Body) (s : Bool) : GradedSeries := births Q * Growth.series s P

lemma eval_births (q : Quant Q) (n : ℕ) :
    eval 1 (PowerSeries.coeff n (births Q)) = (Nat.card (First Q n):ℤ) := by
  rw [births,binomialFactor,pow_zero,map_one,one_mul,pow_one,sub_mul,one_mul,map_sub]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul,sub_zero,first_zero]
    exact CentralJoin.row_mass Q 0
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul,eval_sub]
    change eval 1 (CentralJoin.row Q (n+1)) - eval 1 (CentralJoin.row Q n) = _
    rw [CentralJoin.row_mass,CentralJoin.row_mass,first_succ q,Nat.cast_add]
    ring

theorem eval_sites (P : Body) (s : Bool) (n : ℕ) :
    eval 1 (PowerSeries.coeff n (Growth.series s P)) =
      (Nat.card (Subtype (Growth.sites s P n)) : ℤ) := by
  let Z := Growth.sites s P n
  haveI : Finite (Subtype Z) := Growth.sites_finite s P n
  letI := Fintype.ofFinite (Subtype Z)
  obtain ⟨d,hd⟩ := Growth.Fiber.eval_top P Z
  let r := max d (PowerSeries.coeff n (Growth.series s P)).natDegree
  have hr : d ≤ r := le_max_left _ _
  have hm : (PowerSeries.coeff n (Growth.series s P)).natDegree < r+1 :=
    Nat.lt_succ_of_le (le_max_right _ _)
  have htop : Growth.Fiber.stage P Z r = ⊤ := by
    refine top_unique (hd.ge.trans ?_)
    rintro f ⟨F,hF,e⟩
    exact ⟨F,hF.trans hr,e⟩
  have hc : (∑ i ∈ range (r+1),rankJump P Z i) = Nat.card (Subtype Z) := by
    rw [UnitGap.telescope,Growth.Fiber.rank_eq,htop,finrank_top,
      Module.finrank_pi,Nat.card_eq_fintype_card]
  rw [eval_eq_sum_range' hm]
  change _ = (Nat.card (Subtype Z):ℤ)
  rw [←hc,Nat.cast_sum]
  exact sum_congr rfl fun i _ => by rw [one_pow,mul_one];exact Growth.model s P n i

theorem equal_mass (v : P.V) (q : Quant Q) (s : Bool) (n : ℕ) :
    eval 1 (PowerSeries.coeff n (Growth.series s (S P Q v))) =
      eval 1 (PowerSeries.coeff n (predicted P Q s)) := by
  rw [eval_sites,card_sum v q,predicted,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,←Fin.sum_univ_eq_sum_range,Nat.cast_sum]
  change _ = (evalRingHom (1:ℤ)) _
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  change _ = eval 1 (_*_)
  rw [eval_mul,eval_births q,eval_sites,Nat.cast_mul]

end Persist.Vertex
