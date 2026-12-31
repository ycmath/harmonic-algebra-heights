import RlFlag

/- Count products of a first-occurrence basis on one side and ordinary
row bases on the other. The missing summand is exactly one copy of
the preceding join component times the joining variable. -/
noncomputable section
namespace Persist.Harmonic.Face
open GeoJoin Reeve Polynomial Finset
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 190000

abbrev rank (P : Body) (n j : ℕ) := Module.finrank ℝ (part P n j)

lemma actual (P : Body) (n j : ℕ) :
    (PowerSeries.coeff n (grades P)).coeff j = (rank P n j : ℤ) := by
  rw [actual_grades,rank,part_rank,closed_jump]

lemma birth_series (P : Body) [Nonempty P.V] (n j : ℕ) :
    (PowerSeries.coeff n (binomialFactor 1 0 * grades P)).coeff j =
      (Flag.births P n j : ℤ) := by
  rw [Flag.births_eq,binomialFactor,pow_zero,map_one,one_mul,pow_one,
    sub_mul,one_mul,map_sub,coeff_sub,actual]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul,coeff_zero,if_pos rfl]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul,actual,if_neg (by omega),Nat.add_sub_cancel]

abbrev Left (P : Body) (n j : ℕ) :=
  Σ i : Fin (n+1), Σ k : Fin (j+1), Fin (Flag.births P i.val k.val)

abbrev Right (P Q : Body) (n j : ℕ) (x : Left P n j) :=
  Fin (rank Q (n-x.1.val) (j-x.2.1.val))

abbrev Grid (P Q : Body) (n j : ℕ) :=
  Fin (rank (fuse P Q) (n-1) (j-1)) ⊕ (Σ i : Left P n j, Right P Q n j i)

end Persist.Harmonic.Face
