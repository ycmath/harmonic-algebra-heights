import LowDiagonal

/-! The interpolation part of the first-disagreement obstruction.
    This uses actual evaluation ranks and requires neither a block decomposition
    nor a rational presentation of the two graded series. -/
noncomputable section
namespace Persist.Horizon.Audit.Diagonal
open GeoJoin Harmonic Growth CentralJoin Reader
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

/-- The ranks on both sides of the jump agree by the closed simplex grid. -/
theorem below {P Q : Body} [Nonempty P.V] [Nonempty Q.V] (hd : dim P = dim Q)
    (i j : ℕ) (hj : j ≤ i) : (row P i).coeff j = (row Q i).coeff j := by
  rw [row,row,Growth.actual P,Growth.actual Q]
  change (rankJump P (inside P i) j : ℤ) = (rankJump Q (inside Q i) j : ℤ)
  rw [rankJump,rankJump,Collision.ClosedGrid.rank P i j hj,
      Collision.ClosedGrid.rank P i (j-1) (by omega),
      Collision.ClosedGrid.rank Q i j hj,Collision.ClosedGrid.rank Q i (j-1) (by omega),hd]

theorem low_dvd {P Q : Body} [Nonempty P.V] [Nonempty Q.V] (hd : dim P = dim Q)
    (i : ℕ) : Polynomial.X^(i+1) ∣ row P i - row Q i := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro j hj
  rw [Polynomial.coeff_sub,below hd i j (by omega),sub_self]

lemma diag_origin (P : Body) : PowerSeries.coeff 0 (diag P) = (row P 0).coeff 0 := by
  rw [diag,PowerSeries.coeff_mk,Reader.norm,
    show (bn 1 0 : Reeve.GradedSeries) = 1-PowerSeries.X by simp [bn],
    sub_mul,one_mul,map_sub,PowerSeries.coeff_zero_X_mul,sub_zero]
  rfl

lemma diag_next (P : Body) (i : ℕ) :
    PowerSeries.coeff (i+1) (diag P) =
      (row P (i+1)).coeff (i+1) - (row P i).coeff (i+1) := by
  rw [diag,PowerSeries.coeff_mk,Reader.norm,
    show (bn 1 0 : Reeve.GradedSeries) = 1-PowerSeries.X by simp [bn],
    sub_mul,one_mul,map_sub,PowerSeries.coeff_succ_X_mul,Polynomial.coeff_sub]
  rfl

/-- At every positive height the diagonal difference is the negative of the
    first unconstrained grade in the preceding closed row. -/
theorem diagonal_link {P Q : Body} [Nonempty P.V] [Nonempty Q.V] (hd : dim P = dim Q)
    (i : ℕ) : PowerSeries.coeff (i+1) (diag P) - PowerSeries.coeff (i+1) (diag Q) =
      -((row P i - row Q i).coeff (i+1)) := by
  rw [diag_next,diag_next,below hd (i+1) (i+1) le_rfl,Polynomial.coeff_sub]
  ring

theorem first_diagonal {P Q : Body} {d a b n : ℕ} (hp : CentralJoin.Realizes P d a)
    (hq : CentralJoin.Realizes Q d b) (hn : 2 ≤ n)
    (eq : ∀ i, i < n → row P i = row Q i) :
    (∀ i, i ≤ n → PowerSeries.coeff i (diag P) = PowerSeries.coeff i (diag Q)) ∧
    PowerSeries.coeff (n+1) (diag P) - PowerSeries.coeff (n+1) (diag Q) =
      -((row P n - row Q n).coeff (n+1)) := by
  letI := hp.1.ne
  letI := hq.1.ne
  have hd := hp.2.2.1.trans hq.2.2.1.symm
  refine ⟨?_,diagonal_link hd n⟩
  intro i hi
  cases i with
  | zero => rw [diag_origin,diag_origin,eq 0 (by omega)]
  | succ i =>
    apply sub_eq_zero.mp
    rw [diagonal_link hd i,eq i (by omega),sub_self,Polynomial.coeff_zero,neg_zero]

end Persist.Horizon.Audit.Diagonal
