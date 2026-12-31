import Atlas
import ExtractMap
import PrimeTogether

noncomputable section
namespace Persist.Horizon.Audit.Cone
open GeoJoin Harmonic MvPolynomial
open scoped Classical
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 250000
namespace Boundary
variable {P : Body} {a d : ℕ} (c : Chart P a)

variable [Nonempty P.V]

/-- An exact kernel comparison on the chosen polynomial realization. -/
theorem boundary_divides (f : algebra P) (hf : projMap c f = 0) :
    ∃ n : ℕ, c.into (z P) ∣ c.into (f^n) := by
  refine ⟨lengthD c.e,?_⟩
  rw [map_pow,zi]
  exact pow_dvd_pow_of_dvd (kernel_dvd c f hf) _

include c in
lemma on_chart :
    hypersurface (z P) = ↑(Fintype.card P.A - a) := by
  have k := combine c.into c.into_inj c.periodAt c.frame.pos (z P)
    (z_clear c) (projMap c) (z_vanish c) (boundary_divides c)
    (fun i => c.e i.val) (fun i => c.pos i.val)
    (hits c)
  exact k.trans (congrArg (fun t : ℕ => (t : WithBot ℕ∞)) (kept_card c))

/-- Krull dimension of the harmonic ring modulo its actual height variable. -/
theorem quotient (p : Reader.Family P) (h : CentralJoin.Realizes P d a) :
    hypersurface (z P) = ↑(d-a) := by
  obtain ⟨t⟩ := atlas p h
  have eq : Fintype.card P.A = d :=
    (show dim P = Fintype.card P.A from h.1.ind.finrank_vectorSpan h.1.card).symm.trans h.2.2.1
  rw [on_chart t,eq]

end Boundary
end Persist.Horizon.Audit.Cone
