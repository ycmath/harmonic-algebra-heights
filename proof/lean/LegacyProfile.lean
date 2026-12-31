import HeightActual
import LegacyChart

noncomputable section
namespace Persist.Horizon.Audit.Legacy
open GeoJoin Harmonic Growth CentralJoin Reader
open scoped Classical ENat
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
open Persist.Horizon.Audit.Cone Persist.Horizon.Audit.Cone.Boundary
variable {P Q : Body} {d a : ℕ}

theorem principal (p : Generated P) (h : Realizes P d a) [Nonempty P.V] :
    Profile (z P) d a := by
  obtain ⟨c⟩ := chart p h
  have hp : Profile (z P) (Fintype.card P.A) c.J.card := by
    refine @full_profile (algebra P) inferInstance P.A inferInstance inferInstance inferInstance
      c.into c.into_inj c.periodAt c.frame.pos (z P)
      ?_ c.J (lengthD c.e) (goodD c.pos) (zi c) (kernel_dvd c)
      (fun i => c.e i.val) (fun i => c.pos i.val) ?_
    · intro i m
      exact z_clear c i m
    intro i
    exact hits c i
  have eq : Fintype.card P.A = d :=
    (show dim P = Fintype.card P.A from h.1.ind.finrank_vectorSpan h.1.card).symm.trans h.2.2.1
  rw [eq,c.count] at hp
  exact hp

theorem special (p : Generated P) (h : Realizes P d a) :
    IsGreatest (principalHeights (algebra P)) (↑a+1) ∧
    IsLeast {k | Cleared (algebra P) k} a := by
  letI := h.1.ne
  obtain ⟨c⟩ := chart p h
  exact ⟨(Legacy.principal p h).greatest,c.frame.minimum⟩
end Persist.Horizon.Audit.Legacy
