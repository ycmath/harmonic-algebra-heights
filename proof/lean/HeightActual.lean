import CombinedFace
import HeightProof
import Intrinsic

/-! The ideal profile is obtained on Harmonic.algebra itself. -/
noncomputable section
namespace Persist.Horizon.Audit.Cone.Boundary
open MvPolynomial
open scoped Classical ENat
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 200000
open GeoJoin Harmonic CentralJoin
variable {P Q : Body} {a d : ℕ}

theorem principal (p : Reader.Family P) (h : Realizes P d a) [Nonempty P.V] :
    Profile (z P) d a := by
  obtain ⟨c⟩ := atlas p h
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

theorem height_and_repair (p : Reader.Family P) (h : Realizes P d a) :
    IsGreatest (principalHeights (algebra P)) (↑a+1) ∧
    IsLeast {k | Cleared (algebra P) k} a := by
  letI := h.1.ne
  exact ⟨(principal p h).greatest,minimum p h⟩

theorem both_intrinsic (p : Reader.Family P) :
    ∃! a, Growth.Exhibits P a a ∧
      IsGreatest (principalHeights (algebra P)) (↑a+1) ∧
      IsLeast {k | Cleared (algebra P) k} a := by
  obtain ⟨a,h⟩ := p.certified
  exact ⟨a,⟨h.real.2.2.2.2.2.2.2,height_and_repair p h.real⟩,fun _ v =>
    v.2.2.unique (minimum p h.real)⟩

end Persist.Horizon.Audit.Cone.Boundary
