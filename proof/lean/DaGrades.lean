import DaFrame

noncomputable section
namespace Persist.CentralJoin
open GeoJoin Harmonic Harmonic.Face Finset Polynomial
open Reeve (GradedSeries binomialFactor)
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 225000

variable {P Q : Body}

def frameRow (P Q : Body) (n : ℕ) : Polynomial ℤ :=
  X^2 * row (D P Q) n + X * strip P Q n + strip P Q (n+1)

theorem frame_coeff (P Q : Body) [Nonempty P.V] (n j : ℕ) :
    (frameRow P Q n).coeff j = (Fintype.card (frameType P Q n j) : ℤ) := by
  rw [frameRow,pow_two,mul_assoc,coeff_add,coeff_add]
  match j with
  | 0 =>
    change _ = (Fintype.card (Cell P Q (n+1) 0) : ℤ)
    simp only [coeff_X_mul_zero,zero_add,strip_coeff]
  | 1 =>
    change _ = (Fintype.card (Cell P Q n 0 ⊕ Cell P Q (n+1) 1) : ℤ)
    rw [coeff_X_mul _ 0,coeff_X_mul _ 0,coeff_X_mul_zero,zero_add,
      strip_coeff,strip_coeff,Fintype.card_sum,Nat.cast_add]
  | j+2 =>
    change _ = (Fintype.card
      ((Fin (Face.rank (D P Q) n j) ⊕ Cell P Q n (j+1)) ⊕ Cell P Q (n+1) (j+2)) : ℤ)
    rw [coeff_X_mul,coeff_X_mul,coeff_X_mul,strip_coeff,strip_coeff,row,Face.actual,
      Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Nat.cast_add]

theorem row_step (p : Quant P) (q : Quant Q) (n : ℕ) :
    row (D P Q) (n+1) = frameRow P Q n := by
  haveI := p.simple.ne
  apply sub_eq_zero.mp
  apply mass_rigid _ (residual_mass p q n)
  intro j
  change 0 ≤ (row (D P Q) (n+1) - frameRow P Q n).coeff j
  rw [coeff_sub,frame_coeff,row,Face.actual]
  exact sub_nonneg.mpr (Int.ofNat_le.mpr (count_ind (frame_ind P Q n j)
    fun i => packet_mem p q (frame_packet P Q n j i)))

theorem frame_card (p : Quant P) (q : Quant Q) (n j : ℕ) :
    Fintype.card (frameType P Q n j) = Face.rank (D P Q) (n+1) j := by
  haveI := p.simple.ne
  have he := congrArg (fun f : Polynomial ℤ => f.coeff j) (row_step p q n)
  dsimp only at he
  rw [frame_coeff,row,Face.actual] at he
  exact_mod_cast he.symm

theorem packet_span (p : Quant P) (q : Quant Q) (n j : ℕ) :
    part (D P Q) (n+1) j = Submodule.span ℝ (packet P Q n j) := by
  haveI := p.simple.ne
  haveI := part_finite (D P Q) (n+1) j
  have hs : Set.range (frame P Q n j) ⊆ packet P Q n j := by
    rintro _ ⟨i,rfl⟩
    exact frame_packet P Q n j i
  have ht : Submodule.span ℝ (Set.range (frame P Q n j)) = part (D P Q) (n+1) j := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (fun _ h => packet_mem p q (hs h))
    rw [finrank_span_eq_card (frame_ind P Q n j),frame_card p q]
  apply le_antisymm
  · rw [←ht]
    exact Submodule.span_mono hs
  exact Submodule.span_le.mpr fun _ h => packet_mem p q h

theorem D_grades (p : Quant P) (q : Quant Q) :
    (bn 1 2 : GradedSeries)*grades (D P Q) =
      (bn 1 0 : GradedSeries)*(Persist.plus 1 1 : GradedSeries)*grades P*grades Q := by
  haveI := p.simple.ne
  haveI := q.simple.ne
  rw [show (bn 1 0 : GradedSeries)*(Persist.plus 1 1 : GradedSeries)*grades P*grades Q =
      (Persist.plus 1 1 : GradedSeries) * core P Q by rw [core,bn_coe];ring]
  rw [bn,Persist.plus,pow_one,pow_one,Polynomial.coe_sub,Polynomial.coe_add,
    Polynomial.coe_mul,Polynomial.coe_mul,Polynomial.coe_X,Polynomial.coe_C,Polynomial.coe_C,
    Polynomial.coe_one,sub_mul,add_mul,one_mul,one_mul,mul_assoc,mul_assoc]
  apply PowerSeries.ext
  intro n
  rw [map_sub,map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul,PowerSeries.coeff_zero_X_mul,
      (actual_grades _).at_zero,show PowerSeries.coeff 0 (core P Q)=1 from strip_zero P Q]
    ring
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_succ_X_mul]
    change row (D P Q) (n+1)-X^2 * row (D P Q) n = strip P Q (n+1) + X * strip P Q n
    rw [row_step p q n,frameRow]
    ring

theorem Quant.unique_interior (p : Quant P) (x : Pt P) :
    Growth.sites true P 1 x ↔ x=0 := by
  rw [p.open_succ 0]
  exact ⟨fun hx => zero_scene P ⟨x,hx⟩,fun e => e.symm ▸ inside_zero P⟩

end Persist.CentralJoin
