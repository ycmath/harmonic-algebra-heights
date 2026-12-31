import UgSpot

noncomputable section
namespace Persist.Horizon
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000
namespace Nodes
open Stack MvPolynomial Geometry UnitGap.Stairs
variable {t : Data} {s : Bool} {n m j : ℕ}

lemma fits_down (t : Data) (s : Bool) (n : ℕ) (x y z u : ℤ) (v v' : Lane t → ℤ)
    (h : Slots t → ℤ) (hv : ∀ i,0≤v' i ∧ v' i≤v i)
    (H : fits t s n x y z u v h) : fits t s n x y z u v' h := by
  obtain ⟨hx,hu,_,hg,hc⟩ := H
  refine ⟨hx,hu,fun i => (hv i).1,fun j => ?_,?_⟩
  · have he := t.depth j
    exact (mul_le_mul_of_nonneg_left (hv _).2 (by omega :
      0 ≤ (t.q (t.p j):ℤ)-1)).trans (hg j)
  have he : cost t v' h ≤ cost t v h := by
    rw [cost,cost]
    apply add_le_add_left
    apply sum_le_sum
    exact fun i _ => mul_le_mul_of_nonneg_left (hv i).2
      (sub_nonneg.mpr (Int.ofNat_le.mpr (W_le t i)))
  split_ifs at hc ⊢ <;> omega

variable (s : Bool) (n : ℕ) (v : Label t) (p : Picks t v)
def shift (v : Label t) : Slots t → ℤ :=
  fun j => floorY t (t.p j) (v (iv (t.p j)))
def adjusted : Label t :=
  pack (p ix).val.1
    ((if s then (p ix).val.2 0 else 0)+(p iy).val.1)
    ((if s then (p ix).val.2 1 else 0)+(p iz).val.1)
    (p iu).val.1
    (fun i => v (iv i))
    (fun j => (p (ih j)).val.1)

lemma upper (a : Ax t) : (p a).val.1 ≤ v a :=
  (Nat.le_add_right _ _).trans (p a).property

lemma mass_adjust :
    charge t s (adjusted s v p) ≤ charge t s v := by
  have hx := (p ix).property
  rw [Fin.sum_univ_two] at hx
  have hy := upper v p iy
  have hz := upper v p iz
  have hu := Nat.mul_le_mul_left (w s) (upper v p iu)
  have h : (∑ i,t.w i * (p (ih i)).val.1) ≤
      ∑ i,t.w i * v (ih i) :=
    sum_le_sum fun i _ => Nat.mul_le_mul_left _ (upper v p _)
  rw [rawcost,rawcost]
  simp only [adjusted,ix,iy,iz,iu,ih,iv,pack,take,UnitGap.wob] at *
  split_ifs <;> omega

end Nodes

end Persist.Horizon
