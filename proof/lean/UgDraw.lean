import UgShape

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

def chart (t : Data) (s : Bool) (v : Label t) : Ax t → ℤ :=
  pack (atX s (v ix):ℤ)
    (off s (v ix) + v iy) (off s (v ix)+v iz) (v iu)
    (fun i => v (iv i))
    (anchors t (fun i => v (iv i)) (fun j => v (ih j)))
def draw (t : Data) (s : Bool) (n : ℕ) (v : Label t) : Pt (body t s) :=
  chart t s v - n • centre t s

lemma rawcost (t : Data) (s : Bool) (v : Label t) :
    charge t s v = take s (v ix) + (v iy + (v iz + (w s * v iu +
      ((∑ i,bill (lane t i) (v (iv i))) + ∑ j, t.w j * v (ih j))))) := by
  simp only [charge,pay,Reg,Rest,Fintype.sum_option,Fintype.sum_sum_type,
    Function.comp_apply,coin,pure_cost,one_mul]

lemma allowed (t : Data) (s : Bool) (n : ℕ) (v : Label t) :
    inside (body t s) n (draw t s n v) ↔ charge t s v ≤ L*n := by
  rw [draw,chart,geometry,formula,rawcost,cost_equal]
  have e (j : Slots t) : ((t.q (t.p j):ℤ)-1)*v (iv (t.p j)) ≤
      (t.q (t.p j):ℤ)*anchors t (fun i => v (iv i)) (fun j => v (ih j)) j := by
    rw [floor_test,anchors];exact le_add_of_nonneg_right (by positivity)
  simp only [Int.natCast_nonneg,implies_true,true_and,le_add_iff_nonneg_right,
    add_sub_cancel_left,e]
  rw [←Int.ofNat_le]
  push_cast;omega

lemma draw_inj (t : Data) (s : Bool) (n : ℕ) : Function.Injective (draw t s n) := by
  intro v p e
  have h := sub_left_inj.mp e
  have e₀ : atX s (v ix) = atX s (p ix) := Int.ofNat_inj.mp (congrFun h none)
  have hx : v ix=p ix := Function.LeftInverse.injective (invol s) e₀
  have hi (i : Lane t) : v (iv i)=p (iv i) := Int.ofNat_inj.mp (congrFun h (iv i))
  funext j
  rcases j with _|(_|(_|(_|i|j)))
  · exact hx
  · simpa [chart,pack,hx] using congrFun h iy
  · simpa [chart,pack,hx] using congrFun h iz
  · exact Int.ofNat_inj.mp (congrFun h iu)
  · exact hi i
  simpa [chart,pack,anchors,hi] using congrFun h (ih j)

end Nodes

end Persist.Horizon
