import UaForms
import UcGeometry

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
def atX (s : Bool) (k : ℕ) := if s then UnitGap.turn k else k
def off (s : Bool) (k : ℕ) : ℤ :=
  if s then -((UnitGap.turn k / 3 : ℕ):ℤ) else 0

omit sc in
theorem invol (s : Bool) (k : ℕ) : atX s (atX s k)=k := by
  cases s
  · rfl
  exact UnitGap.turn_turn k

lemma formula (t : Data) (s : Bool) (n k : ℕ) (y z : ℤ) (u : ℤ) (v : Lane t → ℤ) (h : Slots t → ℤ) :
    fits t s n (atX s k) y z u v h ↔
    0≤u ∧ (∀ i,0≤v i) ∧ (∀ j, ((t.q (t.p j):ℤ)-1)*v (t.p j) ≤ t.q (t.p j)*h j) ∧ off s k ≤ y ∧ off s k ≤ z ∧
      (take s k:ℤ) + (y-off s k) + (z-off s k) +
        (w s:ℤ)*u + cost t v h ≤ (L:ℤ)*n := by
  simp only [fits,Int.natCast_nonneg,true_and]
  refine and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right fun _ => ?_))
  cases s
  · simp only [take,w,atX,off,Bool.false_eq_true,if_false]
    push_cast
    omega
  simp only [take,w,atX,off,if_true,UnitGap.wob,UnitGap.turn,Fan.swap]
  split_ifs <;> omega

def floorY (t : Data) (i : Lane t) (u : ℕ) : ℕ := u-u/t.q i

lemma floor_test (t : Data) (i : Lane t) (u : ℕ) (v : ℤ) :
    ((t.q i:ℤ)-1)*u ≤ (t.q i:ℤ)*v ↔ (floorY t i u:ℤ) ≤ v := by
  have h : 0<(t.q i:ℤ) := by exact_mod_cast q_pos t i
  rw [floorY,Int.natCast_sub (Nat.div_le_self ..),Int.natCast_ediv]
  rw [sub_mul,one_mul,mul_comm, mul_comm _ v]
  rw [show (u:ℤ) - (u:ℤ)/(t.q i) ≤ v ↔ (u:ℤ)-v ≤ (u:ℤ)/(t.q i) by omega,
    Int.le_ediv_iff_mul_le h,sub_mul]
  omega

def anchors (t : Data) (v : Lane t → ℕ) (h : Slots t → ℕ) (j : Slots t) : ℤ :=
  (floorY t (t.p j) (v (t.p j)):ℤ) + h j

lemma cost_equal (t : Data) (v : Lane t → ℕ) (h : Slots t → ℕ) :
    cost t (fun i => v i) (anchors t v h) =
      (∑ i, (bill (lane t i) (v i):ℤ)) + ∑ j,(t.w j:ℤ)*h j := by
  simp only [cost,anchors,mul_add,sum_add_distrib]
  rw [group t (fun i => (floorY t i (v i):ℤ)),←add_assoc,←sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have e := congrArg (fun k : ℕ => (k:ℤ)) (Pack.exact_bill _ (ok t i) (v i))
  simp only [Nat.cast_add,Nat.cast_mul,lane] at e ⊢
  rw [floorY,Int.natCast_sub (Nat.div_le_self ..)]
  linear_combination -e

end Nodes

end Persist.Horizon
