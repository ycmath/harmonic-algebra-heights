import YcCost
import YcDual

noncomputable section
namespace Persist.Twelve.Geometry
open GeoJoin Finset CentralJoin
open scoped Classical
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 230000

variable (t : Data) (s : Bool)

def cap (s : Bool) : ℤ := if s then 36 else 12

def wall : Vert t → (Ax t → ℤ) → ℤ
  | none, r =>
    if s then 5*r ix + 3*(r iy+r iz+6*r iu+cost t (lanes t r) (slots t r))
    else 2*r ix+r iy+r iz+3*r iu+cost t (lanes t r) (slots t r)
  | some none, r => -r ix
  | some (some none), r => if s then -(3*r iy+r ix) else -r iy
  | some (some (some none)), r => if s then -(3*r iz+r ix) else -r iz
  | some (some (some (some none))), r => -r iu
  | some (some (some (some (some (.inl i))))), r => -r (iv i)
  | some (some (some (some (some (.inr j))))), r =>
      ((t.q (t.p j):ℤ)-1)*r (iv (t.p j)) - (t.q (t.p j):ℤ)*r (ih j)

def support (i : Vert t) : Pt (body t s) →+ ℤ where
  toFun := wall t s i
  map_zero' := by
    rcases i with _|(_|(_|(_|(_|i|j)))) <;> simp [wall,lanes,slots,cost]
  map_add' x y := by
    rcases i with _|(_|(_|(_|(_|i|j)))) <;> cases s <;>
      simp [wall,lanes,slots,cost,mul_add,sum_add_distrib] <;> ring

def depth : Ax t → ℤ
  | none => if s then 12 else 6
  | some none => if s then 36 else 12
  | some (some none) => if s then 36 else 12
  | some (some (some none)) => if s then 2 else 4
  | some (some (some (some (.inl i)))) => period (lane t i)
  | some (some (some (some (.inr j)))) => (t.q (t.p j):ℤ)*((12/t.w j:ℕ):ℤ)

lemma depth_pos (i : Ax t) : 0 < depth t s i := by
  rcases i with _|(_|(_|(_|i|j)))
  · cases s <;> norm_num [depth]
  · cases s <;> norm_num [depth]
  · cases s <;> norm_num [depth]
  · cases s <;> norm_num [depth]
  · rw [depth];exact_mod_cast period_pos t i
  rw [depth]
  exact mul_pos (by exact_mod_cast q_pos t (t.p j)) (by exact_mod_cast slot_pos t j)

lemma upper_centre : support t s none (centre t s) = cap s - 1 := by
  change wall t s none (centre t s) = _
  simp only [wall,centre,lanes_pack,slots_pack,cost_one,pack,cap]
  cases s <;> norm_num

lemma lower_centre (i : Ax t) : support t s (some i) (centre t s) = -1 := by
  change wall t s (some i) (centre t s) = _
  rcases i with _|(_|(_|(_|i|j))) <;> cases s <;> norm_num [wall,centre,pack]

lemma upper_tip (i : Ax t) : support t s none (raw t s (some i)) = cap s := by
  change wall t s none (raw t s (some i)) = _
  rcases i with _|(_|(_|(_|i|j)))
  · cases s <;> norm_num [raw,wall,tip,lanes_pack,slots_pack,cost_zero,pack,cap]
  · cases s <;> norm_num [raw,wall,lanes_pack,slots_pack,cost_zero,pack,cap]
  · cases s <;> norm_num [raw,wall,lanes_pack,slots_pack,cost_zero,pack,cap]
  · cases s <;> norm_num [raw,wall,lanes_pack,slots_pack,cost_zero,pack,cap]
  · have e := cost_column t i
    unfold slope at e
    simp only [raw,wall,tx,lanes_pack,slots_pack,e,pack,cap]
    cases s <;> norm_num
  simp only [raw,wall,lanes_pack,slots_pack,cost_slot,pack,cap]
  cases s <;> norm_num

lemma lower_tip (i j : Ax t) :
    support t s (some i) (raw t s (some j)) = if i=j then -(depth t s i) else 0 := by
  change wall t s (some i) (raw t s (some j)) = _
  rcases i with _|(_|(_|(_|i|i))) <;> rcases j with _|(_|(_|(_|j|j))) <;>
    simp [wall,raw,tip,tx,pack,depth,-Int.natCast_ediv] <;> try (cases s <;> norm_num)
  all_goals split <;> simp_all
  all_goals simpa [slope] using sub_eq_zero.mpr (anchor t j)

end Persist.Twelve.Geometry
