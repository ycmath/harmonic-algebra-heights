import UaHit

noncomputable section
namespace Persist.Horizon
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

def pack {t : Data} {α : Type} (x y z u : α) (v : Lane t → α) (h : Slots t → α) :
    Ax t → α
  | none => x
  | some none => y
  | some (some none) => z
  | some (some (some none)) => u
  | some (some (some (some (.inl i)))) => v i
  | some (some (some (some (.inr j)))) => h j

def centre (t : Data) (s : Bool) : Ax t → ℤ :=
  pack 1 (if s then 0 else 1) (if s then 0 else 1) 1 (fun _ => 1) (fun _ => 1)
def sixth : ℤ := ((L / 6 : ℕ) : ℤ)

theorem six_sixth : 6 * sixth = (L : ℤ) := by
  unfold sixth
  exact_mod_cast Nat.mul_div_cancel' six_dvd

theorem sixth_pos : 0 < sixth := by
  have hp : 0 < L / 6 := Nat.div_pos (le_trans (by decide : 6≤12) L_big) (by decide)
  unfold sixth
  exact_mod_cast hp

def tip (t : Data) (s : Bool) : Ax t → ℤ :=
  pack (if s then (L:ℤ) else 3*sixth) (if s then -(2*sixth) else 0) (if s then -(2*sixth) else 0) 0 0 0

def tx (t : Data) (i : Lane t) : Ax t → ℤ :=
  pack 0 0 0 0 (fun h => if h=i then (period (lane t i):ℤ) else 0)
     (fun j => if t.p j=i then (((t.q i-1)*(L / block (lane t i)):ℕ):ℤ) else 0)
def raw (t : Data) (s : Bool) : Vert t → Ax t → ℤ
  | none => 0
  | some none => tip t s
  | some (some none) => pack 0 (L:ℤ) 0 0 0 0
  | some (some (some none)) => pack 0 0 (L:ℤ) 0 0 0
  | some (some (some (some none))) => pack 0 0 0 (if s then sixth else 2*sixth) 0 0
  | some (some (some (some (some (.inl i))))) => tx t i
  | some (some (some (some (some (.inr j))))) =>
    pack 0 0 0 0 0 (fun h => if h=j then ((L / t.w j:ℕ):ℤ) else 0)
abbrev body (t : Data) (s : Bool) : Body where
  A := Ax t
  V := Vert t
  mat i := raw t s i - centre t s

def cost (t : Data) (v : Lane t → ℤ) (h : Slots t → ℤ) : ℤ :=
  (∑ i,((t.a i:ℤ)-W t i)*v i) + ∑ j,(t.w j:ℤ)*h j

def fits (t : Data) (s : Bool) (n : ℕ) (x y z u : ℤ) (v : Lane t → ℤ) (h : Slots t → ℤ) : Prop :=
  0 ≤ x ∧ 0 ≤ u ∧ (∀ i, 0 ≤ v i) ∧
    (∀ j, ((t.q (t.p j):ℤ)-1) * v (t.p j) ≤ (t.q (t.p j):ℤ)*h j) ∧
  if s then 0≤3*y+x ∧ 0≤3*z+x ∧
    5*x + 3*(y+z+6*u+cost t v h) ≤ 3*((L:ℤ)*n)
  else 0≤y ∧ 0≤z ∧ 2*x+y+z+3*u+cost t v h ≤ (L:ℤ)*n

def Counts (t : Data) (s : Bool) :=
  ∀ n j : ℕ, (PowerSeries.coeff n (grades (body t s))).coeff j =
    (Nat.card (Labels t s n j) : ℤ)

end Persist.Horizon
