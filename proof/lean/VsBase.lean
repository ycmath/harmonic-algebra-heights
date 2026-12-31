import DhLaw
import HaCuts

/-! Replace the listed vertex v of P by a copy of a centered Q.
The construction keeps the actual lattice coordinates of P. -/
noncomputable section
namespace Persist.Vertex
open GeoJoin Finset
open CentralJoin (Quant)
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

abbrev Other {P : Body} (v : P.V) := {i : P.V // i ≠ v}

def S (P Q : Body) (v : P.V) : Body where
  A := P.A ⊕ Q.A
  V := Other (P:=P) v ⊕ Q.V
  mat
    | .inl i => Sum.elim (P.mat i.val) 0
    | .inr j => Sum.elim (P.mat v) (Q.mat j)

variable {P Q : Body}

def shift (P : Body) (v : P.V) (m : ℕ) : Pt P := fun i => (m:ℤ)*P.mat v i

def port (P Q : Body) (v : P.V) (m : ℕ) (x : Pt P) (y : Pt Q) : Pt (S P Q v) :=
  Sum.elim (x + shift P v m) y

def fst (P Q : Body) (v : P.V) (z : Pt (S P Q v)) : Pt P := fun i => z (.inl i)
def snd (P Q : Body) (v : P.V) (z : Pt (S P Q v)) : Pt Q := fun i => z (.inr i)

@[simp] theorem fst_port (P Q : Body) (v : P.V) (m : ℕ) (x : Pt P) (y : Pt Q) :
    fst P Q v (port P Q v m x y) = x + shift P v m := rfl

@[simp] theorem snd_port (P Q : Body) (v : P.V) (m : ℕ) (x : Pt P) (y : Pt Q) :
    snd P Q v (port P Q v m x y) = y := rfl

@[simp] theorem shift_zero (P : Body) (v : P.V) : shift P v 0 = 0 := by
  funext i
  simp [shift]

theorem shift_add (P : Body) (v : P.V) (a b : ℕ) :
    shift P v (a+b) = shift P v a + shift P v b := by
  funext i
  simp [shift,add_mul]

theorem port_zero (P Q : Body) (v : P.V) (x : Pt P) (y : Pt Q) :
    port P Q v 0 x y = Sum.elim x y := by rw [port,shift_zero,add_zero]

theorem repack (P Q : Body) (v : P.V) (m : ℕ) (z : Pt (S P Q v)) :
    port P Q v m (fst P Q v z - shift P v m) (snd P Q v z) = z := by
  rw [port,sub_add_cancel]
  funext j
  change P.A ⊕ Q.A at j
  cases j <;> rfl

theorem shift_mem (P : Body) (v : P.V) (m : ℕ) : inside P m (shift P v m) := by
  refine ⟨fun i => if i=v then (m:ℝ) else 0,?_,?_,?_⟩
  · intro i;dsimp;split <;> positivity
  · simp
  intro j
  simp [shift,node,ite_mul]

theorem extend {s : Bool} {a b : ℕ} {x y : Pt P}
    (hx : Growth.sites s P a x) (hy : inside P b y) : Growth.sites s P (a+b) (x+y) := by
  cases s
  · exact inside_add hx hy
  obtain ⟨u,hu,hs,he⟩ := (Cap.site_reach ..).mp hx
  obtain ⟨w,hw,ht,hf⟩ := hy
  refine (Cap.site_reach ..).mpr ⟨fun i => u i+w i,
    fun i => add_pos_of_pos_of_nonneg (hu i) (hw i),?_,?_⟩
  · rw [sum_add_distrib,hs,ht,Nat.cast_add]
  intro j
  simp only [Pi.add_apply,Int.cast_add,he,hf,add_mul,sum_add_distrib]

end Persist.Vertex
