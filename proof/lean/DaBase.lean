import WaLattice

noncomputable section
namespace Persist.CentralJoin
open GeoJoin Finset
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 225000

/-- Lattice sites of all fractional dilates are cut out by integral thresholds,
with strict inequality exactly for the open version. -/
structure Quant (P : Body) : Prop where
  simple : Simple P
  idp : GeoJoin.idp P
  zero : inside P 1 0
  reach_iff : ∀ (s : Bool) (h : ℝ) (x : Pt P), Cap.reach P s h x ↔
    ∃ m : ℕ, Cap.mode s (h - (m:ℝ)) ∧ inside P m x

def D (P Q : Body) : Body where
  A := Option (P.A ⊕ Q.A)
  V := P.V ⊕ Q.V
  mat i := fun h => match h with
    | none => Sum.elim (fun _ => 1) (fun _ => -1) i
    | some (.inl j) => Sum.elim (fun v => P.mat v j) (fun _ => 0) i
    | some (.inr j) => Sum.elim (fun _ => 0) (fun v => Q.mat v j) i

def pack (P Q : Body) (u : ℤ) (x : Pt P) (y : Pt Q) : Pt (D P Q) :=
  fun h => match h with
    | none => u
    | some (.inl j) => x j
    | some (.inr j) => y j

variable {P Q : Body} {n m : ℕ}

def fst (P Q : Body) (w : Pt (D P Q)) : Pt P := fun i => w (some (.inl i))
def snd (P Q : Body) (w : Pt (D P Q)) : Pt Q := fun i => w (some (.inr i))

@[simp] theorem fst_pack (P Q : Body) (u : ℤ) (x : Pt P) (y : Pt Q) :
    fst P Q (pack P Q u x y) = x := rfl
@[simp] theorem snd_pack (P Q : Body) (u : ℤ) (x : Pt P) (y : Pt Q) :
    snd P Q (pack P Q u x y) = y := rfl
@[simp] theorem pack_none (P Q : Body) (u : ℤ) (x : Pt P) (y : Pt Q) :
    pack P Q u x y none = u := rfl

theorem repack (P Q : Body) (w : Pt (D P Q)) :
    pack P Q (w none) (fst P Q w) (snd P Q w) = w := by
  funext i
  change Option (P.A ⊕ Q.A) at i
  rcases i with _|(_|_) <;> rfl

theorem pack_add (P Q : Body) (u v : ℤ) (x x' : Pt P) (y y' : Pt Q) :
    pack P Q u x y + pack P Q v x' y' = pack P Q (u+v) (x+x') (y+y') := by
  funext i
  change Option (P.A ⊕ Q.A) at i
  rcases i with _|(_|_) <;> rfl

theorem Quant.enlarge (p : Quant P) {x : Pt P} (h : m ≤ n) (hx : inside P m x) :
    inside P n x :=
  (p.reach_iff false n x).mpr ⟨m,sub_nonneg.mpr (by exact_mod_cast h),hx⟩

theorem Quant.open_succ (p : Quant P) (n : ℕ) (x : Pt P) :
    Growth.sites true P (n+1) x ↔ inside P n x := by
  rw [Cap.site_reach,p.reach_iff]
  constructor
  · rintro ⟨m,hm,hx⟩
    have h : (m:ℝ) < ((n+1:ℕ):ℝ) := sub_pos.mp hm
    exact p.enlarge (Nat.le_of_lt_succ (by exact_mod_cast h)) hx
  intro hx
  exact ⟨n,sub_pos.mpr (by push_cast; linarith),hx⟩

end Persist.CentralJoin
