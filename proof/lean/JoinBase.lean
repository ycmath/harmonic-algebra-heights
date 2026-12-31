import ReeveFormal

noncomputable section
namespace GeoJoin
open Finset Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
variable {n j k d m L : ℕ}

structure Body where
  A : Type
  V : Type
  [fa : Fintype A]
  [fv : Fintype V]
  mat : V → A → ℤ

attribute [instance] Body.fa Body.fv
abbrev Pt (P : Body) := P.A → ℤ

def node (P : Body) (i : P.V) (j : P.A) : ℝ := (P.mat i j:ℝ)
def inside (P : Body) (n : ℕ) (x : Pt P) :=
  ∃ c : P.V → ℝ, (∀ i,0 ≤ c i) ∧ (∑ i, c i) = n ∧
    ∀ j, (x j:ℝ) = ∑ i,c i * node P i j

abbrev Scene (P : Body) (n : ℕ) := {x : Pt P // inside P n x}

def idp (P : Body) := ∀ n x, inside P n x ↔
  ∃ f : Fin n → Pt P, (∀ i,inside P 1 (f i)) ∧ ∑ i,f i=x

structure Valid (P : Body) : Prop where
  base : ∃ j, P.mat j=0
  count : Fintype.card P.V=Fintype.card P.A+1
  ind : AffineIndependent ℝ (node P)
  split : idp P
  finite : ∀ n, Finite (Scene P n)

def pure : Body := ⟨Empty,Unit,fun _ _ => 0⟩

def fuse (P Q : Body) : Body where
  A := Option (P.A ⊕ Q.A)
  V := P.V ⊕ Q.V
  mat i := fun h => match h with
    | none => Sum.elim (fun _ => 1) (fun _ => 0) i
    | some (.inl j) => Sum.elim (fun v => P.mat v j) (fun _ => 0) i
    | some (.inr j) => Sum.elim (fun _ => 0) (fun v => Q.mat v j) i

def point (P Q : Body) (i : ℕ) (a : Pt P) (b : Pt Q) : Pt (fuse P Q) :=
  fun h => match h with
    | none => (i:ℤ)
    | some (.inl j) => a j
    | some (.inr j) => b j

def degreeFiltration (P : Body) (n l : ℕ) : Submodule ℂ (Scene P n → ℂ) where
  carrier := {f | ∃ M : MvPolynomial P.A ℂ, M.totalDegree ≤ l ∧
      ∀ i : Scene P n, MvPolynomial.eval (fun j => (i.val j:ℂ)) M = f i}
  zero_mem' := ⟨0,by simp,by simp⟩
  add_mem' := by
    rintro f g ⟨X,hX,hf⟩ ⟨Y,hY,hg⟩
    refine ⟨X+Y,(MvPolynomial.totalDegree_add ..).trans (max_le hX hY),?_⟩
    intro a;rw [map_add,hf,hg];rfl
  smul_mem' := by
    rintro r f ⟨X,hX,hf⟩
    refine ⟨MvPolynomial.C r*X,(MvPolynomial.totalDegree_mul ..).trans ?_,?_⟩
    · simpa using hX
    intro a;rw [map_mul,MvPolynomial.eval_C,hf];rfl

def h (P : Body) (n l : ℕ) := Module.finrank ℂ (degreeFiltration P n l)
def ehr (P : Body) (n l : ℕ) := h P n l - if l=0 then 0 else h P n (l-1)

end GeoJoin
