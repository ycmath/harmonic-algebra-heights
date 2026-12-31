import JoinBase

noncomputable section
namespace GeoJoin
open Finset Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
variable {n j k d m L : ℕ}

abbrev Poly (P : Body) := MvPolynomial P.A ℂ
def read (P : Body) (x : Pt P) (F : Poly P) := MvPolynomial.eval (fun j => (x j:ℂ)) F

structure Code (P : Body) where
  I : Type
  D : Type
  cost : I → ℕ
  ord : I → ℕ
  sym : I → D → ℂ
  probe : ℕ → D → Poly P

def Test {P : Body} (A : Code P) (i : A.I) :=
  ∃ (S : Type) (_ : Fintype S) (x : S → Pt P) (c : S → ℂ),
   (∀ s,inside P (A.cost i) (x s)) ∧
   (∀ F : Poly P,F.totalDegree < A.ord i → ∑ s,c s*read P (x s) F=0) ∧
   ∀ y : A.D, (∑ s,c s*read P (x s) (A.probe (A.ord i) y))=A.sym i y

abbrev Level {P : Body} (A : Code P) (n : ℕ) := {i : A.I // A.cost i ≤ n}

structure Basis {P : Body} (A : Code P) : Prop where
  finite : ∀ n,Finite (Level A n)
  count : ∀ n, Nat.card (Level A n)=Nat.card (Scene P n)
  independent : LinearIndependent ℂ A.sym
  degree : ∀ j y,(A.probe j y).totalDegree ≤ j
  test : ∀ i,Test A i

variable {P Q : Body}

def joined (A : Code P) (B : Code Q) (F : ℕ → A.D × B.D × ℂ → Poly (fuse P Q)) :
    Code (fuse P Q) where
  I := A.I × B.I × ℕ
  D := A.D × B.D × ℂ
  cost i := A.cost i.1 + B.cost i.2.1 + i.2.2
  ord i := A.ord i.1 + B.ord i.2.1 + i.2.2
  sym i y := A.sym i.1 y.1 * B.sym i.2.1 y.2.1 * y.2.2 ^ i.2.2
  probe := F

end GeoJoin
