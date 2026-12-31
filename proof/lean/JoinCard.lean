import JoinGeoBasic
import JoinInd

noncomputable section
namespace GeoJoin
open Finset Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
variable {n j k d m L : ℕ}

variable {P Q : Body} {A : Code P} {B : Code Q}

def sliceEq (A : Code P) (B : Code Q) (F : ℕ → A.D × B.D × ℂ → Poly (fuse P Q)) (n : ℕ) :
    Level (joined A B F) n ≃
        (Σ j : Fin (n+1),Level A j.val × Level B (n-j.val)) where
  toFun x := by
    obtain ⟨⟨a,b,h⟩,hx⟩ := x
    change A.cost a+B.cost b+h ≤ n at hx
    exact ⟨⟨A.cost a+h,by omega⟩,⟨a,by simp⟩,⟨b,by simp only; omega⟩⟩
  invFun x := by
    obtain ⟨⟨j,hj⟩,⟨a,ha⟩,⟨b,hb⟩⟩ := x
    change A.cost a ≤ j at ha
    change B.cost b ≤ n-j at hb
    exact ⟨⟨a,b,j-A.cost a⟩,show A.cost a+B.cost b+(j-A.cost a) ≤ n by omega⟩
  left_inv := by
    rintro ⟨⟨a,b,h⟩,hx⟩
    apply Subtype.ext
    change (a,b,A.cost a+h-A.cost a)=(a,b,h)
    simp
  right_inv := by
    rintro ⟨⟨j,hj⟩,⟨a,ha⟩,⟨b,hb⟩⟩
    have he : A.cost a + (j-A.cost a) = j := Nat.add_sub_of_le ha
    apply Sigma.ext (show (⟨A.cost a + (j-A.cost a),_⟩:Fin (n+1))=⟨j,hj⟩ from Fin.ext he)
    have aux : ∀ i j : ℕ, i=j → ∀ x : Level A i × Level B (n-i),
        ∀ y : Level A j × Level B (n-j), x.1.val=y.1.val → x.2.val=y.2.val → HEq x y := by
      rintro i j rfl x y h₁ h₂
      exact heq_of_eq (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂))
    exact aux _ _ he _ _ rfl rfl

end GeoJoin
