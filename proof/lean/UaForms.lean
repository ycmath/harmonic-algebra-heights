import UaBody
import UbBill

noncomputable section
namespace Persist.Horizon
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

def tag (t : Data) (v : Label t) : Ax t →₀ ℕ := Finsupp.equivFunOnFinite.symm v
def base (t : Data) (v : Label t) : Form (body t true) := MvPolynomial.monomial (tag t v) 1
def rowForm (t : Data) (s : Bool) (n j : ℕ) (v : Labels t s n j) : Form (body t s) := base t v.val
lemma tag_inj (t : Data) : Function.Injective (tag t) := Finsupp.equivFunOnFinite.symm.injective
lemma tag_add (t : Data) (v w : Label t) : tag t (v+w)=tag t v + tag t w := by ext i;rfl

lemma pay_ge {σ : Type} [Fintype σ] (c : σ → Shape) (h : ∀ i,OK (c i)) (v : σ → ℕ) :
    size v ≤ 2*pay c v := by
  rw [pay,mul_sum]
  exact sum_le_sum (fun i _ => Pack.ge _ (h i) _)
lemma charge_ge (t : Data) (s : Bool) (v : Label t) : size v ≤ 2*charge t s v := by
  rw [size,Fintype.sum_option,charge,Nat.mul_add]
  exact Nat.add_le_add (show v none ≤ 2*take s (v none) by
     unfold take UnitGap.wob;split_ifs <;> omega)
    (pay_ge _ (coin_ok t s) (v ∘ some))

end Persist.Horizon
