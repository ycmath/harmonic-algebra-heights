import JoinModel

/-!
# Products on a free join

Each term of a probe is a separated product of two probes pulled back
along the coordinate inclusions and a power of the height variable.
Conversely every monomial is one such product, with the three degrees
adding up to at most its exponent sum.
-/

noncomputable section
namespace GeoJoin
open Finset MvPolynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 160000

variable {P Q : Body}

namespace Lift

def term (P Q : Body) (F : Poly P) (G : Poly Q) (z : ℂ) (k : ℕ) : Poly (fuse P Q) :=
  rename (fun a => (some (.inl a) : (fuse P Q).A)) F *
  rename (fun b => (some (.inr b) : (fuse P Q).A)) G *
  (C z * X (none : (fuse P Q).A))^k

theorem term_degree (F : Poly P) (G : Poly Q) (z : ℂ) (k : ℕ) :
    (term P Q F G z k).totalDegree ≤ F.totalDegree + G.totalDegree + k := by
  unfold term
  refine (totalDegree_mul ..).trans (Nat.add_le_add ?_ ?_)
  · exact (totalDegree_mul ..).trans
      (Nat.add_le_add (totalDegree_rename_le ..) (totalDegree_rename_le ..))
  · refine (totalDegree_pow ..).trans ?_
    have h : (C z * X (none : (fuse P Q).A)).totalDegree ≤ 1 :=
      (totalDegree_mul ..).trans (by simp)
    simpa using Nat.mul_le_mul_left k h

theorem eval_term (F : Poly P) (G : Poly Q) (z : ℂ) (k : ℕ) (x : (fuse P Q).A → ℂ) :
    eval x (term P Q F G z k) =
      eval (fun i => x (some (.inl i))) F * eval (fun j => x (some (.inr j))) G *
        (z * x none)^k := by
  unfold term
  rw [map_mul, map_mul, map_pow, map_mul]
  erw [eval_C, eval_X, eval_rename, eval_rename]
  rfl

theorem read_term (F : Poly P) (G : Poly Q) (z : ℂ) (k t : ℕ) (a : Pt P) (b : Pt Q) :
    read (fuse P Q) (point P Q t a b) (term P Q F G z k) =
      read P a F * read Q b G * (z * (t:ℂ))^k := by
  unfold read
  rw [eval_term]
  simp [point]

def block (P : Body) (a : P.A → ℕ) (c : ℂ) : Poly P :=
  C c * ∏ i, (X i)^(a i)

theorem block_degree (P : Body) (a : P.A → ℕ) (c : ℂ) :
    (block P a c).totalDegree ≤ ∑ i, a i := by
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C, zero_add]
  exact (totalDegree_finset_prod ..).trans (by simp only [totalDegree_X_pow, le_refl])

/-- Split each exponent vector into its two restrictions and the height exponent. -/
theorem split_monomial (P Q : Body) (v : (fuse P Q).A →₀ ℕ) (c : ℂ) :
    ∃ (F : Poly P) (G : Poly Q) (k : ℕ),
      monomial v c = term P Q F G 1 k ∧
      F.totalDegree + G.totalDegree + k ≤ v.sum (fun _ i => i) := by
  let l : P.A → ℕ := fun i => v (some (.inl i))
  let r : Q.A → ℕ := fun j => v (some (.inr j))
  refine ⟨block P l c, block Q r 1, v none, ?_, ?_⟩
  · apply MvPolynomial.funext
    intro x
    rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    change c * (∏ i : Option (P.A ⊕ Q.A), x i ^ v i) = _
    rw [Fintype.prod_option, Fintype.prod_sum_type]
    rw [eval_term]
    simp only [block, map_mul, map_prod, map_pow, eval_C, eval_X, l, r]
    ring
  · rw [Finsupp.sum_fintype _ _ (by simp)]
    change _ ≤ ∑ i : Option (P.A ⊕ Q.A), v i
    rw [Fintype.sum_option, Fintype.sum_sum_type, add_comm (v none)]
    exact Nat.add_le_add_right (Nat.add_le_add (block_degree P l c) (block_degree Q r 1)) _

end Lift

/-- The homogeneous convolution, indexed by i+j+k=t. -/
def liftProbe (A : Code P) (B : Code Q) (t : ℕ) (y : A.D × B.D × ℂ) : Poly (fuse P Q) :=
  ∑ i ∈ range (t+1), ∑ j ∈ range (t-i+1),
    Lift.term P Q (A.probe i y.1) (B.probe j y.2.1) y.2.2 (t-i-j)

theorem lift_degree (A : Code P) (B : Code Q) (ha : Basis A) (hb : Basis B) :
    ∀ j y, (liftProbe A B j y).totalDegree ≤ j := by
  intro t y
  apply totalDegree_finsetSum_le
  intro i hi
  apply totalDegree_finsetSum_le
  intro j hj
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  refine (Lift.term_degree ..).trans ?_
  have h₁ := ha.degree i y.1
  have h₂ := hb.degree j y.2.1
  omega

end GeoJoin
