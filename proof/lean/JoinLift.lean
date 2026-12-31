import JoinGeoBasic
import JoinLiftSample

/-!
# The leading degree on a free join

For a label (a,b,h), the heights run from cost(a) to cost(a)+h. All
sample points are legal at cost(a)+cost(b)+h. Among the terms of the
probe of order ord(a)+ord(b)+h, exactly one can survive the three tests.
-/
noncomputable section
namespace GeoJoin
open Finset
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 160000

variable {P Q : Body}

namespace Lift

variable {A : Code P} {B : Code Q} {a : A.I} {b : B.I} {s : Sample P} {t : Sample Q}

theorem kill_term (hs : Cert A a s) (ht : Cert B b t) (r : ℕ)
    (F : Poly P) (G : Poly Q) (z : ℂ) (k : ℕ)
    (h : F.totalDegree < A.ord a ∨ G.totalDegree < B.ord b ∨ k < r) :
    act (pair s t (A.cost a) r) (term P Q F G z k) = 0 := by
  rw [act_term]
  rcases h with h₁ | h₂ | h₃
  · simp [hs.low F h₁]
  · simp [ht.low G h₂]
  · simp [moment_eq _ _ _ h₃.le, h₃.ne']

theorem pair_low (hs : Cert A a s) (ht : Cert B b t) (r : ℕ)
    (H : Poly (fuse P Q)) (h : H.totalDegree < A.ord a + B.ord b + r) :
    act (pair s t (A.cost a) r) H = 0 := by
  rw [MvPolynomial.as_sum H, act_sum]
  apply sum_eq_zero
  intro v hv
  obtain ⟨F,G,k,he,hd⟩ := split_monomial P Q v (MvPolynomial.coeff v H)
  rw [he]
  have h' := hd.trans_lt ((MvPolynomial.le_totalDegree hv).trans_lt h)
  exact kill_term hs ht r F G 1 k (by omega)

theorem pair_top (ha : Basis A) (hb : Basis B) (hs : Cert A a s) (ht : Cert B b t)
    (r : ℕ) (y : A.D × B.D × ℂ) :
    act (pair s t (A.cost a) r) (liftProbe A B (A.ord a + B.ord b + r) y) =
      A.sym a y.1 * B.sym b y.2.1 * y.2.2^r := by
  rw [liftProbe, act_sum, sum_eq_single_of_mem (A.ord a) (by rw [mem_range]; omega)]
  · rw [act_sum, sum_eq_single_of_mem (B.ord b) (by rw [mem_range]; omega)]
    · rw [show A.ord a + B.ord b + r - A.ord a - B.ord b = r by omega,
        act_term, hs.top, ht.top, moment_eq _ r r le_rfl]
      simp
    · intro j hj hne
      have hj' := mem_range.mp hj
      have h₂ := hb.degree j y.2.1
      apply kill_term hs ht r
      omega
  · intro i hi hne
    rw [act_sum]
    apply sum_eq_zero
    intro j hj
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have h₁ := ha.degree i y.1
    have h₂ := hb.degree j y.2.1
    apply kill_term hs ht r
    omega

end Lift

end GeoJoin
