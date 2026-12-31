import JoinLiftProbe

/-!
# A product of two finite tests and the coefficient functional in height

The coefficient functional is exact on powers through the chosen order.
No assertion on higher powers is needed.
-/

noncomputable section
namespace GeoJoin.Lift
open Finset Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 160000

variable {P Q : Body}

def nodeAt (b h : ℕ) (k : Fin (h+1)) : ℂ := ((b + k.val : ℕ) : ℂ)

def weight (b h : ℕ) (k : Fin (h+1)) : ℂ :=
  (Lagrange.basis univ (nodeAt b h) k).coeff h

def moment (b h m : ℕ) : ℂ := ∑ k : Fin (h+1), weight b h k * (nodeAt b h k)^m

theorem moment_eq (b h m : ℕ) (hm : m ≤ h) :
    moment b h m = if h = m then 1 else 0 := by
  have inj : Function.Injective (nodeAt b h) := by
    intro a c he
    apply Fin.ext
    exact Nat.add_left_cancel (Nat.cast_inj.mp he)
  have hdeg : ((X : ℂ[X])^m).degree < (univ : Finset (Fin (h+1))).card := by
    rw [degree_X_pow, card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hm
  have hi := Lagrange.eq_interpolate inj.injOn hdeg
  have hc := congrArg (fun p : ℂ[X] => p.coeff h) hi
  simpa only [moment, weight, Lagrange.interpolate_apply, finset_sum_coeff,
    coeff_C_mul, eval_pow, eval_X, coeff_X_pow, mul_comm (_:ℂ)] using hc.symm

structure Sample (P : Body) where
  I : Type
  [fi : Fintype I]
  pt : I → Pt P
  wt : I → ℂ

attribute [instance] Sample.fi

def act (s : Sample P) (F : Poly P) := ∑ i, s.wt i * read P (s.pt i) F

theorem act_sum (s : Sample P) {ι : Type} (u : Finset ι) (f : ι → Poly P) :
    act s (∑ i ∈ u, f i) = ∑ i ∈ u, act s (f i) := by
  simp only [act, read, map_sum, mul_sum]
  rw [sum_comm]

def pair (s : Sample P) (t : Sample Q) (b h : ℕ) : Sample (fuse P Q) where
  I := s.I × t.I × Fin (h+1)
  pt i := point P Q (b+i.2.2.val) (s.pt i.1) (t.pt i.2.1)
  wt i := s.wt i.1 * t.wt i.2.1 * weight b h i.2.2

theorem act_term (s : Sample P) (t : Sample Q) (b h : ℕ)
    (F : Poly P) (G : Poly Q) (z : ℂ) (k : ℕ) :
    act (pair s t b h) (term P Q F G z k) =
      act s F * act t G * z^k * moment b h k := by
  simp only [act, pair, Fintype.sum_prod_type, read_term, moment, nodeAt]
  rw [Finset.sum_mul_sum, sum_mul, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [sum_mul, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  rw [mul_pow]
  ring

/-- A finite test packaged with its original three conditions. -/
structure Cert (A : Code P) (a : A.I) (s : Sample P) : Prop where
  inside : ∀ i, GeoJoin.inside P (A.cost a) (s.pt i)
  low : ∀ F : Poly P, F.totalDegree < A.ord a → act s F = 0
  top : ∀ x, act s (A.probe (A.ord a) x) = A.sym a x

theorem cert_iff (A : Code P) (a : A.I) : Test A a ↔ ∃ s : Sample P, Cert A a s := by
  constructor
  · rintro ⟨I,hI,pt,wt,hi,hl,ht⟩
    exact ⟨@Sample.mk P I hI pt wt,hi,hl,ht⟩
  · rintro ⟨s,hs⟩
    exact ⟨s.I,s.fi,s.pt,s.wt,hs.inside,hs.low,hs.top⟩

end GeoJoin.Lift
