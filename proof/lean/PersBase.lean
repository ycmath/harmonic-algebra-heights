import JoinRealCast

/-! Shared polynomial and geometric conventions for persistent excess. -/
noncomputable section
namespace Persist
open GeoJoin Reeve Polynomial
open scoped Classical

def Models (P : Body) (E : GradedSeries) : Prop :=
  ∀ n L, (PowerSeries.coeff n E).coeff L = (realGrade P n L : ℤ)

def qe (q : ℂ) : Polynomial ℤ →+* ℂ := Polynomial.eval₂RingHom (Int.castRingHom ℂ) q

def ev (t q : ℂ) : BiPoly →+* ℂ := Polynomial.eval₂RingHom (qe q) t

@[simp] theorem qe_X (q : ℂ) : qe q X = q := by simp [qe]
@[simp] theorem ev_X (t q : ℂ) : ev t q X = t := by simp [ev]

@[simp] theorem ev_C (t q : ℂ) (A : Polynomial ℤ) : ev t q (C A) = qe q A := by
  simp [ev]

@[simp] theorem qe_C (q : ℂ) (a : ℤ) : qe q (C a) = a := by simp [qe]

def bn (a b : ℕ) : BiPoly := 1 - C (X^b) * X^a

@[simp] theorem ev_bn (t q : ℂ) (a b : ℕ) :
    ev t q (bn a b) = 1 - t^a*q^b := by
  simp [bn,mul_comm]

-- Terms of He (8), evaluated at the dilation variable u.

def fourG (v : ℂ) := 1+v+v^2+v^3

end Persist
