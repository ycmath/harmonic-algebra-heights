import PersRanks
import PersSections

/-! The even section in He, Theorem 2, equation (8), from the original
Reiner–Rhoades formula (62) and actual evaluation ranks. -/
noncomputable section
namespace Persist
open Reeve Polynomial
open scoped Classical
set_option maxHeartbeats 5500000

def plus (a b : ℕ) : BiPoly := 1 + C (X^b) * X^a

def cubeG (a b : ℕ) : BiPoly := plus a b * plus (2*a) (2*b)

@[simp] theorem ev_plus (t q : ℂ) (a b : ℕ) : ev t q (plus a b) = 1+t^a*q^b := by
  simp [plus,mul_comm]

@[simp] theorem ev_g (t q : ℂ) (a b : ℕ) : ev t q (cubeG a b) = fourG (t^a*q^b) := by
  simp only [cubeG,map_mul,ev_plus,fourG]
  rw [Nat.mul_comm 2 a,Nat.mul_comm 2 b,pow_mul,pow_mul]
  ring

end Persist
