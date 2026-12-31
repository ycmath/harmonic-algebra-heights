import CubeBase

noncomputable section
namespace Persist.Horizon.Audit.Cycle
open Polynomial
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000

lemma freshman (s : ℕ) :
    ∃ c : ℤ[X], X^(2*3^s) - 1 = (X^2-1)^(3^s) + 3*c := by
  induction s with
  | zero => exact ⟨0,by simp⟩
  | succ s ih =>
    obtain ⟨c,hc⟩ := ih
    let u : ℤ[X] := X^(2*3^s)
    let v : ℤ[X] := (X^2-1)^(3^s)
    refine ⟨u*(u-1)+c*((u-1)^2+(u-1)*v+v^2),?_⟩
    rw [pow_succ,← Nat.mul_assoc,pow_mul,pow_mul (X^2-1 : ℤ[X])]
    change u^3-1 = v^3+_
    change u-1 = v+3*c at hc
    linear_combination ((u-1)^2+(u-1)*v+v^2) * hc

lemma lift {P : ℤ[X]} {n m : ℕ} (h : cover P (X^n-1) (m+1)) :
    cover P (X^(n*3)-1) (m+1+1) := by
  obtain ⟨a,b,ha⟩ := h
  let y : ℤ[X] := X^n
  let z : ℤ[X] := 1+3^(m+1)*b
  refine ⟨a*(y^2+y*z+z^2), b*(1+3^(m+1)*b+(3^m*b)*(3^(m+1)*b)), ?_⟩
  rw [pow_mul]
  change y-1 = P*a+3^(m+1)*b at ha
  change y^3-1 = P*_+_*_
  unfold z
  linear_combination (y^2+y*(1+3^(m+1)*b)+(1+3^(m+1)*b)^2)*ha

def period (s r : ℕ) := 2 * 3^s * 3^r

theorem clock_cover (l : List ℕ) {s : ℕ} (hs : l.length ≤ 3^s) (r : ℕ) :
    cover (charPoly l) (X^(period s r)-1) (r+1) := by
  induction r with
  | zero =>
    obtain ⟨a,b,he⟩ := cover_length l s hs
    obtain ⟨c,hc⟩ := freshman s
    refine ⟨a,b+c,?_⟩
    rw [period,pow_zero,mul_one,hc,he]
    ring
  | succ r ih =>
    rw [period,pow_succ 3 r,← Nat.mul_assoc]
    exact lift ih
end Persist.Horizon.Audit.Cycle
