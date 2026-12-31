import WgFinal

/-! Arithmetic independent of geometry. Work in ℤ[X], not in a field.
    The coefficients of the recurrence are powers of 2, including 1. -/
noncomputable section
namespace Persist.Horizon.Audit.Cycle
open Polynomial
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000

def factor (e : ℕ) : ℤ[X] := X - C ((2 : ℤ)^e)
def charPoly (l : List ℕ) : ℤ[X] := (l.map factor).prod

def cover (P Y : ℤ[X]) (m : ℕ) : Prop :=
    ∃ A B : ℤ[X], Y = P*A + 3^m*B

lemma factor_cover (e : ℕ) : cover (factor e) (X^2-1) 1 := by
  have h : (3 : ℤ) ∣ ((2 : ℤ)^e)^2 - 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact dvd_trans (by decide : (3:ℤ) ∣ 2^2-1) (sub_one_dvd_pow_sub_one _ _)
  obtain ⟨c,hc⟩ := h
  refine ⟨X + C ((2:ℤ)^e),C c,?_⟩
  rw [factor, pow_one]
  have hh := congrArg (Polynomial.C (R:=ℤ)) hc
  rw [map_sub,map_pow,map_one,map_mul,map_ofNat] at hh
  linear_combination hh

lemma cover_mul {P Q Y Z : ℤ[X]} {m : ℕ} (hp : cover P Y m) (hq : cover Q Z m) :
    cover (P*Q) (Y*Z) m := by
  obtain ⟨a,b,rfl⟩ := hp
  obtain ⟨c,d,rfl⟩ := hq
  exact ⟨a*c,P*a*d+b*(Q*c+3^m*d),by ring⟩

theorem product_cover (l : List ℕ) :
    cover (charPoly l) ((X^2-1)^l.length) 1 := by
  induction l with
  | nil =>
    exact ⟨1,0,by simp [charPoly]⟩
  | cons e l ih =>
    rw [List.length_cons,pow_succ']
    exact cover_mul (factor_cover e) ih

lemma cover_length (l : List ℕ) (s : ℕ) (h : l.length ≤ 3^s) :
    cover (charPoly l) ((X^2-1)^(3^s)) 1 := by
  obtain ⟨a,b,he⟩ := product_cover l
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
  rw [hr,pow_add,he]
  exact ⟨a*(X^2-1)^r,b*(X^2-1)^r,by ring⟩
end Persist.Horizon.Audit.Cycle
