import CubeLift
import DiscreteRolle

noncomputable section
namespace Persist.Horizon.Audit.Cycle
open Polynomial
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000

abbrev Seq := ℕ → ℤ

def advance : Module.End ℤ Seq where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma translate (n : ℕ) (f : Seq) (i : ℕ) :
    (advance^n) f i = f (i+n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    change (advance^n) f (i+1) = _
    rw [ih]
    congr 1
    omega

lemma apply_step (e : ℕ) (f : Seq) :
    aeval advance (factor e) f = step (2^e) f := by
  rw [factor,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one]
  funext n
  rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  rfl

lemma apply_iter (l : List ℕ) (f : Seq) :
    aeval advance (charPoly l) f = iter 2 l f := by
  induction l generalizing f with
  | nil => simp [charPoly,iter]
  | cons e l ih =>
    have h : charPoly (e::l) = charPoly l * factor e := by simp [charPoly,mul_comm]
    rw [h,map_mul,Module.End.mul_apply,apply_step,ih]
    rfl

theorem period_eq {l : List ℕ} {s : ℕ} (r : ℕ) (hs : l.length ≤ 3^s)
    (f : Seq) (h : ∀ n, iter 2 l f n = 0) (i : ℕ) :
    f (i+period s r) ≡ f i [ZMOD 3^(r+1)] := by
  have h0 : aeval advance (charPoly l) f = 0 := by
    rw [apply_iter]
    exact funext h
  obtain ⟨a,b,hcov⟩ := clock_cover l hs r
  rw [mul_comm (charPoly l),show (3 : ℤ[X])^(r+1) = C ((3:ℤ)^(r+1)) by simp] at hcov
  have he := congrArg (aeval advance (R:=ℤ)) hcov
  rw [map_sub,map_pow,aeval_X,map_one,map_add,map_mul,map_mul,aeval_C,
    Algebra.algebraMap_eq_smul_one] at he
  have hz := congrArg (fun g : Module.End ℤ Seq => g f) he
  dsimp only at hz
  rw [LinearMap.sub_apply,LinearMap.add_apply,Module.End.mul_apply,h0,map_zero,
      zero_add,Module.End.mul_apply,LinearMap.smul_apply,Module.End.one_apply,
      Module.End.one_apply] at hz
  have hc := congrFun hz i
  rw [Pi.sub_apply,translate,Pi.smul_apply,smul_eq_mul] at hc
  exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨_,hc⟩)

end Persist.Horizon.Audit.Cycle
