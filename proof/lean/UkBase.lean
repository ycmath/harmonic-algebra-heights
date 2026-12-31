import UkAlphabet

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

theorem mono_mul (a b i j : ℕ) : mono a i * mono b j = mono (a+b) (i+j) := by
  simp only [mono,monomial_mul_monomial,pow_add]

theorem mono_zero (i j : ℕ) (hi : 0 < i) : constantCoeff (mono i j)=0 := by
  rw [←coeff_zero_eq_constantCoeff,mono,coeff_monomial,if_neg (ne_of_lt hi)]

@[simp] theorem den_zero (i j : ℕ) (hi : 0 < i) : constantCoeff (den i j)=1 := by
  rw [den,map_sub,map_one,mono_zero i j hi,sub_zero]

theorem den_factor (a j : ℕ) (ha : 0<a) : den a j * factor a j=1 :=
  PowerSeries.mul_invOfUnit _ 1 (den_zero a j ha)

theorem factor_den (a j : ℕ) (ha : 0<a) : factor a j * den a j=1 :=
  PowerSeries.invOfUnit_mul _ 1 (den_zero a j ha)

@[simp] theorem inv_zero (F : PS) : constantCoeff (inv F)=1 := by
  simp [inv]

@[simp] theorem factor_zero (a j : ℕ) : constantCoeff (factor a j)=1 := inv_zero _

@[simp] theorem p_zero (a : ℕ) : constantCoeff (p a)=1 := inv_zero _

@[simp] theorem step_zero (a b : ℕ) (hb : 0<b) : constantCoeff (step a b)=1 := by
  rw [step,map_mul,den_zero _ _ (by omega),factor_zero,one_mul]

@[simp] theorem attach_zero (a b : ℕ) (hb : 0<b) : constantCoeff (attach a b)=1 := by
  simp [attach,hb]

@[simp] theorem sym_zero (x : Letter) : constantCoeff (sym x)=1 := by
  unfold sym
  split
  · exact p_zero _
  · exact attach_zero _ _ (by omega)

@[simp] theorem word_zero (l : Word) : constantCoeff (word l)=1 := by
  induction l with
  | nil => simp [word]
  | cons x xs ih =>
    change constantCoeff (sym x * word xs)=1
    rw [map_mul,sym_zero,ih,mul_one]

@[simp] theorem straight_zero : constantCoeff straight=1 := by simp [straight]

@[simp] theorem packet_zero (s : Bool) : constantCoeff (packet s)=1 := by
  cases s <;> simp [packet,mono_zero 2 1 (by decide)]

theorem extract_cf (d : ℕ) (F : PS) (n : ℕ) :
    cf n (extractRows d F) = cf (d*n) F := coeff_mk _ _

@[simp] theorem extract_zero (d : ℕ) (F : PS) :
    constantCoeff (extractRows d F)=constantCoeff F := by
  rw [←coeff_zero_eq_constantCoeff,extractRows,coeff_mk,mul_zero]

@[simp] theorem output_zero (d : ℕ) (s : Bool) (l : Word) :
    constantCoeff (output d s l)=1 := by simp [output]

@[simp] theorem word_append (l m : Word) : word (l++m)=word l*word m := by
  simp [word]

@[simp] theorem word_cons (x : Letter) (l : Word) :
    word (x::l)=sym x*word l := rfl

@[simp] theorem word_nil : word []=1 := rfl

end Persist.Horizon.Book
