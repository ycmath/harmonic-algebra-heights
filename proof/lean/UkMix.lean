import UkSpace

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

section
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
lemma mix_map (l : List Switch) (f : Word → M) (φ : M → N)
    (e : ∀ u v, φ (u-v) = φ u - φ v) :
    φ (mix l f) = mix l (fun w => φ (f w)) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l h =>
    rw [mix, mix, h]
    simp only [e]

lemma mix_append (x y : List Switch) (f : Word → M) :
    mix (x++y) f = mix y (fun w => mix x (fun v => f (v++w))) := by
  induction x generalizing f with
  | nil => simp [mix]
  | cons a l h =>
    simp only [List.cons_append,mix,h,List.append_assoc]

lemma mix_all_zero (l : List Switch) : mix l (fun _ => (0:M))=0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa only [mix,sub_self] using ih

lemma mix_constant (x : List Switch) (hx : x≠[]) (c : M) :
    mix x (fun _ => c)=0 := by
  cases x with
  | nil => contradiction
  | cons a l => simp only [mix,sub_self,mix_all_zero]
end

def diffWord (a : Switch) := word a.1 - word a.2
def lowProduct (s : List Switch) := (s.map diffWord).prod

lemma mix_words (l : List Switch) (F : PS) :
    mix l (fun w => F * word w) = F * lowProduct l := by
  induction l generalizing F with
  | nil => simp [mix,lowProduct]
  | cons a s ih =>
    simp only [mix,word_append,←mul_assoc,←sub_mul,←mul_sub]
    rw [ih]
    simp [lowProduct,diffWord,mul_assoc]

lemma mix_measure (x : List Switch) (F : PS) (j : ℕ) :
    mix x (fun l => cf j (F*word l)) = cf j (F * lowProduct x) := by
  rw [←mix_words]
  exact (mix_map _ _ (cf j) (map_sub _)).symm

lemma mix_second (x : List Switch) (F : PS) (d : ℕ) :
    mix x (fun l => second d (F*word l)) = second d (F * lowProduct x) := by
  rw [←mix_words]
  refine (mix_map _ _ (second d) ?_).symm
  intro u v
  simp only [second,mul_sub,map_sub,sum_sub_distrib]

lemma mix_trace (x : List Switch) (f : Word → Trace) :
    mix x f = (mix x (fun w => (f w).1), mix x (fun w => (f w).2.1),
      mix x (fun w => (f w).2.2)) := by
  induction x generalizing f with
  | nil => rfl
  | cons a l ih => simp only [mix];exact ih _

end Persist.Horizon.Book
