import UkMix
import UnBlock

/-! Iterated differences in the normalized arms of the chosen switches.
A function unchanged by multiplication by a height-one denominator can
be evaluated without the original denominator of any arm. -/
noncomputable section
namespace Persist.Horizon.Book.Mixed
open PowerSeries
set_option maxHeartbeats 2000000

def delta (d r a : ℕ) (f : PS → Pol) (Y : PS) : Pol :=
  f (top d r a * Y) - f (bot d r a * Y)

def act (d r : ℕ) : List ℕ → (PS → Pol) → PS → Pol
  | [],f,Y => f Y
  | a::A,f,Y => act d r A (delta d r a f) Y

def inert (d : ℕ) (f : PS → Pol) : Prop :=
  ∀ i Y, constantCoeff Y=1 → f (Y * den d i) = f Y

variable {d r : ℕ} {f g : PS → Pol}

lemma inert.pow (hf : inert d f) (hd : 0<d) (i n : ℕ) (Y : PS)
    (hy : constantCoeff Y=1) : f (Y * den d i ^ n) = f Y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,←mul_assoc,hf i _ (by simp [hy,hd]),ih]

lemma inert.next (hf : inert d f) (hd : 0<d) (r a : ℕ) :
    inert d (delta d r a f) := by
  intro i Y hy
  unfold delta
  rw [←mul_assoc,←mul_assoc,hf i _ (by rw [map_mul,top_one hd,hy,mul_one]),
    hf i _ (by rw [map_mul,bot_one hd,hy,mul_one])]

lemma arm_eq (hd : 0<d) (r a : ℕ) (hf : inert d f) (Y : PS)
    (hy : constantCoeff Y=1) :
    f (word (high d r a).1 * Y) - f (word (high d r a).2 * Y)
      = delta d r a f Y := by
  rw [←hf.pow hd (d/a+1) r (word (high d r a).1*Y) (by simp [hy]),
      ←hf (d/(r*a)+1) (word (high d r a).2*Y) (by simp [hy]),
      mul_right_comm _ Y,word_top d r a hd,
      mul_right_comm (word (high d r a).2) Y,word_bot d r a hd]
  rfl

lemma normalize (hd : 0<d) (r : ℕ) (A : List ℕ) (hf : inert d f)
    (Y : PS) (hy : constantCoeff Y=1) :
    mix (A.map (high d r)) (fun w => f (word w * Y)) = act d r A f Y := by
  induction A generalizing f with
  | nil => simp [mix,act]
  | cons a A ih =>
    rw [List.map_cons,mix,act,←ih (hf.next hd r a)]
    congr 1
    funext w
    rw [word_append,word_append,mul_assoc,mul_assoc]
    exact arm_eq hd r a hf _ (by simp [hy])

lemma congr_act (hd : 0<d) (r : ℕ) (A : List ℕ) (Y : PS) (hy : constantCoeff Y=1)
    (he : ∀ Z, constantCoeff Z=1 → f Z=g Z) : act d r A f Y = act d r A g Y := by
  induction A generalizing f g with
  | nil => exact he Y hy
  | cons a A ih =>
    apply ih (f:=delta d r a f) (g:=delta d r a g)
    intro Z hz
    rw [delta,delta,he _ (by rw [map_mul,top_one hd,hz,mul_one]),
      he (bot d r a * Z) (by rw [map_mul,bot_one hd,hz,mul_one])]

lemma linear_act (d r : ℕ) (A : List ℕ) (Y : PS) (c : Pol) (f g : PS → Pol) :
    act d r A (fun Z => c*f Z - g Z) Y = c*act d r A f Y - act d r A g Y := by
  induction A generalizing f g with
  | nil => rfl
  | cons a A ih =>
    rw [act,act,act,←ih]
    congr 2
    funext Z
    unfold delta
    ring

lemma sub_act (d r : ℕ) (A : List ℕ) (Y : PS) (f g : PS → Pol) :
    act d r A (fun Z => f Z - g Z) Y = act d r A f Y - act d r A g Y := by
  simpa only [one_mul] using linear_act d r A Y 1 f g

lemma product_act (d r : ℕ) (A : List ℕ) (P Y : PS) (m : ℕ) :
    act d r A (fun Z => cf m (P * Z)) Y =
      cf m (P * (A.map (normDiff d r)).prod * Y) := by
  induction A generalizing P with
  | nil => simp [act]
  | cons a A ih =>
    have he : delta d r a (fun Z => cf m (P*Z)) =
        (fun Z => cf m (P * normDiff d r a * Z)) := by
      funext Z
      rw [delta,←map_sub,←difference,mul_sub,sub_mul,mul_assoc,mul_assoc P]
    rw [act,he,ih,List.map_cons,List.prod_cons,mul_assoc P]

end Persist.Horizon.Book.Mixed
