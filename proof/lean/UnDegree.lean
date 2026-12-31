import UnAct

/-! Finite-difference degree measured only in the chosen directions.
Low n means all n-fold differences vanish on series of constant term
one. No division by a factorial or interpolation in characteristic zero
is used. -/
noncomputable section
namespace Persist.Horizon.Book.Mixed
open PowerSeries
set_option maxHeartbeats 2200000

def Low (d r : ℕ) : ℕ → (PS → Pol) → Prop
  | 0, f => ∀ Y, constantCoeff Y=1 → f Y=0
  | n+1, f => ∀ a, 0<a → Low d r n (delta d r a f)

variable {d r : ℕ} {f g : PS → Pol} {i j n : ℕ}

lemma Low.of_zero (hd : 0<d) (h : ∀ Y, constantCoeff Y=1 → f Y=0) :
    Low d r n f := by
  induction n generalizing f with
  | zero => exact h
  | succ n ih =>
    rw [Low]
    intro a _
    refine ih (fun Y hy => ?_)
    rw [delta,h _ (by rw [map_mul,top_one hd,hy,mul_one]),
        h (bot d r a * Y) (by rw [map_mul,bot_one hd,hy,mul_one]),sub_zero]

lemma Low.apply (hd : 0<d) (hf : Low d r n f) (A : List ℕ)
    (ha : ∀ a ∈ A, 0<a) (hn : n≤A.length) (Y : PS) (hy : constantCoeff Y=1) :
    act d r A f Y=0 := by
  induction A generalizing n f with
  | nil =>
    have he : n=0 := Nat.eq_zero_of_le_zero hn
    subst n
    rw [Low] at hf
    exact hf Y hy
  | cons a A ih =>
    have hl (b : ℕ) (hb : b∈A) := ha b (List.mem_cons_of_mem _ hb)
    rw [act]
    cases n with
    | zero =>
      rw [Low] at hf
      have hs : Low d r 1 f := Low.of_zero hd hf
      rw [Low] at hs
      exact ih (hs a (ha a List.mem_cons_self)) hl (Nat.zero_le _)
    | succ n =>
      rw [Low] at hf
      exact ih (hf a (ha a List.mem_cons_self)) hl (Nat.le_of_succ_le_succ hn)

lemma Low.of_exact (h : ∀ A : List ℕ, (∀ a ∈ A, 0<a) → A.length=n →
    ∀ Y, constantCoeff Y=1 → act d r A f Y=0) : Low d r n f := by
  induction n generalizing f with
  | zero => exact h [] (by simp) rfl
  | succ n ih =>
    rw [Low]
    intro a ha
    refine ih (fun A hA he => ?_)
    exact h (a::A) (by simpa [ha] using hA) (by simp [he])

lemma Low.shift (hf : Low d r n f) (P : PS) (hp : constantCoeff P=1) :
    Low d r n (fun Y => f (P*Y)) := by
  induction n generalizing f with
  | zero =>
    rw [Low] at hf ⊢
    intro Y hy
    exact hf _ (by rw [map_mul,hp,hy,mul_one])
  | succ n ih =>
    rw [Low] at hf ⊢
    intro a ha
    have he : delta d r a (fun Y => f (P*Y)) = fun Y => delta d r a f (P*Y) := by
      funext Y
      dsimp only [delta]
      rw [mul_left_comm P (top d r a),mul_left_comm P (bot d r a)]
    rw [he]
    exact ih (hf a ha)

lemma Low.add (hf : Low d r n f) (hg : Low d r n g) :
    Low d r n (fun Y => f Y + g Y) := by
  induction n generalizing f g with
  | zero =>
    rw [Low] at hf hg ⊢
    intro Y hy
    rw [hf Y hy,hg Y hy,add_zero]
  | succ n ih =>
    rw [Low] at hf hg ⊢
    intro a ha
    have he : delta d r a (fun Y => f Y + g Y) =
        fun Y => delta d r a f Y + delta d r a g Y := by
      funext Y
      dsimp only [delta]
      ring
    rw [he]
    exact ih (hf a ha) (hg a ha)

lemma Low.sum (hd : 0<d) (S : Finset ℕ) (F : ℕ → PS → Pol)
    (h : ∀ i ∈ S, Low d r n (F i)) :
    Low d r n (fun Y => ∑ i ∈ S, F i Y) := by
  induction S using Finset.induction_on with
  | empty => exact Low.of_zero hd (by simp)
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Persist.Horizon.Book.Mixed
