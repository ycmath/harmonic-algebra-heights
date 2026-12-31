import UpDelta
import UpLetters

/-! The unsigned packets have an upper bound on grade per unit of
cost. In the difference, cancelling the slack gives the strict opposite
bound needed at low grades. -/
noncomputable section
namespace Persist.Horizon.Book.Support
open PowerSeries
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

variable {M B : ℕ} {l : Word}

lemma high_packet (B : ℕ) (s : Bool) :
    Bound ((B:ℤ)+1) (-(B:ℤ)) 0 (packet s) := by
  have h₀ : Bound ((B:ℤ)+1) (-(B:ℤ)) 0 (factor 1 0) :=
    bound_factor _ _ (by decide) (by norm_num;omega)
  have hp (a : ℕ) (ha : 0<a) : Bound ((B:ℤ)+1) (-(B:ℤ)) 0 (p a) := by
    have h : (B:ℤ) ≤ (B:ℤ)*a := by exact_mod_cast Nat.le_mul_of_pos_right B ha
    exact bound_factor _ _ ha (by rw [add_mul,one_mul];norm_num;omega)
  have h₁ := hp 1 (by decide)
  cases s
  · exact (((h₀.times (h₁.pow 2)).times (hp 2 (by decide))).times (hp 3 (by decide)))
  have h₂ : Bound ((B:ℤ)+1) (-(B:ℤ)) 0 (mono 2 1) :=
    bound_mono _ _ (by norm_num;omega)
  exact (h₀.times ((h₁.pow 2).times (hp 6 (by decide)))).times
    ((bound_one le_rfl).add (h₂.times h₁))

lemma shift_var : C (q-1) = mono 0 1-1 := by
  rw [map_sub,map_one,mono_eq,pow_zero,one_mul,pow_one]

lemma common_bound {a b : ℤ} (h : ∀ i : ℕ, 1 ≤ i → i ≤ 6 → 0 ≤ a*i+b) :
    Bound a b 0 common := by
  have hp (i : ℕ) (hi : 1 ≤ i) (hu : i≤6) : Bound a b 0 (p i) :=
    bound_factor _ _ hi (by simpa using h i hi hu)
  exact ((((hp 1 (by decide) (by decide)).pow 3).times
    (hp 2 (by decide) (by decide))).times (hp 3 (by decide) (by decide))).times
    (hp 6 (by decide) (by decide))

lemma low_delta (hm : 6≤M) : Bound (-1) M 1 deltaCore := by
  rw [delta_form,shift_var]
  have hvar : Bound (-1) M 0 (mono 0 1-1) :=
    (bound_mono _ _ (by norm_num)).sub (bound_one le_rfl)
  have hh : Bound (-1) M 1 headTerms := by
    unfold headTerms
    refine Bound.sub (Bound.add (Bound.add ?_ ?_) ?_) ?_
    all_goals (apply bound_mono; norm_num; omega)
  have hcom : Bound (-1) M 0 common := common_bound (by intros;omega)
  exact (hvar.mul hh).times hcom

lemma strict_delta : Bound 1 (-1) 1 deltaCore := by
  rw [delta_form,shift_var]
  have hvar : Bound 1 (-1) (-1) (mono 0 1-1) :=
    (bound_mono _ _ (by norm_num)).sub (bound_one (by decide))
  have hh : Bound 1 (-1) 2 headTerms := by
    unfold headTerms
    refine Bound.sub (Bound.add (Bound.add ?_ ?_) ?_) ?_
    all_goals (apply bound_mono; norm_num)
  have hcom : Bound 1 (-1) 0 common := common_bound (by intros;omega)
  exact (hvar.mul hh).times hcom

lemma strict_base (k : ℕ) : Bound 1 (-1) 1
    (deltaCore * word (List.replicate k (1,0))) := by
  apply strict_delta.times
  induction k with
  | zero => exact bound_one le_rfl
  | succ k ih =>
    rw [List.replicate_succ,word_cons]
    exact Bound.times (bound_factor 1 1 (by decide) (by norm_num)) ih

end Persist.Horizon.Book.Support
