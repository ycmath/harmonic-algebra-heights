import UoFront

/-! Bound the entire tail signal after a correction to the first row,
and realize a single tail coefficient one charge below capacity. -/
noncomputable section
namespace Persist.Horizon.Book
open PowerSeries Finset
set_option maxHeartbeats 2000000

private lemma second_band {d : ℕ} {F : PS}
    (h : ∀ u, u<d → ∀ i, (cf u (straight * F)).coeff i ≠ 0 →
      u+1+d/6 ≤ d+i ∧ i ≤ u) : TailBand d (second d F) := by
  intro j hj
  rw [second,Polynomial.finset_sum_coeff]
  apply sum_eq_zero
  intro u hu
  rw [mem_range] at hu
  rw [q,Polynomial.coeff_X_pow_mul']
  split
  · by_contra hc
    obtain ⟨h₁,h₂⟩ := h u hu _ hc
    omega
  rfl

theorem band_of_front {d n j : ℕ} {F : PS} (hn : n+3=d)
    (lo : d/6 ≤ j) (hi : j ≤ n) (h : Front F n j) : TailBand d (second d F) := by
  have hs : Front straight 0 0 :=
    ((front_p 1 (by decide)).pow_base 2).mul (front_p 6 (by decide))
  have hf := hs.mul h
  rw [zero_add,zero_add] at hf
  apply second_band
  intro u hu i hc
  have he := hf.2 u i (by omega) hc
  omega

theorem exact_of_front {d n j : ℕ} {F : PS} (hn : n+1=d) (h : Front F n j) :
    second d F = q^(d+j) := by
  have he := h.1.mul_left straight_zero
  rw [second,sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · rw [he.at_n,show 2*d-1-n=d by omega,pow_add]
  intro u hu hne
  rw [mem_range] at hu
  rw [he.below u (by omega),mul_zero]

private lemma basic_bounds {a b : ℤ} (n : ℕ) (h₁ : 0 ≤ a+b) (h₆ : 0 ≤ a*6+b) :
    Support.Bound a b 0 (straight * word (fill n)) := by
  have h1 : Support.Bound a b 0 (p 1) :=
    Support.bound_factor _ _ (by decide) (by simpa using h₁)
  have h6 : Support.Bound a b 0 (p 6) :=
    Support.bound_factor _ _ (by decide) (by simpa using h₆)
  rw [show word (fill n)=p 1 ^ n by simp [word,fill,sym]]
  exact ((h1.pow 2).times h6).times (h1.pow n)

theorem base_band (d : ℕ) (_hd : 12 ≤ d) :
    TailBand d (second d (word (fill (d-8)))) := by
  apply second_band
  intro u hu i hc
  have hl := basic_bounds (a:=-1) (b:=6) (d-8) (by decide) (by decide) u i hc
  have hh := basic_bounds (a:=1) (b:=-1) (d-8) (by decide) (by decide) u i hc
  omega

end Persist.Horizon.Book
