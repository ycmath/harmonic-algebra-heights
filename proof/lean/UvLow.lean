import UvBuild

/-! Each bundle at charge 2B has two grades exactly one apart.
Distribute the requested number of splits between the two families
of bundles and fill the remaining charge with unit switches. -/
noncomputable section
namespace Persist.Horizon.Book.Assembly
set_option maxHeartbeats 2200000

variable [sc : Scale] {M B a b c : ℕ}

lemma low_can (ha : chain a) (hb : chain b) (hl : chain L)
    (hab : a ∣ b) (ham : a ≤ M) (hB : 3 ≤ B) (hbb : B ≤ b) (hbl : b+2 < L)
    (hc : a ≤ c) : Can M B b (b/a+1) c := by
  have hp := (sc.admissible a ha).1
  have he := (sc.admissible a ha).2.1
  refine Can.single (u:=low L a b) ?_ (front_low _ _ _ hp (by omega) hbl) ?_
  · exact ⟨single_ready (ready_attach a b ha hb hab ham hbb),
      single_ready (ready_attach a L ha hl he ham (by omega)),rfl⟩
  simpa only [chargeSwitch,low,price_cons,price_nil,add_zero] using hc

lemma groups {u : ℕ} (ha : chain a) (hb : chain B) (h2b : chain (2*B)) (hl : chain L)
    (hab : a ∣ B) (hau : a ≤ u) (hB : 3 ≤ B) (hbl : 2*B+2 < L)
    (r s : ℕ) (hs : s ≤ r) :
    Can (3*u) B (r*(2*B)) (r*(2*B/a+1)+s) (r*(2*u)) := by
  have lo := low_can ha h2b hl (dvd_trans hab (dvd_mul_left _ _))
    (show a ≤ 3*u by omega) hB (by omega) hbl (show a ≤ 2*u by omega)
  have half := low_can ha hb hl hab (show a ≤ 3*u by omega)
    hB le_rfl (by omega) hau
  have hi : Can (3*u) B (2*B) (2*B/a+1+1) (2*u) := by
    have he := half.add half
    rw [Nat.mul_div_assoc 2 hab]
    rw [show B+B=2*B by omega,show u+u=2*u by omega,
      show B/a+1+(B/a+1)=2*(B/a)+1+1 by omega] at he
    exact he
  exact lo.mix_levels hi r s hs

lemma lows {u : ℕ} (hu : chain u) (hb : chain B) (h2b : chain (2*B)) (hl : chain L)
    (hub : u ∣ B) (hB : 3 ≤ B) (hbl : 2*B+2 < L)
    (N s v r : ℕ) (hs : s ≤ N) (hv : v ≤ N) :
    Can (3*u) B (2*B*N+r) (s*(2*B+1)+(N-s)*(2*B/u+1)+v+r) (2*N*u+r) := by
  have hp := (sc.admissible u hu).1
  have first := groups one_chain hb h2b hl (one_dvd _) hp hB hbl s (min v s) (min_le_right ..)
  rw [Nat.div_one] at first
  have other := groups hu hb h2b hl hub le_rfl hB hbl (N-s) (v-min v s) (by omega)
  have rem := (penny_can (show 1 ≤ 3*u by omega) (show B ≤ L by omega) hl).copies r
  have he := (first.add other).add rem
  rw [mul_one,←add_mul,←add_mul,Nat.add_sub_of_le hs,
    mul_comm N (2*B),show N*(2*u)=2*N*u by ring,
    show s*(2*B+1)+min v s + ((N-s)*(2*B/u+1)+(v-min v s)) =
      s*(2*B+1)+(N-s)*(2*B/u+1)+v by omega] at he
  exact he

end Persist.Horizon.Book.Assembly
