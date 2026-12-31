import UpJet
import UpMap
import UpPacket

/-! Universal support bounds for the graded jet signal. The inputs
are arbitrary words satisfying letterwise arithmetic conditions. -/
noncomputable section
namespace Persist.Horizon.Book
open PowerSeries Finset Support
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

theorem bottom {d M B n j : ℕ} {l : Word}
    (_hd : 0<d) (hm : 6≤M) (hb : 0<B) (h : Fits M B l)
    (_hn : 1≤n) (hj : j≤d/M) : (coeffSignal d n l).coeff j=0 := by
  have hx := (low_delta hm).times (low_word (by omega) hb h)
  have hv : ∀ k : ℕ, q^(d/M+1) ∣ cf (d*k) (deltaCore*word l) := by
    intro k
    by_cases ek : k=0
    · subst k
      simp [cf,coeff_zero_eq_constantCoeff,deltaCore]
    apply Polynomial.X_pow_dvd_iff.mpr
    intro r hr
    by_contra he
    have hg := hx (d*k) r he
    have hl : d ≤ d*k := Nat.le_mul_of_pos_right _ (by omega)
    have hu : M*r ≤ d :=
      (Nat.mul_le_mul_left M (Nat.le_of_lt_succ hr)).trans (Nat.mul_div_le ..)
    omega
  exact Polynomial.X_pow_dvd_iff.mp (signal_dvd d _ l hv n) j (Nat.lt_succ_of_le hj)

theorem top {d M B n j : ℕ} {l : Word}
    (_hd : 0<d) (hm : 6≤M) (hb : 0<B) (h : Fits M B l)
    (_hn : 1≤n) (hj : n*d+n*d/B<j) : (coeffSignal d n l).coeff j=0 := by
  have hw := high_word (by omega) hb h
  have he (s : Bool) : Bound (((B:ℤ)+1)*d) (-(B:ℤ)) 0 (jet (output d s l)) :=
    (((high_packet B s).times hw).extract d).jet_bound (output_zero ..)
  by_contra hne
  have e := ((he true).sub (he false)) n j hne
  have e' : B*j ≤ (B+1)*(n*d) := by
    rw [Nat.mul_comm n d,← Nat.mul_assoc]
    rw [neg_mul] at e
    exact_mod_cast (show (B:ℤ)*j ≤ ((B:ℤ)+1)*d*n by omega)
  have hsub : j-n*d ≤ n*d/B := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    rw [Nat.sub_mul,Nat.mul_comm j B,Nat.mul_comm (n*d) B]
    rw [Nat.add_mul,Nat.one_mul] at e'
    omega
  omega

theorem first_signal (d : ℕ) (l : Word) :
    coeffSignal d 1 l = cf d (deltaCore * word l) := by
  have h (F : PS) (hf : constantCoeff F=1) : cf 1 (jet F) = cf 1 F := by
    rw [jet_rec F hf]
    simp [cf,coeff_zero_eq_constantCoeff]
  rw [coeffSignal,signal,map_sub,h _ (output_zero ..),h _ (output_zero ..),output,output,
      extract_cf,extract_cf,Nat.mul_one,deltaCore,sub_mul,map_sub]

theorem base_top {d j : ℕ} (hj : d≤j) :
    (coeffSignal d 1 (List.replicate (d-8) (1,0))).coeff j=0 := by
  rw [first_signal]
  by_contra he
  have := strict_base (d-8) d j he
  omega

end Persist.Horizon.Book
