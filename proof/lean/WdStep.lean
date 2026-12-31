import WbFinal
import WcPaid

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin PowerSeries
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000

open Range
variable [ρ : Stretch]

structure RoomFor (h m : ℕ) : Prop where
  pos : 0 < m
  lower : m ≤ cap h
  upper : cap h ≤ 2*m

theorem residual {h m k z : ℕ} {p : PS} {t : Trace}
    (g : RoomFor h m) (hp : Conforming z p) (hc : Covered z m p)
    (hk : k+1≤z)
    (ht : t∈stage h (k-1))
    (hs : agrees k t (targetSeries m p)) :
    ∃ f : Pol, cf (k+1) t.2.2 - cf (k+1) (jet (targetSeries m p)) =
       ((k+1:ℕ):Pol)*f ∧ Allowed h k f := by
  obtain ⟨f,hf⟩ := hs.paid (target_constant hp m) ht
  have hn : 1≤k+1 := by omega
  obtain ⟨e,l,u⟩ := target_bounds g.pos hp hc hn hk
  have hm : 6 ≤ 3*A h (k-1) := by have := A_big h (k-1); omega
  have hv : lower h k < m := by
    have hpos : 0 < 3*A h (k-1) := by omega
    have hg := Nat.mul_le_mul_left m hm
    have h₂ := g.upper
    have h₁ := g.pos
    exact (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
  have hne : ((k+1:ℕ):ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero _)
  refine ⟨f,hf,?_,?_⟩
  · have h := congrArg (Polynomial.eval (1:ℤ)) hf
    rw [Polynomial.eval_sub,cells_vanishes ht,e,sub_zero,Polynomial.eval_mul,
      Polynomial.eval_natCast] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hne
  intro j hj
  have he := congrArg (fun z : Pol => z.coeff j) hf
  dsimp only at he
  rw [Polynomial.coeff_sub,Polynomial.coeff_natCast_mul] at he
  suffices ((k+1:ℕ):ℤ) * f.coeff j = 0 from (mul_eq_zero.mp this).resolve_left hne
  rw [←he]
  rcases hj with a|b
  · rw [cells_bottom (cap_pos _) hm (B_pos ..) ht hn a,l _ (a.trans_lt hv),sub_self]
  have hu : (k+1)*cap h ≤ upper h k := Nat.le_add_right _ _
  have hv' := Nat.mul_le_mul_left (k+1) g.lower
  rw [cells_top (cap_pos _) hm (B_pos ..) ht hn (show upper h k < j by omega),u j (by omega),sub_self]

end Persist.Horizon.Book
