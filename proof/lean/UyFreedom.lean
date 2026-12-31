import UwActual

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

open Range

/-- No denominators enter. One independent direction carries the
obstruction, all remaining directions choose a shape for the next row. -/
theorem independent {H h : ℕ} (hh : 1≤h) (hk : h≤H)
    (z : ℤ) {f : Pol} (hf : Allowed H h f) :
    ∃ t∈stage H h, t.1=z ∧ t.2.1=0 ∧ silent h t ∧
      cf (h+1) t.2.2 = ((h+1:ℕ):Pol)*f := by
  obtain ⟨x,hx,ex,xt,xs⟩ := through H h hk
  obtain ⟨y,hy,ey,yb,ys,ye⟩ := allowed_mem hh hk hf
  have hxs : silent h x := fun i hi ht => xs i hi (by omega)
  refine ⟨z • x+y,(stage H h).add_mem ((stage H h).smul_mem z hx) hy,?_,?_,
    (hxs.smul z).add ys,?_⟩
  · change z • x.1+y.1=z
    rw [ex,ey,zsmul_eq_mul,Int.cast_id,mul_one,add_zero]
  · change z • x.2.1+y.2.1=0
    rw [xt,smul_zero,yb.2 hh,add_zero]
  change cf (h+1) (z • x.2.2 + y.2.2)=_
  rw [map_add,map_zsmul,xs _ (by omega) le_rfl,smul_zero,ye,zero_add]

lemma cap_large (H : ℕ) : H ≤ cap H := by
  have hg : H ≤ K H := by unfold K;omega
  have ha : 6*K H ^1 ≤ cap H := by
    apply le_trans _ (min_le H)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (K_pos H) (by omega))
  rw [pow_one] at ha
  omega

lemma shift_allowed {H h : ℕ} (hh : 1≤h) (f : Pol)
    (he : f.eval 1=0) (hd : f.natDegree≤cap H) :
    Allowed H h (q^(cap H)*f) := by
  have ht := A_pos H (h-1)
  have hdlo : lower H h < cap H :=
    Nat.div_lt_self (cap_pos H) (by omega)
  constructor
  · simp [q,he]
  intro j hj
  rcases hj with a|b
  · exact Polynomial.X_pow_dvd_iff.mp (dvd_mul_right (q^(cap H)) f) j
      (lt_of_le_of_lt a hdlo)
  have h₂ := Nat.mul_le_mul_right (cap H) (show 2≤h+1 by omega)
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have hx : (q^cap H*f).natDegree ≤ (q^cap H).natDegree + f.natDegree := Polynomial.natDegree_mul_le
  rw [q,Polynomial.natDegree_X_pow] at hx
  have hu : (h+1)*cap H ≤ upper H h := Nat.le_add_right _ _
  unfold q
  omega

end Persist.Horizon.Book
