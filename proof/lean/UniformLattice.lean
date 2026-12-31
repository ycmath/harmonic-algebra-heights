import UniformGrades

/-! The integral image is nonzero and not saturated in the ambient
logarithmic-derivative table lattice, for every n at least two.
This statement concerns this coordinate embedding, not saturation
inside the smaller group of all formal unit-series tables. -/
noncomputable section
namespace Persist.Horizon.Audit.Uniform
open GeoJoin Harmonic Finset Growth CentralJoin PowerSeries
open Book Book.Paired Range
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

variable {n m h j : ℕ} {p : PS}

lemma row_monomial {P Q : Body} {f : Pol} (he : Hidden.EqualTo P Q h)
    (hd : row P (h+1)-row Q (h+1)=f) :
    RelativeRows (h+1) 0 P Q (monomial (h+1) f) := by
  intro i hi
  rw [target_zero,mul_add,mul_one,map_add,RelativeSupport.convolution]
  have zero : (∑ k ∈ range i, cf k (monomial (h+1) f) * row Q (i-k)) = 0 := by
    refine sum_eq_zero ?_
    intro k hk
    have := mem_range.mp hk
    rw [cf,coeff_monomial,if_neg (by omega),zero_mul]
  rw [zero,zero_add,cf,coeff_monomial]
  split
  · rename_i eq
    rw [eq,←hd]
    change row P (h+1) = row Q (h+1)+(row P (h+1)-row Q (h+1))
    abel
  rw [add_zero]
  exact he i (by omega)

lemma last_jet {f : Pol} (hn : 0 < n) (i : ℕ) (hi : i≤n) :
    cf i (jet (targetSeries 0 (monomial n f))) =
      if i=n then (n:Pol)*f else 0 := by
  let F := targetSeries 0 (monomial n f)
  have hc : constantCoeff F = 1 := by
    rw [←coeff_zero_eq_constantCoeff]
    change cf 0 (targetSeries 0 (monomial n f)) = 1
    rw [target_coeff,cf,coeff_monomial,if_pos rfl,if_neg (by omega),mul_zero,add_zero]
  have hz : (∑ k ∈ range i, cf k (jet F) * cf (i-k) F) = 0 := by
    apply sum_eq_zero
    intro k hk
    have hl := mem_range.mp hk
    by_cases e : k=0
    · rw [e,cf,coeff_zero_eq_constantCoeff,jet_zero,zero_mul]
    unfold F
    rw [target_coeff,cf,coeff_monomial,if_neg (by omega),if_neg (by omega),mul_zero,zero_add,mul_zero]
  change cf i (jet F) = _
  rw [jet_rec _ hc,hz,sub_zero]
  unfold F
  rw [target_coeff,cf,coeff_monomial,pow_zero,one_mul]
  by_cases e : i=0
  · simp [e,show 0≠n by omega]
  rw [if_neg e,zero_add]
  split
  · rename_i h; rw [h]
  exact mul_zero _

/-- One raw adjacent pair of entries in the last row. -/
def lastTable (n m j : ℕ) : Table n m :=
  fun i k => if i.val=n then (move j).coeff k.val else 0

lemma lastTable_multiple (hh : 1≤h) (hj : band h h j) (m : ℕ) :
    ((h+1:ℕ):ℤ) • lastTable (h+1) m j ∈ lowGroup (h+1) m (by omega) := by
  obtain ⟨P,Q,d,a,fp,fq,hp,hq,hs,he,_,hd,_⟩ := Reader.adjacent h j hh hj
  have b := built_of_rows (by omega : 1≤h+1) fp fq hp hq
    (by omega : ((a+1:ℕ):ℤ)-a=1) hs (row_monomial he hd)
  refine ⟨_,_,b,?_⟩
  funext i k
  rw [code,last_jet (by omega) _ (Nat.le_of_lt_succ i.isLt),
    Pi.smul_apply,Pi.smul_apply,lastTable,zsmul_eq_mul]
  split
  · exact Polynomial.coeff_natCast_mul ..
  simp

lemma last_divisible {t : Table n m} (hn : 1≤n) (ht : t ∈ lowGroup n m hn)
    (hz : ∀ i : Fin (n+1), i.val < n → ∀ j, t i j=0) (k : Fin m) :
    (n:ℤ) ∣ t ⟨n,by omega⟩ k := by
  obtain ⟨_,p,b,rfl⟩ := ht
  let F := targetSeries 0 p
  have hsum : q^m ∣ ∑ i ∈ range n, cf i (jet F) * cf (n-i) F := by
    apply Finset.dvd_sum
    intro i hi
    have h := mem_range.mp hi
    apply dvd_mul_of_dvd_left
    apply Polynomial.X_pow_dvd_iff.mpr
    intro j hj
    exact hz ⟨i,by omega⟩ h ⟨j,hj⟩
  have e := Polynomial.X_pow_dvd_iff.mp hsum k.val k.isLt
  change (n:ℤ) ∣ (cf n (jet F)).coeff k.val
  rw [jet_rec _ (target_constant b.valid _),Polynomial.coeff_sub,e,sub_zero,
    Polynomial.coeff_natCast_mul]
  exact dvd_mul_right _ _

lemma larger (h : ℕ) : cap h + 2 < minimal (h+1) := by
  have hai := K_big h
  have h1 : K h ^ (4*h+9) < K (h+1) ^ (4*(h+1)+9) :=
    (Nat.pow_lt_pow_right (by omega : 1<K h) (by omega : 4*h+9 < 4*(h+1)+9)).trans_le
      (Nat.pow_le_pow_left (show K h ≤ K (h+1) by unfold K;omega) _)
  change minimal h * (0+1) + 2 < minimal (h+1)
  rw [zero_add,mul_one]
  unfold minimal
  omega

theorem not_saturated (h : ℕ) (hh : 1≤h) :
    ∃ t : Table (h+1) (minimal (h+1)),
      ((h+1:ℕ):ℤ) • t ∈ lowGroup (h+1) (minimal (h+1)) (by omega) ∧
      t ∉ lowGroup (h+1) (minimal (h+1)) (by omega) := by
  refine ⟨lastTable _ _ (cap h),lastTable_multiple hh (band_cap h h hh) _,?_⟩
  intro ht
  have e := last_divisible (by omega) ht
    (fun i hi k => by rw [lastTable,if_neg (ne_of_lt hi)]) ⟨cap h+2,larger h⟩
  change ((h+1:ℕ):ℤ) ∣ (if h+1=h+1 then (move (cap h)).coeff (cap h+2) else 0) at e
  rw [if_pos rfl,step_coeff,if_pos rfl,if_neg (by omega),sub_zero] at e
  have hq : h+1 ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using e)
  have := Nat.dvd_one.mp hq
  omega

end Persist.Horizon.Audit.Uniform
