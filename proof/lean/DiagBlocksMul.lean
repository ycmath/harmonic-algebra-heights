import LowDiagonal

/-! On the cone of bidegrees j ≥ i the diagonal projection is
multiplicative. In particular the central two-level operator contributes
one linear factor, since its denominator has only the constant diagonal. -/
noncomputable section
namespace Persist.Horizon.Audit.Diagonal.Blocks
open GeoJoin Harmonic Growth CentralJoin Reader PowerSeries Book
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 230000

def slope (F : PS) : Prop := ∀ i, q^i ∣ cf i F
def extract (F : PS) : PowerSeries ℤ := PowerSeries.mk fun i => (cf i F).coeff i

lemma norm_slope (P : Body) [Nonempty P.V] : slope (Reader.norm P) := by
  rw [Reader.norm,bn_coe]
  exact Uniform.Kseries_dvd P

lemma norm_zero (P : Body) : cf 0 (Reader.norm P) = 1 := by
  rw [Reader.norm,bn_coe]
  exact Uniform.Kseries_zero P

variable {F G : PS}

lemma slope.mul (hf : slope F) (hg : slope G) : slope (F*G) := by
  intro i
  rw [cf,coeff_mul]
  refine Finset.dvd_sum ?_
  intro x hx
  have h := mul_dvd_mul (hf x.1) (hg x.2)
  rwa [←pow_add,Finset.mem_antidiagonal.mp hx] at h

lemma extract_mul (hf : slope F) (hg : slope G) :
    extract (F*G) = extract F * extract G := by
  apply PowerSeries.ext
  intro n
  rw [extract,extract,extract,coeff_mk,cf,coeff_mul,coeff_mul,Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨p,hp⟩ := hf x.1
  obtain ⟨r,hr⟩ := hg x.2
  rw [cf] at hp hr
  rw [coeff_mk,coeff_mk,hp,hr,mul_mul_mul_comm,←pow_add,Finset.mem_antidiagonal.mp hx]
  simp only [q,Polynomial.coeff_X_pow_mul',le_refl,if_true,Nat.sub_self]
  simp [Polynomial.coeff_mul]

lemma extract_one : extract 1 = 1 := by
  apply PowerSeries.ext
  intro i
  rw [extract,coeff_mk,cf,coeff_one,coeff_one]
  by_cases h : i=0 <;> simp [h]

lemma point : diag GeoJoin.pure = 1 := by
  obtain ⟨E,he,hc⟩ := pure_formula
  rw [mul_one,he.unique (actual_grades _)] at hc
  have h : Reader.norm GeoJoin.pure = 1 := by
    rw [Reader.norm,hc,Polynomial.coe_one]
  change extract (Reader.norm GeoJoin.pure) = _
  rw [h,extract_one]

lemma linear (c : Pol) (hc : q ∣ c) :
    slope (1 + C c * X) ∧
    extract (1 + C c * X) = 1 + C (c.coeff 1) * X := by
  constructor
  · intro i
    rw [map_add,cf,coeff_one,coeff_C_mul,coeff_X]
    by_cases h : i=0
    · simp [h]
    by_cases h1 : i=1
    · simpa [h1] using hc
    simp [h,h1]
  apply PowerSeries.ext
  intro i
  rw [extract,coeff_mk,map_add,cf,coeff_one,coeff_C_mul,coeff_X,
    map_add,coeff_one,coeff_C_mul,coeff_X]
  by_cases h : i=0
  · simp [h]
  by_cases h1 : i=1
  · simp [h1]
  simp [h,h1]

lemma extra :
    slope (bn 1 2 : PS) ∧ extract (bn 1 2 : PS) = 1 := by
  have he : (bn 1 2 : PS) = 1 + C (-(q^2)) * X := by
    rw [bn_coe,Reeve.binomialFactor,pow_one,map_neg,neg_mul,sub_eq_add_neg]
  rw [he]
  obtain ⟨h,k⟩ := linear (-(q^2)) (dvd_neg.mpr (dvd_pow_self _ (by decide)))
  refine ⟨h,?_⟩
  rw [k]
  simp [q,Polynomial.coeff_X_pow]

lemma segment :
    slope (Persist.plus 1 1 : PS) ∧ extract (Persist.plus 1 1 : PS) = 1+X := by
  have he : (Persist.plus 1 1 : PS) = 1 + C q * X := by
    rw [Persist.plus,pow_one,pow_one,Polynomial.coe_add,Polynomial.coe_one,Polynomial.coe_mul,
      Polynomial.coe_C,Polynomial.coe_X]
  rw [he]
  obtain ⟨h,k⟩ := linear q (dvd_refl _)
  exact ⟨h,by rw [k];simp [q]⟩

variable {P Q : Body}

lemma vertex (v : P.V) (hq : Quant Q) : diag (Vertex.S P Q v) = diag P * diag Q := by
  haveI := hq.simple.ne
  haveI : Nonempty P.V := ⟨v⟩
  change extract (Reader.norm _) = extract (Reader.norm _) * extract (Reader.norm _)
  rw [norm_vertex v hq,extract_mul (norm_slope P) (norm_slope Q)]

lemma double (hp : Quant P) (hq : Quant Q) :
    diag (D P Q) = (1+X)*(diag P * diag Q) := by
  haveI := hp.simple.ne
  haveI := hq.simple.ne
  haveI : Nonempty (D P Q).V := ⟨.inl hp.simple.ne.some⟩
  have e := congrArg extract (norm_D hp hq)
  rw [extract_mul extra.1 (norm_slope _),extract_mul segment.1
      ((norm_slope P).mul (norm_slope Q)),extract_mul (norm_slope P) (norm_slope Q),
      segment.2,extra.2,one_mul] at e
  exact e

end Persist.Horizon.Audit.Diagonal.Blocks
