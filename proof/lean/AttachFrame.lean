import AttachMap

noncomputable section
namespace Persist.Horizon.Audit.Cone
open GeoJoin Harmonic MvPolynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

namespace Chart
variable {P : Body} {a : ℕ} (c : Chart P a)

def periodAt : Option P.A → ℕ
  | none => lengthD c.e
  | some i => c.e i

lemma z [Nonempty P.V] :
    (X none : Mult P.A)^lengthD c.e ∈ c.into.range := by
  apply c.into_range 1 0 1 (Harmonic.one_mem P 1)
  rw [map_pow,shear_z,map_one,one_mul,one_mul]

lemma ray (i : P.A) (hi : i ∉ c.J) :
    (X (some i) : Mult P.A)^c.e i ∈ c.into.range := by
  apply c.into_range 1 _ _ (c.present i hi)
  rw [map_pow,shear_i,mul_pow,←pow_mul,tick_mul,map_pow,rename_X,one_mul,mul_comm]

lemma delayed (i : P.A) (hi : i ∈ c.J) (m : ℕ) :
    X none ^ lengthD c.e * ((X (some i) : Mult P.A)^c.e i)^m ∈ c.into.range := by
  apply c.into_range (m+1) _ _ (c.shifts i hi m)
  rw [map_mul,map_pow,shear_z,map_pow,map_pow,shear_i,mul_pow,←pow_mul,tick_mul,
    mul_pow,map_pow,rename_X,pow_mul,add_mul,one_mul,pow_add,pow_mul' _ m]
  ring

def frame [Nonempty P.V] : Frame (algebra P) (Option P.A) a where
  φ := c.into
  inj := c.into_inj
  e := c.periodAt
  pos i := by
    cases i
    · exact goodD c.pos
    exact c.pos _
  J := bad c.J
  count := by rw [bad,Finset.card_image_of_injective _ (Option.some_injective _),c.count]
  present i hi := by
    cases i with
    | none => exact c.z
    | some i => exact c.ray i (fun h => hi ((in_bad i c.J).mpr h))
  clear i hi := by
    cases i with
    | none => exact False.elim (zero_good _ hi)
    | some i =>
      obtain ⟨y,hy⟩ := c.z
      change c.into y = X none ^ lengthD c.e at hy
      exact ⟨y,by rw [hy];exact pow_ne_zero _ (X_ne_zero _), fun m => by
        rw [hy]; exact c.delayed i ((in_bad i _).mp hi) m⟩
  collapse f := (all_lift c f).choose_spec.2

end Chart
end Persist.Horizon.Audit.Cone
