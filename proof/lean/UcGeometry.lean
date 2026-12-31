import UcWalls

noncomputable section
namespace Persist.Horizon.Geometry
open GeoJoin Finset CentralJoin
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 230000

variable (t : Data) (s : Bool)

def frame (t : Data) (s : Bool) : Twelve.Geometry.Dual.Frame (body t s) where
  ne := ⟨none⟩
  card := by simp [Vert]
  f := support t s
  low := by
    intro i
    change Vert t at i
    change support t s i (raw t s i - centre t s) < 1
    rw [map_sub]
    cases i with
    | none =>
      have h := L_pos
      rw [raw,map_zero,upper_centre]
      cases s <;> simp only [cap,if_true,Bool.false_eq_true,if_false] <;> omega
    | some i =>
      rw [lower_tip,if_pos rfl,lower_centre]
      have := depth_pos t s i
      omega
  on := by
    intro i j h
    change Vert t at i j
    change support t s i (raw t s j - centre t s) = 1
    rw [map_sub]
    rcases i with _|i <;> rcases j with _|j
    · exact (h rfl).elim
    · rw [upper_tip,upper_centre];omega
    · rw [raw,map_zero,lower_centre];norm_num
    rw [lower_tip,if_neg (fun e => h (congrArg some e.symm)),lower_centre]
    norm_num

theorem simple (t : Data) (s : Bool) : Simple (body t s) := (frame t s).simple
theorem walls (t : Data) (s : Bool) : UnitWalls (body t s) := (frame t s).walls

theorem dimension (t : Data) (s : Bool) : dim (body t s) = 4+t.k+t.l := by
  rw [dim,(simple t s).ind.finrank_vectorSpan (simple t s).card]
  simp [Ax,Reg,Rest,Lane,Slots]
  omega

lemma closed (n : ℕ) (p : Ax t → ℤ) :
    inside (body t s) n (p - n • centre t s) ↔
      wall t s none p ≤ cap s*n ∧ ∀ i,wall t s (some i) p ≤ 0 := by
  rw [(frame t s).inside_iff]
  have h₀ : (frame t s).f none (p - n • centre t s) ≤ n ↔ wall t s none p ≤ cap s*n := by
    change support t s none _ ≤ _ ↔ _
    rw [map_sub,map_nsmul,upper_centre,nsmul_eq_mul,mul_sub,mul_one,mul_comm _ (cap s)]
    change wall t s none p - _ ≤ _ ↔ _
    omega
  have h₁ (i : Ax t) : (frame t s).f (some i) (p - n • centre t s) ≤ n ↔
      wall t s (some i) p ≤ 0 := by
    change support t s (some i) _ ≤ _ ↔ _
    rw [map_sub,map_nsmul,lower_centre,nsmul_eq_mul,mul_neg,mul_one]
    change wall t s (some i) p - _ ≤ _ ↔ _
    omega
  exact Option.forall.trans (and_congr h₀ (forall_congr' h₁))

theorem geometry (t : Data) (s : Bool) (n : ℕ) (x y z u : ℤ)
    (v : Lane t → ℤ) (h : Slots t → ℤ) :
    inside (body t s) n (pack x y z u v h - n • centre t s) ↔ fits t s n x y z u v h := by
  rw [closed]
  have e : (∀ i : Ax t,wall t s (some i) (pack x y z u v h) ≤ 0) ↔
      0 ≤ x ∧ 0 ≤ u ∧ (∀ i, 0 ≤ v i) ∧
      (∀ j, ((t.q (t.p j):ℤ)-1)*v (t.p j) ≤ (t.q (t.p j):ℤ)*h j) ∧
      (if s then 0≤3*y+x ∧ 0≤3*z+x else 0≤y ∧ 0≤z) := by
    constructor
    · intro ha
      have h₁ := ha ix
      have h₂ := ha iy
      have h₃ := ha iz
      have h₄ := ha iu
      refine ⟨neg_nonpos.mp h₁,neg_nonpos.mp h₄,fun i => neg_nonpos.mp (ha (iv i)),
        fun j => sub_nonpos.mp (ha (ih j)),?_⟩
      cases s <;> exact ⟨neg_nonpos.mp h₂,neg_nonpos.mp h₃⟩
    rintro ⟨h₁,h₂,h₃,h₄,h₅⟩ (_|(_|(_|(_|i|j))))
    · exact neg_nonpos.mpr h₁
    · cases s <;> simp only [Bool.false_eq_true,if_false,if_true] at h₅ <;> exact neg_nonpos.mpr h₅.1
    · cases s <;> simp only [Bool.false_eq_true,if_false,if_true] at h₅ <;> exact neg_nonpos.mpr h₅.2
    · exact neg_nonpos.mpr h₂
    · exact neg_nonpos.mpr (h₃ i)
    exact sub_nonpos.mpr (h₄ j)
  rw [e,fits,wall,lanes_pack,slots_pack]
  cases s <;> simp only [pack,cap,Bool.false_eq_true,if_false,if_true,mul_assoc] <;>
    constructor
  all_goals
    first
    | (rintro ⟨ho,hx,hu,hv,hh,h₁,h₂⟩;exact ⟨hx,hu,hv,hh,h₁,h₂,ho⟩)
    | (rintro ⟨hx,hu,hv,hh,h₁,h₂,ho⟩;exact ⟨ho,hx,hu,hv,hh,h₁,h₂⟩)

end Persist.Horizon.Geometry
