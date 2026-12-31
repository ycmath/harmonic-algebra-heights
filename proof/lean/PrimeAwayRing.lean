import NoethPoly

/-! The saturation of the embedded ring by one distinguished element.
Every element of this intermediate algebra has its own clearing exponent.
We only need the first multiple of each pure power, not a simultaneous
multiplier for all its powers. -/
noncomputable section
namespace Persist.Horizon.Audit.Cone
open MvPolynomial
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 190000

namespace Away
variable {A R : Type} [CommRing A] [CommRing R]

theorem transfer (g : A →+* R) (hi : Function.Injective g) (z : A)
    (h : ∀ y : R, ∃ b m, g b = g z ^ m * y) [IsNoetherianRing R] :
    IsNoetherianRing (Localization.Away z) := by
  have inj : Function.Injective (Localization.awayMap g z) := by
    apply Localization.awayMap_injective_iff.mpr
    intro b hb
    have e : b=0 := hi (hb.trans (map_zero g).symm)
    exact ⟨0,by rw [e,mul_zero]⟩
  have surj : Function.Surjective (Localization.awayMap g z) :=
    Localization.awayMap_surjective_iff.mpr h
  let equiv := RingEquiv.ofBijective (Localization.awayMap g z) ⟨inj,surj⟩
  exact isNoetherianRing_of_ringEquiv _ equiv.symm

variable [Algebra ℝ A] [Algebra ℝ R]

def saturation (φ : A →ₐ[ℝ] R) (z : A) : Subalgebra ℝ R where
  carrier := {x | ∃ n : ℕ, φ z ^ n * x ∈ φ.range}
  zero_mem' := ⟨0,by rw [mul_zero]; exact φ.range.zero_mem⟩
  one_mem' := ⟨0,by rw [pow_zero,mul_one]; exact φ.range.one_mem⟩
  add_mem' := by
    rintro x y ⟨m,hm⟩ ⟨n,hn⟩
    have hz : φ z ∈ φ.range := ⟨z,rfl⟩
    refine ⟨m+n,?_⟩
    rw [mul_add,pow_add,mul_assoc,mul_assoc]
    apply φ.range.add_mem
    · rw [mul_left_comm]
      exact φ.range.mul_mem (φ.range.pow_mem hz n) hm
    exact φ.range.mul_mem (φ.range.pow_mem hz m) hn
  mul_mem' := by
    rintro x y ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨m+n,by rw [pow_add,mul_mul_mul_comm];exact φ.range.mul_mem hm hn⟩
  algebraMap_mem' c := ⟨0,by rw [pow_zero,one_mul];exact φ.range.algebraMap_mem c⟩

theorem noeth (φ : A →ₐ[ℝ] R) (hi : Function.Injective φ) (z : A)
    [IsNoetherianRing (saturation φ z)] :
    IsNoetherianRing (Localization.Away z) := by
  let S := saturation φ z
  have hs (b : A) : φ b ∈ S := ⟨0,by rw [pow_zero,one_mul];exact ⟨b,rfl⟩⟩
  let g : A →ₐ[ℝ] S := φ.codRestrict S hs
  have inj : Function.Injective g.toRingHom := fun _ _ h => hi (congrArg Subtype.val h)
  apply transfer g.toRingHom inj z
  intro y
  obtain ⟨m,hm⟩ := y.property
  obtain ⟨b,hb⟩ := (AlgHom.mem_range φ).mp hm
  exact ⟨b,m,Subtype.ext hb⟩

end Away

theorem noetherian_away {A ι : Type} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (φ : A →ₐ[ℝ] MvPolynomial ι ℝ) (hi : Function.Injective φ)
    (e : ι → ℕ) (hp : ∀ i, 0 < e i) (z : A)
    (shift : ∀ i, φ z * ((X i : MvPolynomial ι ℝ)^e i) ∈ φ.range) :
    IsNoetherianRing (Localization.Away z) := by
  letI : IsNoetherianRing (Away.saturation φ z) := Frame.noetherian_from_powers
    (Away.saturation φ z) e hp (fun i => ⟨1,by rw [pow_one];exact shift i⟩)
  exact Away.noeth φ hi z

end Persist.Horizon.Audit.Cone
