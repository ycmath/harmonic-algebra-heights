import ConeFrame

/-! This predicate of abstract domains is invariant even under maps
which do not respect either grading or the chosen copy of the real field. -/
noncomputable section
namespace Persist.Horizon.Audit.Cone
namespace Cleared
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] {r : ℕ}
variable (e : A ≃+* B)

def ext : FractionRing A ≃+* FractionRing B := IsFractionRing.ringEquivOfRingEquiv e

omit [IsDomain A] [IsDomain B] in
lemma on_base (x : A) :
    ext e (algebraMap A (FractionRing A) x) = algebraMap B (FractionRing B) (e x) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap e x

lemma almost {u : FractionRing A} (h : IsAlmostIntegral A u) :
    IsAlmostIntegral B (ext e u) := by
  obtain ⟨x,hx,g⟩ := h
  refine ⟨e x,mem_nonZeroDivisors_iff_ne_zero.mpr
    ((map_ne_zero_iff _ e.injective).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hx)),?_⟩
  intro n
  obtain ⟨r,hr⟩ := g n
  rw [Algebra.smul_def] at hr
  refine ⟨e r,?_⟩
  rw [Algebra.smul_def,←on_base,←on_base,hr,map_mul,map_pow]

variable (F : Fin r → FractionRing A)

omit [IsDomain A] [IsDomain B] in
lemma maps {x : FractionRing A} (h : x ∈ Algebra.adjoin A (Set.range F)) :
    ext e x ∈ Algebra.adjoin B (Set.range ((ext e) ∘ F)) := by
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact Algebra.subset_adjoin ⟨i,rfl⟩
  | algebraMap a =>
    rw [on_base]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ ih jh =>
    rw [map_add]
    exact Subalgebra.add_mem _ ih jh
  | mul x y _ _ ih jh =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ ih jh

omit [IsDomain A] [IsDomain B] in
lemma onto {y : FractionRing B}
    (h : y ∈ Algebra.adjoin B (Set.range ((ext e) ∘ F))) :
    ∃ x ∈ Algebra.adjoin A (Set.range F), ext e x = y := by
  induction h using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    exact ⟨F i,Algebra.subset_adjoin ⟨i,rfl⟩,rfl⟩
  | algebraMap b =>
    exact ⟨_,Subalgebra.algebraMap_mem _ (e.symm b),by rw [on_base,e.apply_symm_apply]⟩
  | add x y _ _ ih jh =>
    obtain ⟨u,hu,rfl⟩ := ih
    obtain ⟨v,hv,rfl⟩ := jh
    exact ⟨_,Subalgebra.add_mem _ hu hv,map_add _ _ _⟩
  | mul x y _ _ ih jh =>
    obtain ⟨u,hu,rfl⟩ := ih
    obtain ⟨v,hv,rfl⟩ := jh
    exact ⟨_,Subalgebra.mul_mem _ hu hv,map_mul _ _ _⟩

include e
theorem transport (h : Cleared A r) : Cleared B r := by
  obtain ⟨U,hu,hn⟩ := h
  refine ⟨(ext e) ∘ U,fun i => almost e (hu i),?_⟩
  let S := Algebra.adjoin A (Set.range U)
  let R := Algebra.adjoin B (Set.range ((ext e) ∘ U))
  let ψ : S →+* R := (ext e).toRingHom.restrict S R (fun _ h => maps e U h)
  have sur : Function.Surjective ψ := by
    rintro ⟨y,hy⟩
    obtain ⟨x,hx,he⟩ := onto e U hy
    exact ⟨⟨_,hx⟩,Subtype.ext he⟩
  exact isNoetherianRing_of_surjective _ _ ψ sur

theorem equiv : Cleared A r ↔ Cleared B r :=
  ⟨transport e, transport e.symm⟩

end Cleared
end Persist.Horizon.Audit.Cone
