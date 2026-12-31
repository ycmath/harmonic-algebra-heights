import NoethPoly

/-! Each missing pure power comes from an almost integral fraction.
The same witness clears all powers of the fraction, including power zero. -/
noncomputable section
namespace Persist.Horizon.Audit.Cone.Frame
open MvPolynomial
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

variable {A : Type} [CommRing A] [IsDomain A] [Algebra ℝ A]
variable {ι : Type} [Fintype ι] {a r : ℕ} (p : Frame A ι a)

theorem missing_fraction (i : ι) (hi : i ∈ p.J) :
    ∃ x : FractionRing A, IsAlmostIntegral A x ∧
      p.enter x = inc ι ((X i : Ambient ι)^p.e i) := by
  obtain ⟨b,hb,all⟩ := p.clear i hi
  obtain ⟨c,hc⟩ := all 1
  rw [pow_one] at hc
  change p.φ c = _ at hc
  let x := algebraMap A (FractionRing A) c / algebraMap A (FractionRing A) b
  have hz : inc ι (p.φ b) ≠ 0 :=
    (map_ne_zero_iff (inc ι) (IsFractionRing.injective _ _)).mpr hb
  have he : p.enter x = inc ι ((X i : Ambient ι)^p.e i) := by
    unfold x
    rw [map_div₀,enter_base,enter_base,hc,map_mul,mul_comm,mul_div_cancel_right₀ _ hz]
  have hb' : b ≠ 0 := fun h => hb (h.symm ▸ map_zero p.φ)
  refine ⟨x,⟨b,mem_nonZeroDivisors_iff_ne_zero.mpr hb',?_⟩,he⟩
  intro m
  obtain ⟨y,hy⟩ := all m
  change p.φ y = _ at hy
  refine ⟨y,p.enter.injective ?_⟩
  rw [Algebra.smul_def,map_mul,map_pow,enter_base,enter_base,he,hy,map_mul,map_pow]

variable {F : Fin r → FractionRing A}

theorem noeth_of_contains (hF : ∀ i, IsAlmostIntegral A (F i))
    (g : ∀ i ∈ p.J, ∃ j, p.enter (F j) = inc ι ((X i : Ambient ι)^p.e i)) :
    IsNoetherianRing (generated F) := by
  let f := p.realize hF
  haveI : IsNoetherianRing f.range := by
    apply noetherian_from_powers f.range p.e p.pos
    intro i
    by_cases hi : i ∈ p.J
    · obtain ⟨j,hj⟩ := g i hi
      let b : generated F := ⟨F j,Algebra.subset_adjoin (Set.mem_range_self j)⟩
      refine ⟨b,IsFractionRing.injective (Ambient ι) (FractionRing (Ambient ι)) ?_⟩
      exact (p.realize_spec hF b).trans hj
    obtain ⟨b,hb⟩ := p.present i hi
    rw [←hb]
    exact p.in_image hF b
  have inj : Function.Injective f.rangeRestrict :=
    fun _ _ h => p.realize_injective hF (congrArg Subtype.val h)
  let e : generated F ≃+* f.range :=
    RingEquiv.ofBijective f.rangeRestrict ⟨inj,f.rangeRestrict_surjective⟩
  exact isNoetherianRing_of_ringEquiv _ e.symm

include p in
theorem enough (h : a ≤ r) : Cleared A r := by
  have hcard : Fintype.card (↥p.J) ≤ Fintype.card (Fin r) := by
    rw [Fintype.card_coe,p.count,Fintype.card_fin]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  choose Y hY he using fun i : ↥p.J => p.missing_fraction i.val i.property
  let F : Fin r → FractionRing A := Function.extend e Y (fun _ => 0)
  have agreed (i : ↥p.J) : F (e i) = Y i := e.injective.extend_apply Y (fun _ => 0) i
  have ok (j : Fin r) : IsAlmostIntegral A (F j) := by
    by_cases w : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := w
      rw [agreed]
      exact hY i
    rw [show F j=0 from Function.extend_apply' Y _ j w]
    exact (completeIntegralClosure A (FractionRing A)).zero_mem
  refine ⟨F,ok,p.noeth_of_contains ok ?_⟩
  intro i hi
  exact ⟨e ⟨i,hi⟩,by rw [agreed];exact he ⟨i,hi⟩⟩

end Persist.Horizon.Audit.Cone.Frame
