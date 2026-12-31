import UniformGroup

/-! The projected subgroup is exactly the obstruction to realizing a
whole finite unshifted menu. Its generators are existential. -/
noncomputable section
namespace Persist.Horizon.Audit.Uniform
open GeoJoin Harmonic Finset Growth CentralJoin PowerSeries
open Book Book.Paired Range
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

variable {n m d a b : ℕ} {P Q : Body} {z : ℤ} {p r : PS}

theorem built_of_rows (hn : 1 ≤ n) (fp : Reader.Family P) (fq : Reader.Family Q)
    (hp : Realizes P d a) (hq : Realizes Q d b) (hz : (a:ℤ)-b=z)
    (hs : Joint.Shared P Q) (h : RelativeRows n 0 P Q p) :
    Built Reader.membership n 0 z p := by
  have ht := force_zero hn hs h
  refine ⟨ht,P,Q,d,a,b,⟨hp,fp⟩,⟨hq,fq⟩,hz,hs.1,hs.2.2.2.2,?_⟩
  intro i _ hi
  have hk : constantCoeff (grades Q * targetSeries 0 p)=1 := by
    rw [map_mul,grades_unit,target_constant ht,one_mul]
  have e := jet_match (grades_unit P) hk h i hi
  rw [map_sub,e,jet_mul _ _ (grades_unit Q) (target_constant ht _),map_add]
  abel

theorem menu_iff (hn : 1 ≤ n) (hm : minimal n ≤ m) (s : Demands) :
    (∀ u∈s, Conforming n u.2 ∧ code n m u.2 ∈ lowGroup n m hn) ↔
      ∃ d₀, ∀ d≥d₀, Reader.Simultaneous n 0 d s := by
  constructor
  · intro h
    refine compile_menu ?_
    intro u hu
    have a := (low_iff hn hm u.1 u.2).mpr (h _ hu)
    exact ⟨a.valid,a.pair⟩
  rintro ⟨d₀,h⟩
  obtain ⟨Q,b,hq,rq,_,menu⟩ := h d₀ le_rfl
  intro u hu
  obtain ⟨P,a,hp,rp,_,hz,hs,hr⟩ := menu u hu
  exact (low_iff hn hm u.1 u.2).mp (built_of_rows hn hp hq rp rq hz hs hr)

/-- The finite generating set depends only on the observation height.
The obstruction request u.1 is absent from the criterion on the left. -/
theorem finite_classification (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : Finset (Table n (minimal n)), ∀ s : Demands,
      (∀ u∈s, Conforming n u.2 ∧
        code n (minimal n) u.2 ∈ Submodule.span ℤ (↑S : Set (Table n (minimal n)))) ↔
      ∃ d₀, ∀ d≥d₀, Reader.Simultaneous n 0 d s := by
  obtain ⟨S,hS⟩ := lowGroup_fg n (minimal n) hn
  refine ⟨S,?_⟩
  intro s
  rw [hS]
  exact menu_iff hn (le_refl (minimal n)) s

end Persist.Horizon.Audit.Uniform
