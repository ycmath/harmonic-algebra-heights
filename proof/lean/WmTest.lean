import WmReadback

noncomputable section
namespace Persist.Horizon.Book.Amplify
open GeoJoin Harmonic Finset Growth CentralJoin Range PowerSeries
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000

variable {n m d a b : ℕ} {P Q : Body} {p : PS}

def witness : PS := monomial 2 (q-1)

lemma wcf (i : ℕ) : cf i witness = if i=2 then q-1 else 0 := by
  rw [witness,cf,coeff_monomial]

theorem witness_admissible : Conforming 3 witness := by
  constructor
  · simp [wcf]
  constructor
  · simp [wcf]
  intro i hi
  interval_cases i <;> simp [wcf,q]

theorem witness_control (hq : Realizes Q d b) (h : RelativeRows 3 m P Q witness) :
    cf 3 witness = 0 ∧ row P 3-row Q 3=q^m*((q-1)*row Q 1) ∧ row P 3 ≠ row Q 3 := by
  have hn : row Q 1 ≠ 0 := by
    haveI := scene_finite Q 1
    haveI : Nonempty (Scene Q 1) := ⟨⟨0,(Joint.Trade.Threshold.from_realizes hq).zero⟩⟩
    intro hz
    have he := row_mass Q 1
    rw [hz,Polynomial.eval_zero] at he
    have := Nat.card_pos (α:=Scene Q 1)
    omega
  have hm : (q-1) ≠ 0 := by
    intro he
    have ht := congrArg (Polynomial.eval (0:ℤ)) he
    simp [q] at ht
  have he := RelativeSupport.displacement h 3 le_rfl
  rw [RelativeSupport.convolution] at he
  have hh : row P 3-row Q 3=q^m*((q-1)*row Q 1) := by
    simpa [Finset.sum_range_succ,wcf] using he
  refine ⟨by simp [wcf],hh,?_⟩
  rw [←sub_ne_zero, hh]
  exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (mul_ne_zero hm hn)

/-- A real one-coefficient request with zero shift of the obstruction.
    Despite [t^3]p=0, the third raw graded row cannot agree. -/
theorem relative_not_raw :
    ∃ m₀, ∀ m≥m₀, ∃ d₀, ∀ d≥d₀, ∃ (P Q:Body) (b:ℕ),
       Realizes P d b ∧ Realizes Q d b ∧ Joint.Shared P Q ∧
       RelativeRows 3 m P Q witness ∧ cf 3 witness=0 ∧ row P 3 ≠ row Q 3 := by
  have h : ∀ u ∈ ({(0,witness)} : Demands), Conforming 3 u.2 := by
    intro u hu
    rw [Finset.mem_singleton] at hu
    subst u
    exact witness_admissible
  obtain ⟨m₀,g⟩ := (finite_quotient 3 (by decide) _).mp h
  refine ⟨m₀,?_⟩
  intro m hm
  obtain ⟨d₀,w⟩ := g m hm
  refine ⟨d₀,?_⟩
  intro d hd
  obtain ⟨Q,b,hq,_,resp⟩ := w d hd
  obtain ⟨P,a,hp,_,he,hs,ht⟩ := resp (0,witness) (Finset.mem_singleton_self _)
  change (a:ℤ)-b=0 at he
  have hc := witness_control hq ht
  exact ⟨P,Q,b,by rwa [show b=a by omega],hq,hs,ht,hc.1,hc.2.2⟩

end Persist.Horizon.Book.Amplify
