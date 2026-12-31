import WgFinal
import WjMany

/-! Both directions use the same generated family. Each witness of
finite ambiguity has a unique answer from the longer, dimension-dependent
integer vector. -/
noncomputable section
namespace Persist.Horizon.Reader
open GeoJoin Harmonic Finset Growth CentralJoin
open Book
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000

/-- All integer evaluations above one give the same unique answer. -/
def Identified (P : Body) (d a : ℕ) : Prop :=
  ∀ x : ℤ, 1 < x → ∀ b : ℕ, Answers (readings P d x) x b ↔ b=a

theorem Family.identified {P : Body} {d a : ℕ} (p : Family P) (hp : Realizes P d a) :
    Identified P d a := by
  obtain ⟨u,r⟩ := p.at_dim hp.2.2.1
  have eq : u=a := (Exhibits.unique r.real.2.2.2.2.2.2.2 hp.2.2.2.2.2.2.2).1
  subst u
  intro x hx
  exact answer_iff r.fraction hx

theorem paired_quotient (n : ℕ) (hn : 1 ≤ n) (s : Demands) :
    (∀ u∈s, Conforming n u.2) ↔
      ∃ m₀, ∀ m≥m₀, ∃ d₀, ∀ d≥d₀, ∃ (Q : Body) (b : ℕ),
        Family Q ∧ Realizes Q d b ∧ 0 < b ∧ Identified Q d b ∧
        ∀ u∈s, ∃ (P : Body) (a : ℕ), Family P ∧ Realizes P d a ∧ 0 < a ∧
          Identified P d a ∧ (a:ℤ)-b=u.1 ∧ Joint.Shared P Q ∧ RelativeRows n m P Q u.2 := by
  rw [finite_quotient n hn s]
  constructor
  · rintro ⟨m₀,hs⟩
    refine ⟨m₀,?_⟩
    intro m hm
    obtain ⟨d₀,hd⟩ := hs m hm
    refine ⟨d₀,?_⟩
    intro d hi
    obtain ⟨Q,b,kq,hq,hb,g⟩ := hd d hi
    refine ⟨Q,b,kq,hq,hb,kq.identified hq,?_⟩
    intro u hu
    obtain ⟨P,a,kp,hp,ha,e⟩ := g u hu
    exact ⟨P,a,kp,hp,ha,kp.identified hp,e⟩
  rintro ⟨m₀,hs⟩
  refine ⟨m₀,?_⟩
  intro m hm
  obtain ⟨d₀,hd⟩ := hs m hm
  refine ⟨d₀,?_⟩
  intro d hi
  obtain ⟨Q,b,kq,hq,hb,_,g⟩ := hd d hi
  refine ⟨Q,b,kq,hq,hb,?_⟩
  intro u hu
  obtain ⟨P,a,kp,hp,ha,_,e⟩ := g u hu
  exact ⟨P,a,kp,hp,ha,e⟩

lemma height_bound {P Q : Body} {d a b h : ℕ}
    (p : Family P) (u : Family Q) (hp : Realizes P d a) (hu : Realizes Q d b)
    (he : Hidden.EqualTo P Q h) (hne : a ≠ b) : h+1 ≤ 2*d := by
  by_contra! ha
  have h₀ : ∀ i, i ≤ 2*d → sample P 2 i = sample Q 2 i := by
    intro i hi
    exact congrArg (Polynomial.eval (2:ℤ)) (he i (by omega))
  have h₁ := p.equal_amounts u hp.2.2.1 hu.2.2.1 (by decide : (1:ℤ)<2) h₀
    hp.2.2.2.2.2.2.2 hu.2.2.2.2.2.2.2
  exact hne h₁.1

/-- The same two objects exhibit a first discrepancy at h+1 and
are both identified by their own height-2d reading vectors. -/
theorem paired_horizon (h : ℕ) (hh : 1 ≤ h) :
    let j := Range.cap h
    ∃ (P Q : Body) (d a : ℕ), Family P ∧ Family Q ∧
      Realizes P d (a+1) ∧ Realizes Q d a ∧ 0 < a ∧
      Joint.Shared P Q ∧ Hidden.EqualTo P Q h ∧
      (∀ i r, 0 < i → i ≤ h → Module.finrank ℝ (old P i r)=Module.finrank ℝ (old Q i r)) ∧
      row P (h+1)-row Q (h+1) = move j ∧
      (∀ r, (Module.finrank ℝ (old P (h+1) r) : ℤ) - Module.finrank ℝ (old Q (h+1) r) =
        (if r=j+2 then (1:ℤ) else 0) - (if r=j+1 then (1:ℤ) else 0)) ∧
      h+1 ≤ 2*d ∧ Identified P d (a+1) ∧ Identified Q d a ∧
      (∀ i, i ≤ h → sample P 2 i = sample Q 2 i) ∧
      sample P 2 (h+1) - sample Q 2 (h+1) = 2^(j+1) := by
  obtain ⟨P,Q,d,a,p,u,hp,hu,hs,he,ho,hm,hr,ha⟩ := horizon h hh
  refine ⟨P,Q,d,a,p,u,hp,hu,ha,hs,he,ho,hm,hr,height_bound p u hp hu he (by omega),
    p.identified hp,u.identified hu,?_,?_⟩
  · intro i hi
    exact congrArg (Polynomial.eval (2:ℤ)) (he i hi)
  have eq := congrArg (Polynomial.eval (2:ℤ)) hm
  rw [Polynomial.eval_sub,move,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_one,show (2:ℤ)-1=1 by decide,
    mul_one] at eq
  exact eq

end Persist.Horizon.Reader
