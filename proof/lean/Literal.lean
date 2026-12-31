import Geometry

noncomputable section
open GeoJoin Persist Persist.Horizon Persist.Horizon.Reader Persist.Horizon.Book
open Persist.CentralJoin Persist.Harmonic Reeve
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 260000
namespace RefereeAudit

/-- Expanded geometric and degree commitments, including nonzero numerators,
    and actual closed and relative-interior rows. -/
structure PaperBody (P : Body) (d a : ℕ) : Prop where
  family : PrintedFamily P
  dimension : dim P = d
  axes : Fintype.card P.A = d
  vertices : Fintype.card P.V = d+1
  ind : AffineIndependent ℝ (node P)
  full : affineSpan ℝ (Set.range (node P)) = ⊤
  decomposition : ∀ n x, inside P n x ↔
    ∃ f : Fin n → Pt P, (∀ i,inside P 1 (f i)) ∧ ∑ i,f i=x
  walls : ∀ i : P.V, ∃ f : Pt P →+ ℤ, f (P.mat i)<1 ∧ ∀ j, j≠i → f (P.mat j)=1
  centre : ∀ x, insideOpen P 1 x ↔ x=0
  closed : ∀ n j, (PowerSeries.coeff n (grades P)).coeff j =
    (rankJump P (inside P n) j : ℤ)
  interior_zero : PowerSeries.coeff 0 (Growth.series true P) = 0
  interior : ∀ n j, (PowerSeries.coeff (n+1) (Growth.series true P)).coeff j =
    (rankJump P (fun x => (fun k => (x k : ℝ)) ∈
      intrinsicInterior ℝ ((fun y => ((n+1 : ℕ) : ℝ) • y) ''
        convexHull ℝ (Set.range (node P)))) j : ℤ)
  interior_eq : Growth.series true P = PowerSeries.X * grades P
  closed_eq : Growth.series false P = grades P
  degree : ∀ s : Bool, ∃ A B : Polynomial (Polynomial ℤ), A ≠ 0 ∧ B ≠ 0 ∧
    (B : PowerSeries (Polynomial ℤ)) * Growth.series s P = (A : PowerSeries (Polynomial ℤ)) ∧
    (a:ℤ) = d + (((Growth.flip A).natDegree:ℤ) - (Growth.flip B).natDegree)

theorem unpack {P : Body} {d a : ℕ} (p : Family P) (r : Realizes P d a) :
    PaperBody P d a := by
  haveI : Nonempty P.V := r.1.ne
  have ea : dim P = Fintype.card P.A := r.1.ind.finrank_vectorSpan r.1.card
  have hd : Fintype.card P.A = d := ea.symm.trans r.2.2.1
  refine ⟨(same_family P).mpr p, r.2.2.1,hd,by rw [r.1.card,hd],r.1.ind,r.1.full,
    r.2.1,r.2.2.2.1,?_,Growth.actual P,Growth.open_zero P,Growth.open_coeff P,
    (Joint.Trade.Threshold.from_realizes r).open_series,Growth.closed P,?_⟩
  · exact fun x => (Layers.interior_center P r.1 1 (by decide) x).trans (r.2.2.2.2.1 x)
  intro s
  obtain ⟨u,v,h,k⟩ := r.2.2.2.2.2.2.2
  have both : ∃ g : Growth.RationalAt s P, Growth.amount s P g = a := by
    cases s
    · exact ⟨u,h⟩
    exact ⟨v,k⟩
  obtain ⟨g,e⟩ := both
  obtain ⟨A,B,clears⟩ := (show Growth.RationalSeries (Growth.series s P) from g)
  refine ⟨A,B,clears.num_ne (Growth.model s P).nz,clears.nz,clears.eq,?_⟩
  rw [Growth.amount_of g (Growth.model s P) clears,r.2.2.1] at e
  exact e.symm

/-- There is no cut in either grading of the generator control. -/
def data_equal (P Q : Body) : Prop :=
  (∀ i, Nat.card (Scene P i) = Nat.card (Scene Q i)) ∧
  (∃ f : Polynomial ℚ, ∀ i : ℕ,
    f.eval (i:ℚ)=(Nat.card (Scene P i):ℚ) ∧ f.eval (i:ℚ)=(Nat.card (Scene Q i):ℚ)) ∧
  (∀ i j, 0 < i →
    Module.finrank ℝ (↥(part P i j) ⧸ (Submodule.span ℝ (productsAt P i j)).submoduleOf (part P i j)) =
    Module.finrank ℝ (↥(part Q i j) ⧸ (Submodule.span ℝ (productsAt Q i j)).submoduleOf (part Q i j)))

abbrev Request := ℤ × Polynomial (Polynomial ℤ)

def liftReq (u : Request) : ℤ × PowerSeries (Polynomial ℤ) := (u.1, u.2)

def conditions (n : ℕ) (u : Request) :=
  u.2.coeff 0 = 0 ∧ u.2.coeff 1 = 0 ∧ ∀ i, i ≤ n → (u.2.coeff i).eval 1 = 0

def quotient (n m : ℕ) (P Q : Body) (u : Request) :=
  ∀ i, i ≤ n →
    PowerSeries.coeff i (grades P * PowerSeries.invOfUnit (grades Q) 1) =
      PowerSeries.coeff i (1 + PowerSeries.C ((Polynomial.X : Polynomial ℤ)^m) *
        (u.2 : PowerSeries (Polynomial ℤ)))

lemma exact_conditions (n : ℕ) (u : Request) :
    Conforming n (liftReq u).2 ↔ conditions n u := by
  simp only [conditions,Conforming,liftReq,cf,Polynomial.coeff_coe]

/-- The statement on finite lists of actual bivariate polynomials, with the
    true quotient, repeated requests, and the empty list allowed. Coefficients
    above n may be present and have no effect on the conclusion. -/
theorem finite_list (n : ℕ) (hn : 1 ≤ n) (us : List Request) :
    (∀ u ∈ us, conditions n u) ↔
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ (Q : Body) (b : ℕ),
      PaperBody Q d b ∧ 0 < b ∧ ∀ u ∈ us, ∃ (P : Body) (a : ℕ),
      PaperBody P d a ∧ 0 < a ∧ (a:ℤ)-b=u.1 ∧ data_equal P Q ∧ quotient n m P Q u := by
  constructor
  · intro ok
    let s : Demands := (us.map liftReq).toFinset
    have hc : ∀ v ∈ s, Conforming n v.2 := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      exact (exact_conditions n u).mpr (ok u hu)
    obtain ⟨m₀,h⟩ := (paired_quotient n hn s).mp hc
    refine ⟨m₀,?_⟩
    intro m hm
    obtain ⟨d₀,hd⟩ := h m hm
    refine ⟨d₀,?_⟩
    intro d hd'
    obtain ⟨Q,b,pq,rq,hb,_,each⟩ := hd d hd'
    refine ⟨Q,b,unpack pq rq,hb,?_⟩
    intro u hu
    have hv : liftReq u ∈ s := List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩)
    obtain ⟨P,a,pp,rp,ha,_,diff,eq,hr⟩ := each (liftReq u) hv
    exact ⟨P,a,unpack pp rp,ha,diff,⟨eq.1,eq.2.2.2.1,eq.2.2.2.2⟩,
      Amplify.checked_ratio.mp hr⟩
  rintro ⟨m,h⟩ u hu
  obtain ⟨d,k⟩ := h m le_rfl
  obtain ⟨Q,b,rq,_,each⟩ := k d le_rfl
  obtain ⟨P,a,rp,_,_,eq,hr⟩ := each u hu
  obtain ⟨_,hp⟩ := ((same_family P).mp rp.family).at_dim rp.dimension
  obtain ⟨_,hq⟩ := ((same_family Q).mp rq.family).at_dim rq.dimension
  exact (exact_conditions n u).mp
    (force_zero hn (Joint.shared hp.real hq.real eq.1 eq.2.2) (Amplify.checked_ratio.mpr hr))

end RefereeAudit
