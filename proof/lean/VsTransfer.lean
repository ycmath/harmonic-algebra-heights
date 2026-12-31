import VsGenerators

/-! The complete transfer at an arbitrary listed vertex. Only Q has to
have integral radial thresholds. Neither an origin condition on P nor
a comparison of a finite set of rows is used. -/
noncomputable section
namespace Persist.Vertex
open GeoJoin Harmonic Growth Growth.Parity Finset
open Reeve (GradedSeries)
open CentralJoin (Quant)
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

variable {P Q R T : Body} {a b c d : ℕ}

lemma zero_count (P : Body) [Nonempty P.V] (n : ℕ) (hn : 0<n) :
    genCount P n 0 = if n=1 then 1 else 0 := by
  split
  · next e =>
    subst n
    rw [Profile.unit_height,rankJump,Collision.ClosedGrid.rank _ 1 0 (by decide)]
    simp
  exact Collision.low_zero _ _ _ (by omega) (by decide)

theorem generator_law (v : P.V) (q : Quant Q) (n j : ℕ) (hn : 0<n) :
    (genCount (S P Q v) n j:ℤ) =
      genCount P n j + (genCount Q n j:ℤ) - if n=1 ∧ j=0 then 1 else 0 := by
  haveI : Nonempty P.V := ⟨v⟩
  haveI := q.simple.ne
  haveI : Nonempty (S P Q v).V := ⟨Sum.inr q.simple.ne.some⟩
  by_cases hj : j=0
  · subst j
    rw [zero_count _ n hn,zero_count _ n hn,zero_count _ n hn]
    split_ifs <;> omega
  rw [positive v q n j (by omega),Nat.cast_add,if_neg (by simp [hj]),sub_zero]

theorem same (v : P.V) (w : R.V) (q : Quant Q) (t : Quant T)
    (h₁ : ∀ n j,0<n → genCount P n j = genCount R n j)
    (h₂ : ∀ n j,0<n → genCount Q n j = genCount T n j) :
    ∀ n j,0<n → genCount (S P Q v) n j = genCount (S R T w) n j := by
  intro n j hn
  apply Int.ofNat_inj.mp
  rw [generator_law v q _ _ hn,generator_law w t _ _ hn,h₁ n j hn,h₂ n j hn]

theorem amount_law (v : P.V) (p : Simple P) (q : Quant Q) (s : Bool)
    (hp : RationalAt s P) (hq : RationalAt false Q) :
    ∃ h : RationalAt s (S P Q v),
      amount s (S P Q v) h = amount s P hp + amount false Q hq := by
  haveI := p.ne
  haveI := q.simple.ne
  haveI := (simple v p q).ne
  have f := RationalSeries.rep (F:=Growth.series s P) hp
  have g := RationalSeries.rep (F:=Growth.series false Q) hq
  have hn := f.num_ne (model s P).nz
  have hm := g.num_ne (model false Q).nz
  have h₀ := bn_nonzero 1 0 (by decide)
  have hc : Clearing (Growth.series s (S P Q v))
      (bn 1 0 * hp.num * hq.num) (hp.denom * hq.denom) := by
    refine ⟨mul_ne_zero f.nz g.nz,?_⟩
    rw [series_eq v q s]
    simp only [Polynomial.coe_mul,←f.eq,←g.eq]
    ring
  refine ⟨hc.rat,?_⟩
  rw [amount_of hc.rat (model _ _) hc,amount_of hp (model s P) f,
    amount_of hq (model false Q) g,dim_S v p q,
    qdeg_mul (mul_ne_zero h₀ hn) hm,qdeg_mul h₀ hn,
    qdeg_mul f.nz g.nz,qdeg_bn]
  omega

theorem exhibits (v : P.V) (p : Simple P) (q : Quant Q)
    (hp : Exhibits P a b) (hq : Exhibits Q c d) :
    Exhibits (S P Q v) (a+c) (b+c) := by
  obtain ⟨u,w,hu,hw⟩ := hp
  obtain ⟨z,_,hz,_⟩ := hq
  obtain ⟨k,hk⟩ := amount_law v p q false u z
  obtain ⟨l,hl⟩ := amount_law v p q true w z
  exact ⟨k,l,by rw [hk,hu,hz,Nat.cast_add],by rw [hl,hw,hz,Nat.cast_add]⟩

theorem primitive_right (v : P.V) (h : Cap.Primitive Q) : Cap.Primitive (S P Q v) :=
  fun m hm => h m (fun i j k => hm (.inr i) (.inr j) (.inr k))

theorem transfer (v : P.V) (p : Simple P) (q : Quant Q)
    (hi : idp P) (hx : ∃ x, Extension.Center P 1 x)
    (hp : Exhibits P a b) (hq : Exhibits Q c d) :
    Simple (S P Q v) ∧ idp (S P Q v) ∧ dim (S P Q v) = dim P + dim Q ∧
    (∃ z, Extension.Center (S P Q v) 1 z) ∧
    (Cap.Primitive P ∨ Cap.Primitive Q → Cap.Primitive (S P Q v)) ∧
    Unsplittable (S P Q v) ∧ NoFreeJoin (S P Q v) ∧
    Exhibits (S P Q v) (a+c) (b+c) ∧
    (∀ n j, 0<n → (genCount (S P Q v) n j:ℤ) =
      genCount P n j + (genCount Q n j:ℤ) - if n=1 ∧ j=0 then 1 else 0) ∧
    (∀ s, Growth.series s (S P Q v) =
      (bn 1 0:GradedSeries) * Growth.series s P * Growth.series false Q) := by
  have hu := no_join v q hx
  exact ⟨simple v p q,idp_S v q hi,dim_S v p q,unit v q hx,
    Or.rec (primitive v q) (primitive_right v),hu.1,hu.2,exhibits v p q hp hq,
    generator_law v q,series_eq v q⟩

end Persist.Vertex
