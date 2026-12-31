import Bounded
import HeightOne

noncomputable section
open GeoJoin Persist Persist.Horizon Persist.Horizon.Reader
open Persist.CentralJoin Persist.Harmonic
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000
namespace RefereeAudit

theorem mass_zero (P : Body) (n : ℕ) :
    (Half.row P n).eval 1 = 0 ↔ ∀ j, genCount P n j = 0 := by
  constructor
  · intro g j
    have h : Half.row P n = 0 := by
      apply mass_rigid _ g
      intro i
      rw [Half.coeff_row]
      exact Int.natCast_nonneg _
    have e := Half.coeff_row P n j
    rw [h,Polynomial.coeff_zero] at e
    exact Int.ofNat_inj.mp e.symm
  intro g
  have hz : Half.row P n = 0 := by
    ext j
    rw [Half.coeff_row,g,Polynomial.coeff_zero,Nat.cast_zero]
  rw [hz,Polynomial.eval_zero]

/-- The zero/nonzero decision survives the nonidentifiability of the
    positive magnitude. This is specific to the class in the reading
    edition. No Cohen--Macaulay hypothesis is used. -/
theorem classification (P : Body) (p : PrintedFamily P) :
    ∃ a : ℕ, PaperBody P (dim P) a ∧ Growth.Exhibits P a a ∧ 6*a ≤ dim P ∧
      (Growth.GradedReciprocity P ↔ a=0) ∧
      (Reciprocal P ↔ a=0) ∧
      ((algebra P).FG ↔ a=0) ∧
      (Algebra.adjoin ℝ (heightOne P) = algebra P ↔ a=0) ∧
      (∀ n, 2 ≤ n → ((Half.row P n).eval 1 = 0 ↔ a=0)) ∧
      (∀ n, 2 ≤ n → ((∀ j, genCount P n j=0) ↔ a=0)) := by
  have f := (same_family P).mp p
  obtain ⟨a,h⟩ := f.certified
  haveI : Nonempty P.V := h.real.1.ne
  have e : Growth.Exhibits P a a := h.real.2.2.2.2.2.2.2
  have hz (n : ℕ) (hn : 2 ≤ n) : (∀ j, genCount P n j=0) ↔ a=0 := by
    have he := (row_detects_positive p e n hn).not
    simpa only [not_exists,not_lt,Nat.le_zero] using he.symm
  have hr : Reciprocal P ↔ a=0 := by
    obtain ⟨_,_,_,eq⟩ := decision P p 2 le_rfl
    exact eq.trans (hz 2 le_rfl)
  have hb : (algebra P).FG → a=0 := by
    intro g
    obtain ⟨B,lim⟩ := fg_bounds g
    exact (hz (B+2) (by omega)).mp (fun j => lim (B+2) j (by omega))
  have hc : a=0 → Algebra.adjoin ℝ (heightOne P) = algebra P :=
    fun z => generated_at_one P (fun n j hn => (hz n hn).mpr z j)
  have hd : Algebra.adjoin ℝ (heightOne P) = algebra P → (algebra P).FG :=
    fun g => g ▸ first_is_fg P
  refine ⟨a,unpack f h.real,e,bound f h.real,?_,hr,⟨hb,hd ∘ hc⟩,⟨hb ∘ hd,hc⟩,
    fun n hn => (mass_zero P n).trans (hz n hn),hz⟩
  obtain ⟨u,v,_,_⟩ := e
  exact (Growth.on_simplex h.real.1 u v).trans hr

theorem one_bit (P : Body) (p : Reader.Family P) (n : ℕ) (hn : 2 ≤ n) :
    Reciprocal P ↔ (Half.row P n).eval 1 = 0 := by
  obtain ⟨_,_,_,_,_,r,_,_,u,_⟩ := classification P ((same_family P).mpr p)
  exact r.trans (u n hn).symm

/-- On this class even a comparison with a single late row cannot change
    reciprocity status. It can still change the positive amount. -/
theorem sign_guard {P Q : Body} (p : PrintedFamily P) (q : PrintedFamily Q)
    {a b n : ℕ} (e : Growth.Exhibits P a a) (f : Growth.Exhibits Q b b)
    (hn : 2 ≤ n) (h : (Half.row P n).eval 1 = (Half.row Q n).eval 1) (hne : a ≠ b) :
    0<a ∧ 0<b ∧ ¬ Reciprocal P ∧ ¬ Reciprocal Q ∧ ¬ (algebra P).FG ∧ ¬ (algebra Q).FG := by
  obtain ⟨c,_,ec,_,_,rp,gp,_,up,_⟩ := classification P p
  obtain ⟨d,_,ed,_,_,rq,gq,_,uq,_⟩ := classification Q q
  obtain rfl : c=a := (ec.unique e).1
  obtain rfl : d=b := (ed.unique f).1
  have h₀ : c=0 ↔ d=0 := by rw [←up n hn,←uq n hn,h]
  rw [rp,rq,gp,gq]
  omega

end RefereeAudit
