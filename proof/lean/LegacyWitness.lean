import LegacyProfile
import LegacyRead

/-! Independent geometric and arithmetic observations for the two
previously recorded 631-dimensional inputs. The theorem is
existential. Its witness construction imports the original signed plan.
It never assumes membership in the stricter chain family. -/
noncomputable section
namespace Persist.Horizon.Audit.Legacy
open GeoJoin Harmonic Growth CentralJoin Reader
open scoped Classical ENat
set_option maxHeartbeats 3900000
set_option maxRecDepth 7500
set_option exponentiation.threshold 800
set_option synthInstance.maxHeartbeats 240000

open Persist.Horizon.Audit.Cone Persist.Horizon.Audit.Cone.Boundary

structure Point (P : Body) (a : ℕ) (s u : ℤ) : Prop where
  gen : Generated P
  body : Realizes P 631 a
  dimension : ∀ [Nonempty P.V], Boundary.Profile (z P) 631 a
  height : IsGreatest (principalHeights (algebra P)) (↑a+1)
  least : IsLeast {r | Cleared (algebra P) r} a
  value : sample P 2 118097 % 243 = s
  first : Moment.reading P 640 % 641 = u

theorem fill {P : Body} {a : ℕ} {s u : ℤ} (p : Generated P) (h : Realizes P 631 a)
    (hs : ((-2:ℤ)^631*s) ≡ 2^a [ZMOD 243]) (hs' : s%243=s)
    (hu : (631:ℤ)-a ≡ u [ZMOD 641]) (hu' : u%641=u) :
    Point P a s u := by
  obtain ⟨r,w⟩ := record p h
  obtain ⟨b,c⟩ := special p h
  refine ⟨p,h,fun [_] => Legacy.principal p h,b,c,?_,?_⟩
  · have x : ((-2:ℤ)^631*sample P 2 118097) ≡ 2^a [ZMOD 243] :=
      fixed w r 4 6 (by decide)
    have cop : IsCoprime (243:ℤ) ((-2:ℤ)^631) := by
      have k : IsCoprime (3:ℤ) (-2) := ⟨1,1,by decide⟩
      exact k.pow (m:=5)
    have aux := Int.modEq_iff_dvd.mp (x.trans hs.symm)
    rw [←mul_sub] at aux
    exact (show sample P 2 118097 % 243 = s % 243 from
      Int.modEq_iff_dvd.mpr (cop.dvd_of_dvd_mul_left aux)).trans hs'
  have y : (a:ℤ) ≡ (631:ℤ) - Moment.reading P 640 [ZMOD 641] := by
    have hz := slope w r (by norm_num : Nat.Prime 641) (by decide)
    rw [show (-1:ℤ)^631 = -1 by decide,neg_one_mul,←sub_eq_add_neg] at hz
    exact hz
  have h₀ : (631:ℤ) ≡ 631 [ZMOD 641] := Int.ModEq.refl _
  have z := h₀.sub y
  rw [sub_sub_cancel] at z
  exact (show Moment.reading P 640 % 641 = u % 641 from z.symm.trans hu).trans hu'

theorem witness :
    ∃ P Q : Body, Point P 40 73 591 ∧ Point Q 39 158 592 ∧ Joint.Shared P Q ∧
      ¬ Nonempty ((algebra P) ≃+* (algebra Q)) := by
  obtain ⟨P,Q,p,q,h,g,j⟩ := actual631
  have t : Point P 40 73 591 := fill p h (by decide) (by decide) (by decide) (by decide)
  have w : Point Q 39 158 592 := fill q g (by decide) (by decide) (by decide) (by decide)
  refine ⟨P,Q,t,w,j,?_⟩
  rintro ⟨e⟩
  have hh := t.least.2 ((Cleared.equiv e).mpr w.least.1)
  exact (by decide : ¬(40:ℕ) ≤ 39) hh

end Persist.Horizon.Audit.Legacy
