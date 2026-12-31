import LegacyHeight
import Poles

/- Adapts WfSeed using the twelve-period bounds in this audit. -/
/-! Height data for every legal block. The denominator is the product
of the d period binomials. The factor 1-t has already entered norm. -/
noncomputable section
namespace Persist.Twelve.LegacyTop
open Persist.Horizon.Reader
open GeoJoin Finset Reeve Polynomial Growth Corner
open scoped Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000

def offset (t : Data) (s : Bool) := horizontal t s - 1 + total t s

def numerator (t : Data) (s : Bool) : BiPoly :=
  if s then Corner.top t true else (full t false).finiteNumerator

def denominator (t : Data) (s : Bool) : BiPoly :=
  bn 1 (horizontal t s) * ∏ i, bn 1 (radix t s i)

lemma body_clearing (t : Data) (s : Bool) :
    Clearing (norm (body t s)) (numerator t s) (denominator t s) := by
  have he : Clearing (series false (body t s)) (numerator t s) (Corner.den t s) := by
    cases s
    · exact clearing_straight t
    exact clearing t true (counted t true)
  rw [Growth.closed,Corner.den] at he
  refine ⟨mul_ne_zero (factor_ne _) (prod_ne _ _ _),?_⟩
  have eq := he.eq
  rw [Polynomial.coe_mul,mul_assoc,mul_left_comm] at eq
  exact eq

lemma body_numerator (t : Data) (s : Bool) :
    Lead (numerator t s) (Fintype.card (Reg t)+1)
      (X^(offset t s + (if s then 1 else 0))) := by
  have ha := lead_numerator (box t s) _ (tipPoint t s) (cost_at_tip t s)
    (fun x hx => Nat.lt_succ_of_le (below_tip t s x hx))
  rw [box_tip_order] at ha
  cases s
  · exact ha
  have hb := numerator_bound _ _ (face_height t)
  have hp := (lead_bn (horizontal t true)).bound
  have hw : 0 < Fintype.card (Reg t) := by rw [reg_count];omega
  change Lead ((Corner.block t true).finiteNumerator +
    bn 1 (horizontal t true)*(face t true).finiteNumerator) _ _
  exact ha.add_lower (natDegree_mul_le.trans_lt (by omega))

lemma body_denominator (t : Data) (s : Bool) :
    Lead (denominator t s) (Fintype.card (Reg t)+1)
      ((-1)^(Fintype.card (Reg t)+1)*X^(offset t s+(Fintype.card (Reg t)+1))) := by
  have ha := (lead_bn (horizontal t s)).mul (lead_denominator (radix t s) univ)
  rw [card_univ,sum_radix,add_comm 1] at ha
  have he : offset t s+(Fintype.card (Reg t)+1) =
      horizontal t s+(total t s+Fintype.card (Reg t)) := by
    have := hor_pos t s
    unfold offset
    omega
  rw [he,pow_succ,pow_add]
  convert ha using 1
  ring

theorem seed (t : Data) (s : Bool) :
    Expansion (body t s) (4+t.k+t.l) (if s then 1 else 0) := by
  have h : 4+t.k+t.l=Fintype.card (Reg t)+1 := by rw [reg_count];omega
  rw [h]
  exact ⟨offset t s,numerator t s,denominator t s,body_clearing t s,
    body_numerator t s,body_denominator t s⟩

end Persist.Twelve.LegacyTop
