import Symmetric

noncomputable section
open GeoJoin Persist Persist.Horizon Persist.Horizon.Reader Persist.Horizon.Corner
open Persist.CentralJoin Reeve Polynomial Finset
open scoped Classical
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 240000

namespace RefereeAudit
variable [sc : Scale]

/-- Reflect a single residual coordinate without assuming strict increase at
    the internal period boundaries. -/
lemma cost_pair (c : Shape) (h : OK c) (a b : ℕ) (e : a+b=period c-1) :
    Horizon.bill c a + Horizon.bill c b = Horizon.bill c (period c-1) := by
  let m := L / Horizon.block c
  have hq : 0 < c.q := h.2.1
  have hm : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd L_pos h.2.2.2.1.2.1) h.2.2.2.1.1
  have hp : 0 < period c := Nat.mul_pos hq hm
  have edge : period c-1 = c.q*(m-1)+(c.q-1) := by
    change c.q*m-1=_
    have := Nat.le_mul_of_pos_right c.q hm
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  have ha : a / c.q < m := by
    rw [Nat.div_lt_iff_lt_mul hq,Nat.mul_comm m]
    change a < period c
    omega
  have hr := Nat.mod_lt a hq
  have hb : b = c.q*(m-1-a/c.q)+(c.q-1-a%c.q) := by
    have hc : c.q * (a / c.q) ≤ c.q * (m-1) := Nat.mul_le_mul_left _ (by omega)
    have := Nat.div_add_mod a c.q
    rw [Nat.mul_sub]
    omega
  have hd : a/c.q + b/c.q = (period c-1)/c.q := by
    rw [hb,edge,add_comm (c.q * (m-1-a/c.q)),add_comm (c.q * (m-1)) (c.q-1),
        Nat.add_mul_div_left _ _ hq,Nat.add_mul_div_left _ _ hq,
        Nat.div_eq_of_lt (by omega : c.q-1-a%c.q<c.q),Nat.div_eq_of_lt (by omega : c.q-1<c.q)]
    omega
  have hd' : c.W*(a/c.q)+c.W*(b/c.q)=c.W*((period c-1)/c.q) := by
    rw [←Nat.mul_add,hd]
  have hsum : c.a*a + c.a*b = c.a*(period c-1) := by rw [←Nat.mul_add,e]
  have ha' := Pack.exact_bill c h a
  have hb' := Pack.exact_bill c h b
  have he' := Pack.exact_bill c h (period c-1)
  omega

def reverseBox (u : Data) : Equiv.Perm (Block u false) where
  toFun x := (x.1.rev,fun i => (x.2 i).rev)
  invFun x := (x.1.rev,fun i => (x.2 i).rev)
  left_inv x := by simp
  right_inv x := by simp

omit sc in
lemma val_pair {r : ℕ} (i : Fin r) : i.val + i.rev.val = r-1 := by
  rw [Fin.val_rev]
  omega

lemma grade_pair (u : Data) (x : Block u false) :
    (full u false).ord x + (full u false).ord (reverseBox u x) = offset u false := by
  have e : wtGrade u false x.2 + wtGrade u false (reverseBox u x).2 = total u false := by
    rw [wtGrade,wtGrade,total,←sum_add_distrib]
    exact sum_congr rfl fun i _ => val_pair (x.2 i)
  change x.1.val + wtGrade u false x.2 +
    (x.1.rev.val + wtGrade u false (reverseBox u x).2) = _
  rw [add_add_add_comm,val_pair,e]
  rfl

lemma energy_pair (u : Data) (x : Block u false) :
    energy u false x + energy u false (reverseBox u x) = L * Fintype.card (Reg u) + 1 := by
  have hw : Corner.weight u false x.2 + Corner.weight u false (reverseBox u x).2 = Corner.bill u false := by
    rw [Corner.weight,Corner.weight,Corner.bill,pay,pay,pay,←sum_add_distrib]
    exact sum_congr rfl fun i _ => cost_pair _ (coin_ok u false i) _ _ (val_pair (x.2 i))
  rw [energy,energy,add_add_add_comm,hw,← energy_tip u false,energy,tipPoint,weight_end]
  change 2 * x.1.val + 2 * x.1.rev.val + Corner.bill u false =
    2 * (horizontal u false-1) + Corner.bill u false
  rw [← Nat.mul_add,val_pair]

lemma height_pair (u : Data) (x : Block u false) :
    (full u false).cost x + (full u false).cost (reverseBox u x) = Fintype.card (Reg u) + 1 := by
  change (box u false).cost x + (box u false).cost (reverseBox u x) = _
  rw [box_cost,box_cost]
  have e (n : ℕ) : level n = Fan.Edge.up L n := by
    rw [level,Fan.Edge.up,Nat.add_sub_assoc L_pos]
  rw [e,e]
  apply Fan.Edge.complement L_pos
  rw [energy_pair,Nat.mul_comm L]

theorem reverse_numerator (u : Data) {t q : ℂ} (ht : t≠0) (hq : q≠0) :
    t^(Fintype.card (Reg u)+1) * q^(offset u false) * ev t⁻¹ q⁻¹ (numerator u false) =
    ev t q (numerator u false) := by
  change _ * ev _ _ (full u false).finiteNumerator = ev _ _ (full u false).finiteNumerator
  simp only [Partners.Levels.finiteNumerator,map_sum,map_pow,map_mul,ev_C,qe_X,ev_X]
  rw [mul_sum]
  apply Fintype.sum_equiv (reverseBox u)
  intro x
  rw [←Fan.Edge.pow_flip ht (height_pair u x),←Fan.Edge.pow_flip hq (grade_pair u x)]
  ring

end RefereeAudit
