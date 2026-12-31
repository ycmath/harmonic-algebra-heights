import Alphabet
import Moment
import Mathlib.Data.Nat.Log

/-! Fixed-length messages. The upper bound transmits the actual first
moment reduced modulo a prime depending on d. The lower bound applies
even when interior rows and product dimensions are supplied for free. -/
noncomputable section
namespace Persist.Horizon.Audit.Moment
open GeoJoin Growth CentralJoin Reader
open scoped Classical
set_option maxHeartbeats 1800000

def word (p b : ℕ) (hp : 0 < p) (hb : p ≤ 2^b) (P : Body) : Fin (2^b) :=
  ⟨(reading P (p-1) % (p:ℤ)).toNat, by
    have h := Int.emod_lt_of_pos (reading P (p-1)) (show (0:ℤ) < p by omega)
    omega⟩

theorem separates {p d b : ℕ} (hp : p.Prime) (hl : d+1<p) (hb : p ≤ 2^b)
    (P Q : Body) (a c : ℕ) (f : Family P) (g : Family Q)
    (u : Realizes P d a) (v : Realizes Q d c)
    (e : word p b hp.pos hb P = word p b hp.pos hb Q) : a=c := by
  have k := congrArg Fin.val e
  simp only [word] at k
  have h₀ := Int.emod_nonneg (reading P (p-1)) (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)
  have h₁ := Int.emod_nonneg (reading Q (p-1)) (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)
  have hm : reading P (p-1) ≡ reading Q (p-1) [ZMOD (p:ℤ)] := by
    unfold Int.ModEq
    omega
  have hx := ((single_moment f u.2.2.1 hp hl).2 a).mpr u.2.2.2.2.2.2.2
  have hy := ((single_moment g v.2.2.1 hp hl).2 c).mpr v.2.2.2.2.2.2.2
  exact unique hl ⟨hx.1,hx.2.trans ((hm.mul_left ((-1:ℤ)^d)).add_left (d:ℤ))⟩ hy

def feasible (n d b : ℕ) : Prop := ∃ send : Body → Fin (2^b), Cycle.Enough n d send

theorem via_row (n d : ℕ) : feasible n d (Nat.log 2 d + 2) := by
  obtain ⟨p,hp,lo,hi,_⟩ := linear_height d
  have hv : p ≤ 2^(Nat.log 2 d + 2) := by
    rw [show Nat.log 2 d + 2 = (Nat.log 2 d).succ + 1 by omega,pow_succ]
    have w := Nat.lt_pow_succ_log_self (by decide : 1<2) d
    omega
  exact ⟨word p _ hp.pos hv,fun P Q a c f g u v _ => separates hp lo hv P Q a c f g u v⟩

theorem optimal_bits (n : ℕ) (hn : 1 ≤ n) :
    ∃ C d₀ : ℕ, ∀ d ≥ d₀, ∃ b, IsLeast {r | feasible n d r} b ∧
      Nat.log 2 d ≤ b+C ∧ b ≤ Nat.log 2 d+2 := by
  obtain ⟨E,m,hE,lower⟩ := Cycle.lower n hn
  refine ⟨(Nat.log 2 (2*E)).succ,2*m,?_⟩
  intro d hd
  have hu := via_row n d
  have hex : ∃ r, feasible n d r := ⟨_,hu⟩
  let b := Nat.find hex
  have small : IsLeast {r | feasible n d r} b :=
    ⟨Nat.find_spec hex,fun _ h => Nat.find_min' hex h⟩
  refine ⟨b,small,?_,small.2 hu⟩
  obtain ⟨send,hs⟩ := (show feasible n d b from small.1)
  have he := lower d (by omega) _ send hs
  rw [Fintype.card_fin] at he
  have ht : d-m < 2^b * E := (Nat.div_lt_iff_lt_mul hE).mp (by omega)
  have ht' : d < 2^b * (2*E) := by
    rw [mul_left_comm]
    omega
  have hk := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*E)
  exact (Nat.log_lt_of_lt_pow' (show b+(Nat.log 2 (2*E)).succ ≠ 0 by omega)
    (show d < 2^(b+(Nat.log 2 (2*E)).succ) by
      rw [pow_add]
      exact lt_of_lt_of_le ht' (Nat.mul_le_mul_left _ hk.le))).le

#print axioms optimal_bits
end Persist.Horizon.Audit.Moment
