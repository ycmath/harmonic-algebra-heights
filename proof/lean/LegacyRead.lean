import LegacyCertified
import Moment
import SingleHeight

/- Reuse the negative-height and first-moment calculations at the exact
scope of their hypotheses. In particular do not use a chain or 6a ≤ d. -/
noncomputable section
namespace Persist.Horizon.Audit.Legacy
open GeoJoin Harmonic Growth CentralJoin Reader
open scoped Classical ENat
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000

open Cycle Moment Polynomial
open scoped fwdDiff
variable {P : Body} {d a p : ℕ}
theorem extended_recurrence (p : PolesAt P d) (h : Reader.Certified P d a) (x : ℤ) :
    ∃ l : List ℕ, l.length=d+1 ∧ ∀ i, iter x l (atRow x (extended P d a)) i = 0 := by
  obtain ⟨l,N,hl,_,hn,hc⟩ := p
  have hd := pole_degree l
  rw [hl] at hd
  refine ⟨0::l,by simp [hl],fun i => ?_⟩
  rw [←shift,List.length_cons,hl,←Nat.add_assoc,denomList_cons,atRow,
    beyond h hc hn hd _ (by omega),eval_zero]

theorem fixed (p : PolesAt P d) (h : Reader.Certified P d a) (r s : ℕ)
    (hs : d+1 ≤ 3^s) :
    (-2:ℤ)^d * sample P 2 (Cycle.period s r - 1) ≡ (2:ℤ)^a [ZMOD 3^(r+1)] := by
  obtain ⟨l,hl,he⟩ := Legacy.extended_recurrence p h 2
  have g := period_eq r (hl.trans_le hs) (atRow 2 (extended P d a)) he 0
  rw [zero_add,Cycle.extend_zero] at g
  rw [←extend_succ,Nat.sub_add_cancel (stage_height_pos s r)]
  exact g

lemma shifted (g : PolesAt P d) (h : Reader.Certified P d a) :
    Δ_[1] ^[d+1] (mass (extended P d a) 0) = 0 ∧
    Δ_[1] ^[d+2] (first (extended P d a) 0) = 0 := by
  obtain ⟨l,N,hl,_,hn,hc⟩ := g
  have hd := pole_degree l
  rw [hl] at hd
  have key := differences (0::l) (extended P d a) 0 (fun n => by
    rw [Nat.add_zero,List.length_cons,hl,←Nat.add_assoc,denomList_cons]
    exact beyond h hc hn hd _ (by omega))
  rw [List.length_cons,hl] at key
  exact key

theorem slope (g : PolesAt P d) (h : Reader.Certified P d a)
    (hp : p.Prime) (hl : d+1 < p) :
    (a:ℤ) ≡ (d:ℤ) + (-1:ℤ)^d * reading P (p-1) [ZMOD (p:ℤ)] := by
  obtain ⟨hx,hy⟩ := Legacy.shifted g h
  have hv := return_prime hp hl.le hx
  have hw := return_prime hp hl hy
  have he : p-1+1=p := Nat.sub_add_cancel hp.pos
  rw [mass,mass,Nat.add_zero,Nat.add_zero,Cycle.extend_zero,one_pow] at hv
  rw [←he] at hv hw
  rw [extend_succ,he] at hv
  rw [first_succ,first_zero,he] at hw
  have hi := (hv.mul_left (d:ℤ)).add_right ((-1:ℤ)^d * reading P (p-1))
  rw [mul_one] at hi
  exact hw.symm.trans hi

end Persist.Horizon.Audit.Legacy
