import RecDiff
import ShortReader
import Steps

noncomputable section
namespace Persist.Horizon.Audit
open GeoJoin Finset Reeve Polynomial Growth CentralJoin Reader
open scoped Classical
set_option maxHeartbeats 2000000

variable {P Q : Body} {x : ℤ} {d : ℕ} {v : Finset ℕ}

lemma realization_data (p : Family P) : Nonempty P.V := by
  obtain ⟨_,r⟩ := p.certified
  exact r.real.1.ne

lemma rec_pair (p : Family P) (q : Family Q)
    (hp : dim P=d) (hq : dim Q=d) (x : ℤ) :
    ∃ l : List ℕ, l.length = 2*d ∧
      ∀ n, iter x l (atRow x (grades P - grades Q)) n = 0 := by
  haveI := realization_data p
  haveI := realization_data q
  obtain ⟨l,N,hl,_,hn,hp'⟩ := family_poles p
  obtain ⟨k,M,hk,_,hm,hq'⟩ := family_poles q
  have e : (l ++ k).length = 2*d := by rw [List.length_append,hk,hl,hp,hq,two_mul]
  refine ⟨_,e,fun n => ?_⟩
  rw [←shift,denomList_append]
  apply large_row (cross_eq hp' hq') (cross_one x hp' hq' (hp.trans hq.symm))
  have hd := natDegree_mul_le.trans (Nat.add_le_add hn (pole_degree k))
  have he := natDegree_mul_le.trans (Nat.add_le_add hm (pole_degree l))
  rw [e]
  exact natDegree_sub_le _ _ |>.trans (max_le (by omega) (by omega))

/-- At most 2d-2 agreements on positive heights unless the two
    infinite sequences agree everywhere (d>0). No consecutive window
    and no knowledge of the pole lists is required. -/
theorem separated (p : Family P) (q : Family Q)
    (hp : dim P=d) (hq : dim Q=d) (hx : 0 < x)
    (size : 2*d ≤ v.card+1) (pos : 0 ∉ v)
    (eq : ∀ i ∈ v, sample P x i = sample Q x i) :
    ∀ i, sample P x i = sample Q x i := by
  have h (i : ℕ) : atRow x (grades P - grades Q) i = 0 ↔ sample P x i = sample Q x i := by
    rw [atRow,map_sub,eval_sub,sub_eq_zero]
    rfl
  obtain ⟨l,hl,ha⟩ := rec_pair p q hp hq x
  have hc : changes l.length (atRow x (grades P - grades Q)) := by
    rw [hl]
    refine enough_pos size pos ((h 0).mpr ?_) fun i hi => (h i).mpr (eq i hi)
    change (row P 0).eval x = (row Q 0).eval x
    rw [row_zero,row_zero]
  exact fun i => (h i).mp (vanishes hx l hc ha i)

theorem nonconsecutive (p : Family P) (q : Family Q)
    (hp : dim P=d) (hq : dim Q=d) (hx : 1 < x)
    (size : 2*d ≤ v.card+1) (pos : 0 ∉ v)
    (eq : ∀ i ∈ v, sample P x i = sample Q x i) :
    ∃ a : ℕ, Realizes P d a ∧ Realizes Q d a := by
  have h := separated p q hp hq (zero_lt_one.trans hx) size pos eq
  exact p.recover q hp hq hx fun i _ => h i

end Persist.Horizon.Audit
