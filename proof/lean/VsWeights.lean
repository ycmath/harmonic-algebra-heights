import VsBase

/-! Collapse the Q-weights at the old vertex. The same bookkeeping works
for signed affine dependencies and both closed and open sections. -/
noncomputable section
namespace Persist.Vertex
open GeoJoin Finset
open CentralJoin (Quant)
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

variable {P Q : Body}

def restore (P : Body) (v : P.V) (u : Other (P:=P) v → ℝ) (h : ℝ) (i : P.V) : ℝ :=
  if e : i ≠ v then u ⟨i,e⟩ else h

@[simp] lemma restore_at (P : Body) (v : P.V) (u : Other (P:=P) v → ℝ) (h : ℝ) :
    restore P v u h v = h := by simp [restore]

@[simp] lemma restore_out (P : Body) (v : P.V) (u : Other (P:=P) v → ℝ) (h : ℝ)
    (i : Other (P:=P) v) : restore P v u h i.val = u i := by
  simp [restore,i.property]

lemma restore_sum (P : Body) (v : P.V) (u : Other (P:=P) v → ℝ) (h : ℝ) :
    (∑ i,restore P v u h i) = h + ∑ i,u i := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ v]
  simp

lemma restore_coord (P : Body) (v : P.V) (u : Other (P:=P) v → ℝ) (h : ℝ) (k : P.A) :
    (∑ i,restore P v u h i * node P i k) =
      h * node P v k + ∑ i,u i * node P i.val k := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ v]
  simp

lemma left_sum (P Q : Body) (v : P.V) (c : (S P Q v).V → ℝ) (k : P.A) :
    (∑ i,c i * node (S P Q v) i (.inl k)) =
    (∑ j : Q.V,c (.inr j)) * node P v k +
      ∑ i : Other (P:=P) v,c (.inl i) * node P i.val k := by
  change Other (P:=P) v ⊕ Q.V → ℝ at c
  change (∑ i : Other (P:=P) v ⊕ Q.V,c i * node (S P Q v) i (.inl k))=_
  rw [Fintype.sum_sum_type,sum_mul,add_comm]
  rfl

lemma right_sum (P Q : Body) (v : P.V) (c : (S P Q v).V → ℝ) (k : Q.A) :
    (∑ i,c i * node (S P Q v) i (.inr k)) =
    ∑ j : Q.V,c (.inr j) * node Q j k := by
  change Other (P:=P) v ⊕ Q.V → ℝ at c
  change (∑ i : Other (P:=P) v ⊕ Q.V,c i * node (S P Q v) i (.inr k))=_
  simp [S,Fintype.sum_sum_type,node]

lemma split_sum (P Q : Body) (v : P.V) (c : (S P Q v).V → ℝ) :
    (∑ i,c i) = (∑ j : Q.V,c (.inr j)) + ∑ i : Other (P:=P) v,c (.inl i) := by
  change Other (P:=P) v ⊕ Q.V → ℝ at c
  change (∑ i : Other (P:=P) v ⊕ Q.V,c i)=_
  rw [Fintype.sum_sum_type,add_comm]

lemma shifted_weights (P Q : Body) (v : P.V) (c : (S P Q v).V → ℝ) (m : ℕ) :
    let u := restore P v (fun i => c (.inl i)) ((∑ j : Q.V,c (.inr j))-m)
    (∑ i,u i) = (∑ i,c i)-m ∧ ∀ k : P.A,
      (∑ i,u i * node P i k) + (shift P v m k:ℝ) = ∑ i,c i * node (S P Q v) i (.inl k) := by
  dsimp only
  constructor
  · rw [restore_sum,split_sum P Q v c]
    ring
  intro k
  rw [restore_coord,left_sum,shift,Int.cast_mul,Int.cast_natCast]
  unfold node
  ring

theorem simple (v : P.V) (p : Simple P) (q : Quant Q) : Simple (S P Q v) := by
  refine ⟨⟨Sum.inr q.simple.ne.some⟩,?_,?_⟩
  · rw [ind_iff]
    intro c hs he
    let f := restore P v (fun i => c (.inl i)) ((∑ j : Q.V,c (.inr j))-((0:ℕ):ℝ))
    obtain ⟨hn,hk⟩ := shifted_weights P Q v c 0
    have h0 : ∀ i,f i=0 := by
      apply (ind_iff P).mp p.ind
      · simpa only [f,hs,Nat.cast_zero,sub_zero] using hn
      intro k
      simpa only [shift_zero,Pi.zero_apply,Int.cast_zero,add_zero,he] using hk k
    have hh : (∑ j : Q.V,c (.inr j))=0 := by simpa [f] using h0 v
    rintro (i|j)
    · simpa [f] using h0 i.val
    exact (ind_iff Q).mp q.simple.ind (fun j => c (.inr j)) hh
      (fun k => (right_sum P Q v c k).symm.trans (he _)) j
  change Fintype.card (Other (P:=P) v ⊕ Q.V) = Fintype.card (P.A ⊕ Q.A)+1
  rw [Fintype.card_sum,Fintype.card_sum,q.simple.card]
  have hc : Fintype.card (Other (P:=P) v) = Fintype.card P.V - 1 := by
    simp [Other,Fintype.card_subtype_compl]
  have := p.card
  omega

theorem dim_S (v : P.V) (p : Simple P) (q : Quant Q) :
    dim (S P Q v) = dim P + dim Q := by
  haveI := p.ne
  haveI := q.simple.ne
  haveI := (simple v p q).ne
  rw [dim,dim,dim,(simple v p q).ind.finrank_vectorSpan (simple v p q).card,
    p.ind.finrank_vectorSpan p.card,q.simple.ind.finrank_vectorSpan q.simple.card]
  exact Fintype.card_sum

end Persist.Vertex
