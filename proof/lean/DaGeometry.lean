import DaSections

noncomputable section
namespace Persist.CentralJoin
open GeoJoin Finset Extension
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 225000
variable {P Q : Body} {n : ℕ}

theorem simple_D (p : Simple P) (q : Simple Q) : Simple (D P Q) := by
  refine ⟨⟨Sum.inl p.ne.some⟩,?_,?_⟩
  · rw [ind_iff]
    intro c hs he
    change P.V ⊕ Q.V → ℝ at c
    change (∑ i : P.V ⊕ Q.V,c i) = 0 at hs
    rw [Fintype.sum_sum_type] at hs
    have h₀ := (axis_sum P Q c).symm.trans (he none)
    rintro (i|i)
    · exact (ind_iff P).mp p.ind (fun v => c (.inl v)) (by linarith only [hs,h₀])
        (fun j => (left_sum P Q c j).symm.trans (he _)) i
    exact (ind_iff Q).mp q.ind (fun v => c (.inr v)) (by linarith only [hs,h₀])
      (fun j => (right_sum P Q c j).symm.trans (he _)) i
  change Fintype.card (P.V ⊕ Q.V) = Fintype.card (Option (P.A ⊕ Q.A))+1
  rw [Fintype.card_sum,p.card,q.card,Fintype.card_option,Fintype.card_sum]
  omega

theorem dim_D (p : Simple P) (q : Simple Q) : dim (D P Q) = dim P + dim Q + 1 := by
  haveI := p.ne
  haveI := q.ne
  haveI := (simple_D p q).ne
  rw [dim,dim,dim,(simple_D p q).ind.finrank_vectorSpan (simple_D p q).card,
    p.ind.finrank_vectorSpan p.card,q.ind.finrank_vectorSpan q.card]
  change Fintype.card (Option (P.A ⊕ Q.A)) = _
  rw [Fintype.card_option,Fintype.card_sum]

theorem left_splits (Q : Body) {x : Pt P} (h : Splits P n x) :
    Splits (D P Q) n (pack P Q n x 0) := by
  obtain ⟨f,hf,rfl⟩ := h
  refine ⟨fun i => pack P Q 1 (f i) 0,fun i => by simpa using left_mem Q (hf i),?_⟩
  funext j
  change Option (P.A ⊕ Q.A) at j
  rcases j with _|(_|_) <;> simp [Finset.sum_apply,pack]

theorem right_splits (P : Body) {y : Pt Q} (h : Splits Q n y) :
    Splits (D P Q) n (pack P Q (-(n:ℤ)) 0 y) := by
  obtain ⟨f,hf,rfl⟩ := h
  refine ⟨fun i => pack P Q (-1) 0 (f i),fun i => by simpa using right_mem P (hf i),?_⟩
  funext j
  change Option (P.A ⊕ Q.A) at j
  rcases j with _|(_|_) <;> simp [Finset.sum_apply,pack]

theorem idp_D (p : Quant P) (q : Quant Q) : idp (D P Q) := by
  intro n w
  change _ ↔ Splits _ _ _
  refine ⟨?_,Splits.valid⟩
  intro hw
  obtain ⟨a,ha,he,hx,hy⟩ := (split_iff p q n w).mp hw
  have hs := (left_splits Q ((p.idp _ _).mp hx)).add (right_splits P ((q.idp _ _).mp hy))
  rw [pack_add,add_zero,zero_add,show ((a/2:ℕ):ℤ) + -(((2*n-a)/2:ℕ):ℤ)=w none by omega,
    repack] at hs
  let u := n - (a/2 + (2*n-a)/2)
  have hv : Splits (D P Q) u 0 :=
    ⟨fun _ => 0,fun _ => zero_mem p q,by simp⟩
  have hh := hs.add hv
  rwa [add_zero,show a/2+(2*n-a)/2+u=n by unfold u;omega] at hh

/-- The two local thresholds are 2i-u and 2j+u. Their maximum is
nonnegative even for signed central coordinates. -/
theorem reach_D (p : Quant P) (q : Quant Q) (s : Bool) (h : ℝ) (w : Pt (D P Q)) :
    Cap.reach (D P Q) s h w ↔ ∃ m : ℕ, Cap.mode s (h - (m:ℝ)) ∧ inside (D P Q) m w := by
  rw [slice,p.reach_iff,q.reach_iff]
  constructor
  · rintro ⟨⟨i,hi,hx⟩,⟨j,hj,hy⟩⟩
    let u := 2*(i:ℤ)-w none
    let v := 2*(j:ℤ)+w none
    let m := (max u v).toNat
    have hlo : 2*(i:ℤ) ≤ m + w none := by unfold m u v;omega
    have hhi : 2*(j:ℤ) ≤ m - w none := by unfold m u v;omega
    refine ⟨m,?_,(inside_iff p q m w).mpr ⟨i,j,hlo,hhi,hx,hy⟩⟩
    have hm : (m:ℤ)=u ∨ (m:ℤ)=v := by unfold m u v;omega
    rcases hm with hm|hm
    · have e : (m:ℝ)=2*i-w none := by unfold u at hm; exact_mod_cast hm
      cases s <;> simp only [Cap.mode, Bool.false_eq_true, if_false, if_true] at hi ⊢ <;>
        linarith only [hi,e]
    have e : (m:ℝ)=2*j+w none := by unfold v at hm; exact_mod_cast hm
    cases s <;> simp only [Cap.mode, Bool.false_eq_true, if_false, if_true] at hj ⊢ <;>
      linarith only [hj,e]
  rintro ⟨m,hm,hw⟩
  obtain ⟨i,j,hi,hj,hx,hy⟩ := (inside_iff p q m w).mp hw
  have h₁ : 2*(i:ℝ) ≤ m + w none := by exact_mod_cast hi
  have h₂ : 2*(j:ℝ) ≤ m - w none := by exact_mod_cast hj
  refine ⟨⟨i,?_,hx⟩,⟨j,?_,hy⟩⟩ <;>
    cases s <;> simp only [Cap.mode, Bool.false_eq_true, if_false, if_true] at hm ⊢ <;>
    linarith only [hm,h₁,h₂]

theorem quant (p : Quant P) (q : Quant Q) : Quant (D P Q) :=
  ⟨simple_D p.simple q.simple,idp_D p q,zero_mem p q,reach_D p q⟩

theorem pure_quant : Quant GeoJoin.pure := by
  refine ⟨Simple.point,valid_pure.split,inside_pure ..,?_⟩
  intro s h x
  constructor
  · rintro ⟨c,hc,he,_⟩
    change (∑ i : Unit,c i) = h at he
    rw [Fintype.sum_unique] at he
    exact ⟨0,by rw [Nat.cast_zero,sub_zero,←he];exact hc _,inside_pure ..⟩
  rintro ⟨m,hm,_⟩
  refine ⟨fun _ => h,?_,by simp [GeoJoin.pure],fun i => Empty.elim i⟩
  intro i
  cases s <;> simp only [Cap.mode, Bool.false_eq_true, if_false, if_true] at hm ⊢ <;>
    linarith only [hm,Nat.cast_nonneg (α:=ℝ) m]

theorem Quant.open_series (p : Quant P) :
    Growth.series true P = PowerSeries.X * grades P := by
  haveI := p.simple.ne
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => rw [PowerSeries.coeff_zero_X_mul,Growth.open_zero]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul,←Growth.closed]
    apply Polynomial.ext
    intro j
    rw [Growth.model,Growth.model]
    have e : Growth.sites true P (n+1) = Growth.sites false P n :=
      funext fun x => propext (p.open_succ _ _)
    rw [e]

end Persist.CentralJoin
