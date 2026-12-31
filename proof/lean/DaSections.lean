import DaBase

noncomputable section
namespace Persist.CentralJoin
open GeoJoin Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 225000

variable {P Q : Body} {n : ℕ}

theorem axis_sum (P Q : Body) (c : P.V ⊕ Q.V → ℝ) :
    (∑ i : P.V ⊕ Q.V,c i * node (D P Q) i none) =
    (∑ i : P.V,c (.inl i)) - ∑ i : Q.V,c (.inr i) := by
  simp [node,D,Fintype.sum_sum_type,sub_eq_add_neg]

theorem left_sum (P Q : Body) (c : P.V ⊕ Q.V → ℝ) (j : P.A) :
    (∑ i : P.V ⊕ Q.V,c i * node (D P Q) i (some (.inl j))) =
    ∑ i : P.V,c (.inl i) * node P i j := by
  simp [node,D,Fintype.sum_sum_type]

theorem right_sum (P Q : Body) (c : P.V ⊕ Q.V → ℝ) (j : Q.A) :
    (∑ i : P.V ⊕ Q.V,c i * node (D P Q) i (some (.inr j))) =
    ∑ i : Q.V,c (.inr i) * node Q i j := by
  simp [node,D,Fintype.sum_sum_type]

/-- Both open and closed fractional sections at arbitrary real height. -/
theorem slice (P Q : Body) (s : Bool) (h : ℝ) (w : Pt (D P Q)) :
    Cap.reach (D P Q) s h w ↔
    Cap.reach P s ((h + w none)/2) (fst P Q w) ∧
    Cap.reach Q s ((h - w none)/2) (snd P Q w) := by
  constructor
  · rintro ⟨c,hc,hs,he⟩
    change P.V ⊕ Q.V → ℝ at c
    change (∑ i : P.V ⊕ Q.V, c i) = h at hs
    rw [Fintype.sum_sum_type] at hs
    have h₀ := (he none).trans (axis_sum P Q c)
    exact ⟨⟨fun i => c (.inl i),fun _ => hc _,by linarith only [hs,h₀],
      fun j => (he _).trans (left_sum P Q c j)⟩,
      ⟨fun i => c (.inr i),fun _ => hc _,by linarith only [hs,h₀],
      fun j => (he _).trans (right_sum P Q c j)⟩⟩
  rintro ⟨⟨a,ha,sa,ea⟩,⟨b,hb,sb,eb⟩⟩
  refine ⟨Sum.elim a b,?_,?_,?_⟩
  · rintro (i|j)
    · exact ha i
    exact hb j
  · change (∑ i : P.V ⊕ Q.V, Sum.elim a b i)=_
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sa,sb]
    ring
  intro j
  change Option (P.A ⊕ Q.A) at j
  rcases j with _|(j|k)
  · apply Eq.trans _ (axis_sum P Q (Sum.elim a b)).symm
    simp only [Sum.elim_inl,Sum.elim_inr,sa,sb]
    ring
  · exact (ea j).trans (left_sum P Q (Sum.elim a b) j).symm
  exact (eb k).trans (right_sum P Q (Sum.elim a b) k).symm

theorem left_mem (Q : Body) {x : Pt P} (hx : inside P n x) :
    inside (D P Q) n (pack P Q n x 0) := by
  change Cap.reach _ false _ _
  rw [slice,pack_none,fst_pack,snd_pack,Int.cast_natCast,
    show ((n:ℝ)+n)/2=n by ring,sub_self,zero_div]
  exact ⟨hx,by simpa only [Nat.cast_zero] using (show Cap.reach Q false ((0:ℕ):ℝ) 0 from inside_zero Q)⟩

theorem right_mem (P : Body) {y : Pt Q} (hy : inside Q n y) :
    inside (D P Q) n (pack P Q (-(n:ℤ)) 0 y) := by
  change Cap.reach _ false _ _
  rw [slice,pack_none,fst_pack,snd_pack,Int.cast_neg,Int.cast_natCast,
    show ((n:ℝ)- -n)/2=n by ring,add_neg_cancel,zero_div]
  exact ⟨by simpa only [Nat.cast_zero] using (show Cap.reach P false ((0:ℕ):ℝ) 0 from inside_zero P),hy⟩

theorem inside_iff (p : Quant P) (q : Quant Q) (n : ℕ) (w : Pt (D P Q)) :
    inside (D P Q) n w ↔ ∃ i j : ℕ,
      2*(i:ℤ) ≤ n+w none ∧ 2*(j:ℤ) ≤ n-w none ∧
      inside P i (fst P Q w) ∧ inside Q j (snd P Q w) := by
  change Cap.reach _ false _ _ ↔ _
  rw [slice,p.reach_iff,q.reach_iff]
  simp only [Cap.mode,Bool.false_eq_true,if_false]
  constructor
  · rintro ⟨⟨i,hi,hx⟩,⟨j,hj,hy⟩⟩
    refine ⟨i,j,?_,?_,hx,hy⟩
    · exact_mod_cast (show 2*(i:ℝ) ≤ n+w none by linarith only [hi])
    exact_mod_cast (show 2*(j:ℝ) ≤ n-w none by linarith only [hj])
  rintro ⟨i,j,hi,hj,hx,hy⟩
  have hi' : 2*(i:ℝ) ≤ n+w none := by exact_mod_cast hi
  have hj' : 2*(j:ℝ) ≤ n-w none := by exact_mod_cast hj
  exact ⟨⟨i,by linarith only [hi'],hx⟩,⟨j,by linarith only [hj'],hy⟩⟩

theorem left_proj (p : Quant P) (q : Quant Q) {w : Pt (D P Q)}
    (hw : inside (D P Q) n w) : inside P n (fst P Q w) := by
  obtain ⟨i,j,hi,hj,hx,_⟩ := (inside_iff p q _ _).mp hw
  exact p.enlarge (by omega) hx

theorem right_proj (p : Quant P) (q : Quant Q) {w : Pt (D P Q)}
    (hw : inside (D P Q) n w) : inside Q n (snd P Q w) := by
  obtain ⟨i,j,hi,hj,_,hy⟩ := (inside_iff p q _ _).mp hw
  exact q.enlarge (by omega) hy

theorem zero_mem (p : Quant P) (q : Quant Q) : inside (D P Q) 1 0 :=
  (inside_iff p q _ _).mpr ⟨0,0,by simp,by simp,inside_zero P,inside_zero Q⟩

theorem split_iff (p : Quant P) (q : Quant Q) (n : ℕ) (w : Pt (D P Q)) :
    inside (D P Q) n w ↔ ∃ a : ℕ, a ≤ 2*n ∧ w none = (a:ℤ)-n ∧
      inside P (a/2) (fst P Q w) ∧ inside Q ((2*n-a)/2) (snd P Q w) := by
  rw [inside_iff p q]
  constructor
  · rintro ⟨i,j,hi,hj,hx,hy⟩
    refine ⟨(w none+n).toNat,by omega,by omega,p.enlarge (by omega) hx,q.enlarge (by omega) hy⟩
  rintro ⟨a,ha,he,hx,hy⟩
  exact ⟨_,_,by omega,by omega,hx,hy⟩

end Persist.CentralJoin
