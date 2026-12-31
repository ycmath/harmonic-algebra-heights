import VsWeights

noncomputable section
namespace Persist.Vertex
open GeoJoin Finset Growth
open CentralJoin (Quant)
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

variable {P Q : Body} {s : Bool} {n m : ℕ} {x : Pt P} {y : Pt Q}

/-- A closed site on Q can be added to either kind of P-site. In the
open case, the old vertex has positive spare weight. -/
theorem site_port (v : P.V) (q : Quant Q) (hx : sites s P n x) (hy : inside Q m y) :
    sites s (S P Q v) (n+m) (port P Q v m x y) := by
  obtain ⟨a,ha,sa,ea⟩ := (Cap.site_reach ..).mp hx
  obtain ⟨b,hb,sb,eb⟩ := (q.reach_iff s (a v+m) y).mpr
    ⟨m,by rw [add_sub_cancel_right];exact ha v,hy⟩
  let c : (S P Q v).V → ℝ := Sum.elim (fun i : Other (P:=P) v => a i.val) b
  have hc : restore P v (fun i => c (.inl i)) ((∑ j : Q.V,c (.inr j))-m)=a := by
    funext i
    by_cases e : i=v
    · subst i
      rw [restore_at]
      exact (show (∑ j,b j)-(m:ℝ)=a v by rw [sb,add_sub_cancel_right])
    exact restore_out P v _ _ ⟨i,e⟩
  obtain ⟨hs,he⟩ := shifted_weights P Q v c m
  rw [hc,sa] at hs
  rw [hc] at he
  refine (Cap.site_reach ..).mpr ⟨c,?_,?_,?_⟩
  · rintro (i|j)
    · exact ha i.val
    exact hb j
  · rw [Nat.cast_add];linarith only [hs]
  rintro (i|j)
  · apply Eq.trans _ (he i)
    change (((x + shift P v m) i:ℤ):ℝ) = _
    rw [Pi.add_apply,Int.cast_add,ea]
  exact (eb j).trans (right_sum P Q v c j).symm

theorem split_site (v : P.V) (q : Quant Q) {z : Pt (S P Q v)}
    (hz : sites s (S P Q v) n z) :
    ∃ m : ℕ, m ≤ n ∧ sites s P (n-m) (fst P Q v z - shift P v m) ∧
      inside Q m (snd P Q v z) := by
  obtain ⟨c,hc,hs,he⟩ := (Cap.site_reach ..).mp hz
  let r : ℝ := ∑ j : Q.V,c (.inr j)
  have hy : Cap.reach Q s r (snd P Q v z) :=
    ⟨fun j => c (.inr j),fun _ => hc _,rfl,fun k => (he _).trans (right_sum P Q v c k)⟩
  obtain ⟨m,hm,hb⟩ := (q.reach_iff s r _).mp hy
  let a := restore P v (fun i => c (.inl i)) (r-m)
  have ha (i) : Cap.mode s (a i) := by
    by_cases e : i=v
    · subst i;rw [show a v = r-m from restore_at ..];exact hm
    rw [show a i = c (.inl ⟨i,e⟩) from restore_out P v _ _ ⟨i,e⟩]
    exact hc _
  obtain ⟨sa,ea⟩ := shifted_weights P Q v c m
  rw [hs] at sa
  have le : m ≤ n := by
    have h : 0 ≤ (n:ℝ)-m := sa ▸ (sum_nonneg (s:=univ) (fun i _ => Cap.mode_nonneg (ha i)))
    exact_mod_cast sub_nonneg.mp h
  refine ⟨m,le,(Cap.site_reach ..).mpr ⟨a,ha,?_,?_⟩,hb⟩
  · rw [Nat.cast_sub le]
    exact sa
  intro i
  rw [Pi.sub_apply,Int.cast_sub]
  exact sub_eq_iff_eq_add.mpr ((he _).trans (ea i).symm)

theorem site_iff (v : P.V) (q : Quant Q) (s : Bool) (n : ℕ) (z : Pt (S P Q v)) :
    sites s (S P Q v) n z ↔ ∃ m : ℕ, m ≤ n ∧
      sites s P (n-m) (fst P Q v z - shift P v m) ∧ inside Q m (snd P Q v z) := by
  refine ⟨split_site v q,?_⟩
  rintro ⟨m,hm,hx,hy⟩
  have h := site_port v q hx hy
  rwa [repack,Nat.sub_add_cancel hm] at h

theorem site_P (v : P.V) (q : Quant Q) (hx : sites s P n x) :
    sites s (S P Q v) n (Sum.elim x 0) := by
  simpa only [Nat.add_zero,port_zero] using site_port v q hx (inside_zero Q)

theorem site_Q (v : P.V) (q : Quant Q) (hy : inside Q n y) :
    inside (S P Q v) n (Sum.elim (shift P v n) y) := by
  have h := site_port (s:=false) v q (inside_zero P) hy
  rw [zero_add,port,zero_add] at h
  exact h

theorem project_P (v : P.V) (q : Quant Q) {z : Pt (S P Q v)}
    (hz : inside (S P Q v) n z) : inside P n (fst P Q v z) := by
  obtain ⟨m,hm,hx,-⟩ := split_site (s:=false) v q hz
  have h := inside_add (P:=P) (i:=n-m) hx (shift_mem P v m)
  rwa [Nat.sub_add_cancel hm,sub_add_cancel] at h

theorem project_Q (v : P.V) (q : Quant Q) {z : Pt (S P Q v)}
    (hz : inside (S P Q v) n z) : inside Q n (snd P Q v z) := by
  obtain ⟨m,hm,-,hy⟩ := split_site (s:=false) v q hz
  exact q.enlarge hm hy

end Persist.Vertex
