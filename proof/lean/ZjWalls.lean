import ZjCore

/-! Recover lattice thresholds directly from the unit facets of a
    Realizes witness. This eliminates a separate Quant input in amplification. -/
noncomputable section
namespace Persist.Joint.Trade.Threshold
open GeoJoin Finset CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

variable {P : Body}

lemma linear (f : Pt P →+ ℤ) (x : Pt P) :
    (f x:ℝ) = ∑ j,(x j:ℝ)*(f (Pi.single j 1):ℝ) := by
  have he : (∑ j, x j • (Pi.single j 1 : Pt P))=x := by
    funext i
    simp [sum_apply,Pi.single_apply]
  calc
    _ = (f (∑ j, x j • (Pi.single j 1 : Pt P)):ℝ) := by rw [he]
    _ = _ := by simp only [map_sum,map_zsmul,Int.cast_sum];simp

lemma on_weights (f : Pt P →+ ℤ) (w : P.V → ℝ) (x : Pt P)
    (he : ∀ j,(x j:ℝ)=∑ i,w i*node P i j) :
    (f x:ℝ) = ∑ i,w i*(f (P.mat i):ℝ) := by
  rw [linear (P:=P) f x]
  simp_rw [linear (P:=P) f (P.mat _),he,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [node,mul_assoc]

lemma value (v : P.V) (f : Pt P →+ ℤ) (hf : ∀ i, i≠v → f (P.mat i)=1)
    {h : ℝ} {x : Pt P} (w : P.V → ℝ) (hs : ∑ i,w i=h)
    (he : ∀ j,(x j:ℝ)=∑ i,w i*node P i j) :
    h-(f x:ℝ)=w v*(1-(f (P.mat v):ℝ)) := by
  rw [←hs,on_weights (P:=P) f w x he,←sum_sub_distrib,sum_eq_single_of_mem v (mem_univ _)]
  · ring
  intro i _ hi
  simp [hf i hi]

lemma mode_mul (s : Bool) (a b : ℝ) (hb : 0<b) :
    Cap.mode s (a*b) ↔ Cap.mode s a := by
  cases s
  · exact mul_nonneg_iff_of_pos_right hb
  exact mul_pos_iff_of_pos_right hb

lemma threshold (hw : UnitWalls P) (hc : Extension.Center P 1 0)
    (s : Bool) (h : ℝ) (x : Pt P) :
    Cap.reach P s h x ↔ ∃ m : ℕ, Cap.mode s (h-(m:ℝ)) ∧ inside P m x := by
  choose f hf hg using hw
  have hpos (i : P.V) : (0:ℝ) < 1 - f i (P.mat i) :=
    sub_pos.mpr (by exact_mod_cast hf i)
  obtain ⟨c,hc,hs,he⟩ := hc
  rw [Nat.cast_one] at hs
  have hz (j : P.A) : ∑ i,c i*node P i j=0 := by simpa using (he j).symm
  constructor
  · rintro ⟨w,hx,ht,hu⟩
    let A := insert (0:ℤ) (univ.image fun i => f i x)
    have ne : A.Nonempty := ⟨0,mem_insert_self ..⟩
    let k := A.max' ne
    have hk : 0≤k := le_max' _ _ (mem_insert_self ..)
    have hk' : Cap.mode s (h-(k:ℝ)) := by
      have hm : k ∈ A := max'_mem _ _
      rcases mem_insert.mp hm with e|ha
      · rw [e,Int.cast_zero,sub_zero,←ht]
        have hne : Nonempty P.V := by
          by_contra! hu
          simp at hs
        cases s
        · exact sum_nonneg fun i _ => hx i
        exact sum_pos (fun i _ => hx i) univ_nonempty
      obtain ⟨i,_,e⟩ := mem_image.mp ha
      rw [←e,value i (f i) (hg i) w ht hu,mode_mul _ _ _ (hpos i)]
      exact hx i
    let m := k.toNat
    have hm : (m:ℤ)=k := Int.toNat_of_nonneg hk
    let u : P.V → ℝ := fun i => w i + ((m:ℝ)-h)*c i
    have h₁ : ∑ i,u i=(m:ℝ) := by
      simp [u,sum_add_distrib,←mul_sum,ht,hs]
    have h₂ (j : P.A) : (x j:ℝ)=∑ i,u i*node P i j := by
      simp [u,add_mul,mul_assoc,sum_add_distrib,←mul_sum,hz,hu]
    refine ⟨m,by rwa [show (m:ℝ)=(k:ℝ) by exact_mod_cast hm],u,?_,h₁,h₂⟩
    intro i
    have hl : f i x ≤ (m:ℤ) := hm ▸ le_max' A _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
    have hn : (0:ℝ) ≤ m-(f i x:ℝ) := sub_nonneg.mpr (by exact_mod_cast hl)
    rw [value i (f i) (hg i) u h₁ h₂] at hn
    exact (mul_nonneg_iff_of_pos_right (hpos i)).mp hn
  rintro ⟨m,hm,w,hw,ht,hu⟩
  refine ⟨fun i => w i+(h-m)*c i,?_,?_,?_⟩
  · intro i
    cases s
    · exact add_nonneg (hw i) (mul_nonneg hm (hc i).le)
    exact add_pos_of_nonneg_of_pos (hw i) (mul_pos hm (hc i))
  · simp [sum_add_distrib,←mul_sum,ht,hs]
  intro j
  simp [add_mul,mul_assoc,sum_add_distrib,←mul_sum,hz,hu]

theorem from_realizes {d a : ℕ} (p : Realizes P d a) : Quant P :=
  ⟨p.1,p.2.1,((p.2.2.2.2.1 0).mpr rfl).imp (by
    intro w hw
    exact ⟨fun i => (hw.1 i).le,hw.2⟩),
    threshold p.2.2.2.1 ((p.2.2.2.2.1 0).mpr rfl)⟩

end Persist.Joint.Trade.Threshold
