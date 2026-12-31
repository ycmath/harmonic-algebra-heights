import UkLow

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

def Band (d k : ℕ) (P : Pol) : Prop := TailBand d P ∧ (0<k → P=0)
lemma band_zero (d k : ℕ) : Band d k 0 := ⟨by simp [TailBand],fun _=>rfl⟩
lemma Band.add {d k : ℕ} {P Q : Pol} (h : Band d k P) (g : Band d k Q) :
    Band d k (P+Q) := by
  refine ⟨fun i hi => ?_,fun e => by rw [h.2 e,g.2 e,zero_add]⟩
  rw [Polynomial.coeff_add,h.1 i hi,g.1 i hi,zero_add]

lemma Band.smul {d k : ℕ} {P : Pol} (h : Band d k P) (z : ℤ) :
    Band d k (z • P) := by
  refine ⟨fun i hi => ?_,fun e => by rw [h.2 e,smul_zero]⟩
  rw [Polynomial.coeff_smul,h.1 i hi,smul_zero]

lemma silent.add {k : ℕ} {t u : Trace} (h : silent k t) (g : silent k u) :
    silent k (t+u) := by
  intro i hi l
  change cf i (t.2.2 + u.2.2) = 0
  rw [map_add,h i hi l,g i hi l,zero_add]

lemma silent.smul {k : ℕ} {t : Trace} (h : silent k t) (z : ℤ) :
    silent k (z • t) := by
  intro i hi l
  change cf i (z • t.2.2) = 0
  rw [map_zsmul,h i hi l,smul_zero]

def Changes (V : Submodule ℤ Trace) (d k : ℕ) : Submodule ℤ Pol where
  carrier := {p | ∃ t ∈ V, t.1=0 ∧ Band d k t.2.1 ∧ silent k t ∧
        cf (k+1) t.2.2 = ((k+1:ℕ):Pol)*p}
  zero_mem' := ⟨0,V.zero_mem,rfl,band_zero _ _,by simp [silent],by simp⟩
  add_mem' := by
    rintro p q₀ ⟨t,ht,hm,hb,hs,he⟩ ⟨u,hu,um,ub,us,ue⟩
    refine ⟨t+u,V.add_mem ht hu,?_,hb.add ub,hs.add us,?_⟩
    · change t.1+u.1=0;rw [hm,um,zero_add]
    change cf (k+1) (t.2.2+u.2.2)=_
    rw [map_add,he,ue,mul_add]
  smul_mem' := by
    rintro z p ⟨t,ht,hm,hb,hs,he⟩
    refine ⟨z • t,V.smul_mem z ht,?_,hb.smul z,hs.smul z,?_⟩
    · change z • t.1=0;rw [hm,smul_zero]
    change cf (k+1) (z • t.2.2)=_
    rw [map_zsmul,he,mul_smul_comm]

def TailChanges (V : Submodule ℤ Trace) : Submodule ℤ Pol where
  carrier := {p | ∃ t ∈ V, t.1=0 ∧ t.2.1=p ∧ silent 1 t}
  zero_mem' := ⟨0,V.zero_mem,rfl,rfl,by simp [silent]⟩
  add_mem' := by
    rintro p q₀ ⟨t,ht,hm,rfl,hs⟩ ⟨u,hu,um,rfl,us⟩
    exact ⟨t+u,V.add_mem ht hu,show t.1+u.1=0 by rw [hm,um,zero_add],rfl,hs.add us⟩
  smul_mem' := by
    rintro z p ⟨t,ht,hm,rfl,hs⟩
    exact ⟨z • t,V.smul_mem z ht,show z • t.1=0 by rw [hm,smul_zero],rfl,hs.smul z⟩

end Persist.Horizon.Book
