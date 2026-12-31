import YrPay

/-! Transfer the forbidden subset condition through one layer.
The initial state records precisely the attainable weight zero. -/
noncomputable section
namespace Persist.Twelve.Read
open Finset
open scoped Classical
set_option maxHeartbeats 2100000

variable {σ : Type} [Fintype σ] {i : σ} {v : σ → ℕ}

def bad (c : σ → Shape) (v : σ → ℕ) (b : ℕ) : Prop :=
  ∃ z, z ≤ 12 ∧ b.testBit (12-z)=true ∧ path c v z

lemma path_empty (c : σ → Shape) (v : σ → ℕ) : path c v 0 :=
  ⟨0,v,zero_add _,pay_zero c,by rw [pay_zero,zero_add]⟩

lemma previous_hit (c : σ → Shape) (v : σ → ℕ) (b : ℕ)
    (hb : b.testBit 12=true) : bad c v b :=
  ⟨0,by decide,hb,path_empty c v⟩

lemma zero_bad (c : σ → Shape) (b : ℕ) : bad c 0 b ↔ b.testBit 12=true := by
  refine ⟨?_,previous_hit c _ b⟩
  rintro ⟨z,_,hb,x,y,_,hx,he⟩
  rw [pay_zero] at he
  rwa [show z=0 by omega,Nat.sub_zero] at hb

lemma init_bad (c : σ → Shape) (v : σ → ℕ) : bad c v 1 ↔ hit c v := by
  constructor
  · rintro ⟨z,hz,hb,hp⟩
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hb
    rw [show z=12 by omega] at hp
    exact hp
  exact fun h => ⟨12,le_rfl,by decide,h⟩

lemma move_bad (c : σ → Shape) (h : ∀ i,OK (c i)) (a b : ℕ) (hv : v i=0) :
    bad c (setAt v i a) b ↔ bad c v (advance (c i) a b) := by
  constructor
  · rintro ⟨z,hz,hb,hp⟩
    obtain ⟨k,u,hk,he,rfl,hu⟩ := (path_update c h a z hv).mp hp
    refine ⟨u,by omega,(advance_iff ..).mpr ⟨k,hk,he,by omega,?_⟩,hu⟩
    rw [Nat.sub_sub]
    exact hb
  rintro ⟨u,hu,hb,hp⟩
  obtain ⟨k,hk,he,hl,hb⟩ := (advance_iff ..).mp hb
  refine ⟨u+bill (c i) k,by omega,?_,(path_update c h a _ hv).mpr ⟨k,u,hk,he,rfl,hp⟩⟩
  rw [Nat.sub_sub] at hb
  exact hb

end Persist.Twelve.Read
