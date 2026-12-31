import JoinBase

/-! Homogeneous sections of the free join. -/
noncomputable section
namespace GeoJoin
open Finset
open scoped Classical
set_option maxHeartbeats 2000000

variable {P Q : Body} {i j n m : ℕ}

theorem inside_zero (P : Body) : inside P 0 0 := by
  exact ⟨fun _ => 0,fun _ => le_rfl,by simp,by simp⟩

theorem inside_add {a b : Pt P} (ha : inside P i a) (hb : inside P j b) :
    inside P (i+j) (a+b) := by
  obtain ⟨u,hu,hs,he⟩ := ha
  obtain ⟨w,hw,ht,hf⟩ := hb
  refine ⟨fun k => u k + w k, fun k => add_nonneg (hu k) (hw k), ?_, ?_⟩
  · rw [sum_add_distrib,hs,ht,Nat.cast_add]
  · intro k
    simp only [Pi.add_apply,Int.cast_add,he,hf,add_mul,sum_add_distrib]

theorem inside_sum {f : Fin n → Pt P} (hf : ∀ i, inside P 1 (f i)) :
    inside P n (∑ i, f i) := by
  induction n with
  | zero => simpa using inside_zero P
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simpa only [add_comm 1 n] using inside_add (hf 0) (ih (fun i => hf i.succ))

theorem inside_point {P Q : Body} {i j : ℕ} {a : Pt P} {b : Pt Q}
    (ha : inside P i a) (hb : inside Q j b) :
    inside (fuse P Q) (i+j) (point P Q i a b) := by
  obtain ⟨u,hu,hs,he⟩ := ha
  obtain ⟨v,hv,ht,hf⟩ := hb
  refine ⟨Sum.elim u v, ?_, ?_, ?_⟩
  · rintro (k|k)
    · exact hu k
    · exact hv k
  · change (∑ k : P.V ⊕ Q.V, Sum.elim u v k) = _
    simp [Fintype.sum_sum_type,hs,ht]
  · intro k
    change Option (P.A ⊕ Q.A) at k
    change _ = ∑ s : P.V ⊕ Q.V, Sum.elim u v s * node (fuse P Q) s k
    rcases k with _|(_|_) <;> simp [Fintype.sum_sum_type,point,node,fuse,hs,he,hf]

theorem split_point {x : Pt (fuse P Q)} (hx : inside (fuse P Q) n x) :
    ∃ (i : ℕ) (a : Pt P) (b : Pt Q),
     i ≤ n ∧ inside P i a ∧ inside Q (n-i) b ∧ point P Q i a b = x := by
  obtain ⟨w,hw,hs,he⟩ := hx
  change P.V ⊕ Q.V → ℝ at w
  change (∑ i : P.V ⊕ Q.V, w i) = _ at hs
  rw [Fintype.sum_sum_type] at hs
  have h0 := he none
  simp [node,fuse,Fintype.sum_sum_type] at h0
  have hpos : 0 ≤ x none := by
    have hh : 0 ≤ (x none : ℝ) := h0.symm ▸ sum_nonneg (fun i _ => hw (Sum.inl i))
    exact_mod_cast hh
  have hle : x none ≤ (n : ℤ) := by
    have hh : (x none : ℝ) ≤ n := by
      rw [h0,←hs]
      exact le_add_of_nonneg_right (sum_nonneg fun i _ => hw _)
    exact_mod_cast hh
  let i := (x none).toNat
  have hi : (i : ℤ) = x none := Int.toNat_of_nonneg hpos
  have hi' : (i : ℝ) = (x none : ℝ) := by exact_mod_cast hi
  have hin : i ≤ n := by omega
  refine ⟨i, (fun j => x (some (.inl j))), (fun k => x (some (.inr k))), hin, ?_, ?_, ?_⟩
  · refine ⟨fun j => w (.inl j),fun j => hw _,(hi'.trans h0).symm,?_⟩
    intro j
    simpa [Fintype.sum_sum_type,node,fuse] using he (some (.inl j))
  · refine ⟨fun j => w (.inr j),fun j => hw _,?_,?_⟩
    · rw [Nat.cast_sub hin,hi',h0]
      linarith only [hs]
    intro j
    simpa [Fintype.sum_sum_type,node,fuse] using he (some (.inr j))
  · funext k
    change Option (P.A ⊕ Q.A) at k
    rcases k with _|(_|_)
    · exact hi
    · rfl
    · rfl

def assemble (P Q : Body) (n : ℕ)
    (s : Σ i : Fin (n+1), Scene P i.val × Scene Q (n-i.val)) : Scene (fuse P Q) n :=
  ⟨point P Q s.1.val s.2.1.val s.2.2.val, by
    have h := inside_point s.2.1.property s.2.2.property
    rwa [Nat.add_sub_of_le (Nat.le_of_lt_succ s.1.isLt)] at h⟩

theorem assemble_bijective (P Q : Body) (n : ℕ) : Function.Bijective (assemble P Q n) := by
  constructor
  · rintro ⟨i,a,b⟩ ⟨j,c,d⟩ h
    have hh := congrArg Subtype.val h
    have hij : i = j := by
      have h' : (i.val : ℤ) = j.val := congrFun hh none
      exact Fin.ext (by exact_mod_cast h')
    subst j
    have hac : a = c := Subtype.ext (funext fun k => congrFun hh (some (.inl k)))
    have hbd : b = d := Subtype.ext (funext fun k => congrFun hh (some (.inr k)))
    rw [hac,hbd]
  · rintro ⟨x,hx⟩
    obtain ⟨i,a,b,hi,ha,hb,he⟩ := split_point hx
    exact ⟨⟨⟨i,Nat.lt_succ_of_le hi⟩,⟨a,ha⟩,⟨b,hb⟩⟩,Subtype.ext he⟩

def sections (P Q : Body) (n : ℕ) :
    Scene (fuse P Q) n ≃ (Σ i : Fin (n+1), Scene P i.val × Scene Q (n-i.val)) :=
  (Equiv.ofBijective (assemble P Q n) (assemble_bijective P Q n)).symm

@[simp] theorem sections_symm_apply (P Q : Body) (n : ℕ)
    (s : Σ i : Fin (n+1), Scene P i.val × Scene Q (n-i.val)) :
    ((sections P Q n).symm s).val = point P Q s.1.val s.2.1.val s.2.2.val := rfl

end GeoJoin
