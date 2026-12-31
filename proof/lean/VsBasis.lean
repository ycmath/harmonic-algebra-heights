import VsMaps
import VsMass

noncomputable section
namespace Persist.Vertex
open GeoJoin Harmonic Finset MvPolynomial Growth
open CentralJoin (Quant)
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

variable {P Q : Body} {s : Bool} {n m i j : ℕ}

/-- Convolve one open or closed input with a closed one. -/
theorem mixed {F G : Form P}
    (hf : F ∈ Stack.piece (sites s P n) j) (hg : G ∈ part P m i) :
    G*F ∈ Stack.piece (sites s P (m+n)) (i+j) := by
  haveI := sites_finite s P n
  haveI := scene_finite P m
  rw [mul_comm,add_comm m n,add_comm i j,Stack.piece_mem]
  refine Moments.product ((Stack.piece_mem ..).mp hf) ((part_iff ..).mp hg) ?_
  intro x y
  exact ⟨⟨_,extend x.property y.property⟩,funext fun _ => Int.cast_add _ _⟩

def ordinary (P : Body) (s : Bool) (n j : ℕ) :
    Fin (rankJump P (sites s P n) j) → Form P :=
  haveI := sites_finite s P n
  haveI := Stack.piece_finite (sites s P n) j
  fun i => (Module.finBasisOfFinrankEq ℝ (Stack.piece (sites s P n) j)
    (Stack.rank P _ _) i).val

theorem ordinary_mem (P : Body) (s : Bool) (n j : ℕ) (i : Fin (rankJump P (sites s P n) j)) :
    ordinary P s n j i ∈ Stack.piece (sites s P n) j := by
  haveI := sites_finite s P n
  haveI := Stack.piece_finite (sites s P n) j
  exact (Module.finBasisOfFinrankEq ℝ (Stack.piece (sites s P n) j)
    (Stack.rank P _ _) i).property

theorem ordinary_ind (P : Body) (s : Bool) (n j : ℕ) :
    LinearIndependent ℝ (ordinary P s n j) := by
  haveI := sites_finite s P n
  haveI := Stack.piece_finite (sites s P n) j
  exact (Module.finBasisOfFinrankEq ℝ (Stack.piece (sites s P n) j)
    (Stack.rank P _ _)).linearIndependent.map' (Stack.piece (sites s P n) j).subtype
    (LinearMap.ker_eq_bot.mpr (Stack.piece (sites s P n) j).injective_subtype)

abbrev Fiber (P Q : Body) (s : Bool) (n j : ℕ) (z : Face.Left Q n j) :=
  Fin (rankJump P (sites s P (n-z.1.val)) (j-z.2.1.val))
abbrev Frame (P Q : Body) (s : Bool) (n j : ℕ) :=
  Σ z : Face.Left Q n j, Fiber P Q s n j z

variable (P Q : Body) [Nonempty Q.V] (v : P.V)
theorem frame_count (s : Bool) (n j : ℕ) :
    (PowerSeries.coeff n (predicted P Q s)).coeff j =
      (Fintype.card (Frame P Q s n j) : ℤ) := by
  rw [predicted,births,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ←Fin.sum_univ_eq_sum_range,Polynomial.finset_sum_coeff]
  rw [Fintype.card_sigma,Fintype.sum_sigma,Nat.cast_sum]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_sigma,Nat.cast_sum,Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  rw [Face.birth_series,Growth.model]
  simp [Fiber,Finset.sum_const]

def frame (s : Bool) (n j : ℕ) (u : Frame P Q s n j) : Form (S P Q v) :=
  liftQ P Q v (Face.first Q n j u.1) *
    liftP P Q v (ordinary P s (n-u.1.1.val) (j-u.1.2.1.val) u.2)

theorem frame_mem (q : Quant Q) (s : Bool) (n j : ℕ) (u : Frame P Q s n j) :
    frame P Q v s n j u ∈ Stack.piece (sites s (S P Q v) n) j := by
  obtain ⟨a,b⟩ := u
  have hi : Face.first Q n j a ∈ part Q a.1.val a.2.1.val := Flag.f_mem ..
  have hk := ordinary_mem P s (n-a.1.val) (j-a.2.1.val) b
  have h := mixed (lift_piece v q hk) (liftQ_mem v q hi)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ a.1.isLt),
    Nat.add_sub_of_le (Nat.le_of_lt_succ a.2.1.isLt)] at h
  exact h

omit [Nonempty Q.V] in
lemma value_P (x : P.A → ℝ) (y : Q.A → ℝ) (F : Form P) :
    eval (Sum.elim x y) (liftP P Q v F)=eval x F := by
  unfold liftP
  erw [eval_rename]
  rfl

omit [Nonempty Q.V] in
lemma value_Q (x : P.A → ℝ) (y : Q.A → ℝ) (G : Form Q) :
    eval (Sum.elim x y) (liftQ P Q v G)=eval y G := by
  unfold liftQ
  erw [eval_rename]
  rfl

theorem frame_ind (s : Bool) (n j : ℕ) : LinearIndependent ℝ (frame P Q v s n j) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h
  have hq : LinearIndependent ℝ (Face.first Q n j) :=
    (Flag.indep Q).comp (Face.restrict Q n j) (Face.restrict_inj Q n j)
  apply Face.double_ind (P:=Q) (Q:=P) (G:=fun z : Face.Left Q n j =>
    ordinary P s (n-z.1.val) (j-z.2.1.val)) hq (fun _ => ordinary_ind ..)
  intro y x
  have e := congrArg (eval (σ:=(S P Q v).A) (Sum.elim x y)) h
  simp only [map_sum,Face.eval_scalar (S P Q v),frame,map_mul,map_zero] at e
  refine Eq.trans ?_ e
  apply sum_congr rfl
  intro u _
  erw [value_Q P Q v x y,value_P P Q v x y]

end Persist.Vertex
