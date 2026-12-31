import VsGeometry

noncomputable section
namespace Persist.Vertex
open GeoJoin Harmonic Harmonic.Face MvPolynomial Finset
open CentralJoin (Quant)
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

def inclP (P Q : Body) (v : P.V) : P.A ↪ (S P Q v).A :=
  ⟨Sum.inl,Sum.inl_injective⟩
def inclQ (P Q : Body) (v : P.V) : Q.A ↪ (S P Q v).A :=
  ⟨Sum.inr,Sum.inr_injective⟩
def liftP (P Q : Body) (v : P.V) : Form P →ₐ[ℝ] Form (S P Q v) := rename (inclP P Q v)
def liftQ (P Q : Body) (v : P.V) : Form Q →ₐ[ℝ] Form (S P Q v) := rename (inclQ P Q v)
def atP (P Q : Body) (v : P.V) : (S P Q v).A → Form P := Sum.elim X 0
def atQ (P Q : Body) (v : P.V) (x : Pt P) : (S P Q v).A → Form Q :=
  Sum.elim (fun i => C (x i:ℝ)) X
def dropP (P Q : Body) (v : P.V) : Form (S P Q v) →ₐ[ℝ] Form P := aeval (atP P Q v)
def dropQ (P Q : Body) (v : P.V) : Form (S P Q v) →ₐ[ℝ] Form Q := aeval (atQ P Q v 0)

variable (P Q : Body) (v : P.V)
lemma fixedP : Axis.Fixed (inclP P Q v) (atP P Q v) := fun _ => rfl
lemma fixedQ (x : Pt P) : Axis.Fixed (inclQ P Q v) (atQ P Q v x) := fun _ => rfl

lemma zeroP : Axis.ZeroOutside (inclP P Q v) (atP P Q v) := by
  rintro (i|_) h
  · exact (h ⟨i,rfl⟩).elim
  rfl

lemma zeroQ : Axis.ZeroOutside (inclQ P Q v) (atQ P Q v 0) := by
  rintro (i|j) h
  · simp [atQ]
  exact (h ⟨j,rfl⟩).elim

lemma outP : Axis.Outside (inclP P Q v) (atP P Q v) :=
  fun i h => ⟨0,(zeroP P Q v i h).trans (map_zero _).symm⟩

lemma outQ (x : Pt P) : Axis.Outside (inclQ P Q v) (atQ P Q v x) := by
  rintro (i|j) h
  · exact ⟨(x i:ℝ),rfl⟩
  exact (h ⟨j,rfl⟩).elim

lemma dropP_self (F : Form P) : dropP P Q v (liftP P Q v F) = F :=
  Axis.fixed_rename (fixedP P Q v) F

lemma dropQ_self (G : Form Q) : dropQ P Q v (liftQ P Q v G) = G :=
  Axis.fixed_rename (fixedQ P Q v 0) G

lemma dropP_other (G : Form Q) : dropP P Q v (liftQ P Q v G) = C (coeff 0 G) := by
  rw [dropP,liftQ,aeval_rename,show atP P Q v ∘ inclQ P Q v = 0 from rfl,
    aeval_zero,algebraMap_eq,constantCoeff_eq]

lemma dropQ_other (F : Form P) : dropQ P Q v (liftP P Q v F) = C (coeff 0 F) := by
  rw [dropQ,liftP,aeval_rename,show atQ P Q v 0 ∘ inclP P Q v = 0 by
    funext i;simp [atQ,inclP],aeval_zero,algebraMap_eq,constantCoeff_eq]

lemma eval_P (x : Pt P) (G : Form (S P Q v)) :
    eval (Stack.realAt x) (aeval (atP P Q v) G) =
    eval (Stack.realAt (Sum.elim x (0:Pt Q))) G := by
  rw [Face.eval_sub]
  congr 1
  apply congrArg (eval (σ:=(S P Q v).A) (R:=ℝ))
  funext i
  rcases i with _|_ <;> simp [atP,Stack.realAt]

lemma eval_Q (x : Pt P) (y : Pt Q) (G : Form (S P Q v)) :
    eval (Stack.realAt y) (aeval (atQ P Q v x) G) =
    eval (Stack.realAt (Sum.elim x y)) G := by
  rw [Face.eval_sub]
  congr 1
  apply congrArg (eval (σ:=(S P Q v).A) (R:=ℝ))
  funext i
  rcases i with _|_ <;> simp [atQ,Stack.realAt]

variable {P Q v} {s : Bool} {n j : ℕ}
theorem lift_piece (v : P.V) (q : Quant Q) {F : Form P}
    (hf : F ∈ Stack.piece (Growth.sites s P n) j) :
    liftP P Q v F ∈ Stack.piece (Growth.sites s (S P Q v) n) j := by
  refine ⟨IsHomogeneous.rename_isHomogeneous hf.1,?_⟩
  intro G hg hz
  change Moments.test G (rename (inclP P Q v) F)=0
  rw [Moments.symmetric,Axis.adjoint (fixedP P Q v) (outP P Q v) (Or.inr ⟨hf.1,hg⟩),
    Moments.symmetric]
  refine hf.2 _ ((Axis.degree (fixedP P Q v) (outP P Q v) G).trans hg) ?_
  intro a ha
  rw [eval_P]
  exact hz _ (site_P v q ha)

theorem liftP_mem (v : P.V) (q : Quant Q) {F : Form P} (hf : F ∈ part P n j) :
    liftP P Q v F ∈ part (S P Q v) n j := lift_piece (s:=false) v q hf

theorem liftQ_mem (v : P.V) (q : Quant Q) {G : Form Q} (hg : G ∈ part Q n j) :
    liftQ P Q v G ∈ part (S P Q v) n j := by
  refine ⟨IsHomogeneous.rename_isHomogeneous hg.1,?_⟩
  intro F hf hz
  change Moments.test F (rename (inclQ P Q v) G)=0
  rw [Moments.symmetric,Axis.adjoint (fixedQ P Q v (shift P v n)) (outQ P Q v (shift P v n))
    (Or.inr ⟨hg.1,hf⟩),Moments.symmetric]
  refine hg.2 _ ((Axis.degree (fixedQ P Q v (shift P v n)) (outQ P Q v (shift P v n)) F).trans hf) ?_
  intro y hy
  exact (eval_Q P Q v (shift P v n) y F).trans (hz _ (site_Q v q hy))

theorem dropP_mem (v : P.V) (q : Quant Q) {F : Form (S P Q v)}
    (hf : F ∈ part (S P Q v) n j) : dropP P Q v F ∈ part P n j := by
  refine ⟨Axis.hom (fixedP P Q v) (zeroP P Q v) hf.1,?_⟩
  intro G hg hz
  change Moments.test G (aeval (atP P Q v) F)=0
  rw [←Axis.adjoint (j:=j) (fixedP P Q v) (outP P Q v) (Or.inl (zeroP P Q v))]
  refine hf.2 _ ((totalDegree_rename_le ..).trans hg) ?_
  intro x hx
  rw [eval_rename]
  exact hz _ (project_P v q hx)

theorem dropQ_mem (v : P.V) (q : Quant Q) {F : Form (S P Q v)}
    (hf : F ∈ part (S P Q v) n j) : dropQ P Q v F ∈ part Q n j := by
  refine ⟨Axis.hom (fixedQ P Q v 0) (zeroQ P Q v) hf.1,?_⟩
  intro G hg hz
  change Moments.test G (aeval (atQ P Q v 0) F)=0
  rw [←Axis.adjoint (j:=j) (fixedQ P Q v 0) (outQ P Q v 0) (Or.inl (zeroQ P Q v))]
  refine hf.2 _ ((totalDegree_rename_le ..).trans hg) ?_
  intro x hx
  rw [eval_rename]
  exact hz _ (project_Q v q hx)

end Persist.Vertex
