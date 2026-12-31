import DaAxis
import DaGrid

noncomputable section
namespace Persist.CentralJoin
open GeoJoin Harmonic Harmonic.Face Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 225000

variable {P Q : Body} {n j : ℕ}

abbrev axis (P Q : Body) : Form (D P Q) := Face.term P Q

/-- A sufficient generating family at height n+1. The second and third
summands split off a factor of height one, in degree one or two. -/
def packet (P Q : Body) (n j : ℕ) : Set (Form (D P Q)) :=
  {T | (∃ a b i k, a+b=n+1 ∧ i+k=j ∧ ∃ F ∈ part P a i, ∃ G ∈ part Q b k,
          T=left P Q F * right P Q G) ∨
       (∃ k, k+1=j ∧ ∃ F ∈ part (D P Q) n k, T=axis P Q * F) ∨
       (∃ k, k+2=j ∧ ∃ F ∈ part (D P Q) n k, T=axis P Q ^ 2 * F)}

lemma packet_mem (p : Quant P) (q : Quant Q) {T : Form (D P Q)}
    (ht : T ∈ packet P Q n j) : T ∈ part (D P Q) (n+1) j := by
  rcases ht with ⟨a,b,i,k,ha,hi,F,hf,G,hg,rfl⟩ | ⟨k,rfl,F,hf,rfl⟩ | ⟨k,rfl,F,hf,rfl⟩
  · have h := part_mul (left_part Q hf) (right_part P hg)
    rw [ha,hi] at h
    exact h
  · simpa only [add_comm 1 n,add_comm 1 k] using part_mul (unit_part p q) hf
  simpa only [add_comm 1 n,add_comm 2 k] using part_mul (square_part p q) hf

variable (P Q) [Nonempty P.V]
lemma cell_packet (n j : ℕ) (i : Cell P Q (n+1) j) :
    cell P Q (n+1) j i ∈ packet P Q n j := by
  obtain ⟨i,k⟩ := i
  have hi : first P (n+1) j i ∈ part P i.1.val i.2.1.val := Flag.f_mem ..
  have hk : second P Q (n+1) j i k ∈ part Q (n+1-i.1.val) (j-i.2.1.val) := ordinary_mem ..
  exact Or.inl ⟨_,_,_,_,Nat.add_sub_of_le (Nat.le_of_lt_succ i.1.isLt),
    Nat.add_sub_of_le (Nat.le_of_lt_succ i.2.1.isLt),_,hi,_,hk,rfl⟩

/-- A single zero-based recursion includes both axis powers and
requires no assumption on n beyond the successor in the target. -/
def frameType (P Q : Body) (n : ℕ) : ℕ → Type
  | 0 => Cell P Q (n+1) 0
  | 1 => Cell P Q n 0 ⊕ Cell P Q (n+1) 1
  | j+2 => (Fin (Face.rank (D P Q) n j) ⊕ Cell P Q n (j+1)) ⊕ Cell P Q (n+1) (j+2)

instance frameFinite (P Q : Body) (n j : ℕ) : Fintype (frameType P Q n j) := by
  match j with
  | 0 | 1 | _+2 => unfold frameType;infer_instance

def frame (n : ℕ) : (j : ℕ) → frameType P Q n j → Form (D P Q)
  | 0 => cell P Q (n+1) 0
  | 1 => stack P Q (n+1) 1 (cell P Q n 0)
  | j+2 => stack P Q (n+1) (j+2) (stack P Q n (j+1) (ordinary (D P Q) n j))

theorem frame_ind (n j : ℕ) : LinearIndependent ℝ (frame P Q n j) := by
  match j with
  | 0 => exact cell_ind P Q (n+1) 0
  | 1 => exact stack_ind P Q (n+1) 1 (cell_ind P Q n 0)
  | j+2 => exact stack_ind P Q (n+1) (j+2) (stack_ind P Q n (j+1) (ordinary_ind (D P Q) n j))

theorem frame_packet (n j : ℕ) (i : frameType P Q n j) :
    frame P Q n j i ∈ packet P Q n j := by
  match j with
  | 0 => exact cell_packet P Q n 0 i
  | 1 =>
    change Cell P Q n 0 ⊕ Cell P Q (n+1) 1 at i
    rcases i with x|y
    · exact Or.inr (Or.inl ⟨0,rfl,_,cell_mem P Q n 0 x,rfl⟩)
    exact cell_packet P Q n 1 y
  | j+2 =>
    change (Fin (Face.rank (D P Q) n j) ⊕ Cell P Q n (j+1)) ⊕ Cell P Q (n+1) (j+2) at i
    rcases i with (x|y)|z
    · refine Or.inr (Or.inr ⟨j,rfl,_,ordinary_mem (D P Q) n j x,?_⟩)
      change axis P Q * (axis P Q * _) = _
      rw [pow_two,mul_assoc]
    · exact Or.inr (Or.inl ⟨j+1,rfl,_,cell_mem P Q n (j+1) y,rfl⟩)
    exact cell_packet P Q n (j+2) z

end Persist.CentralJoin
