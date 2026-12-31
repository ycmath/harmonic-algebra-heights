import PersMinima
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Evaluation below the diagonal

Pull a polynomial back along the vertex matrix of a translated lattice body.
If the pullback has total degree at most n and is nonzero, the grid below a
maximal-degree monomial contains a nonzero evaluation by the combinatorial
Nullstellensatz. Its point is a sum of at most n (possibly repeated) vertices.
Padding by the origin puts it in the n-th lattice slice. No affine independence,
normality, rational presentation or intrinsic-dimension convention is needed.
-/
noncomputable section
namespace Persist
open GeoJoin MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 1500000

namespace Cone
variable {P : Body} {n m l : ℕ}

/-- At least one natural evaluation is nonzero within the total degree budget. -/
theorem witness {σ : Type} [Fintype σ] {B : MvPolynomial σ ℂ} (hB : B ≠ 0) :
    ∃ k : σ → ℕ, (∑ i, k i) ≤ B.totalDegree ∧ eval (fun i => (k i : ℂ)) B ≠ 0 := by
  have hne : B.support.Nonempty :=
    nonempty_iff_ne_empty.mpr (fun h => hB (support_eq_empty.mp h))
  obtain ⟨d,hd,hdeg⟩ := exists_mem_eq_sup B.support hne (fun s => s.sum (fun _ e => e))
  change B.totalDegree = d.sum (fun _ e => e) at hdeg
  let S (i : σ) := (range (d i + 1)).image (fun k : ℕ => (k : ℂ))
  have hc (i : σ) : d i < (S i).card := by
    unfold S
    rw [card_image_of_injective _ Nat.cast_injective, card_range]
    exact Nat.lt_succ_self _
  obtain ⟨s, hs, hv⟩ := combinatorial_nullstellensatz_exists_eval_nonzero B d
    (mem_support_iff.mp hd) hdeg S hc
  have hk (i : σ) : ∃ k : ℕ, k ≤ d i ∧ (k : ℂ) = s i := by
    obtain ⟨k, hk, he⟩ := mem_image.mp (hs i)
    exact ⟨k, Nat.le_of_lt_succ (mem_range.mp hk), he⟩
  choose k hk he using hk
  refine ⟨k, ?_, ?_⟩
  · rw [hdeg, Finsupp.sum_fintype _ _ (by simp)]
    exact sum_le_sum (fun i _ => hk i)
  · rwa [show (fun i => (k i : ℂ)) = s from funext he]

def matrix (P : Body) (j : P.A) : MvPolynomial P.V ℂ :=
  ∑ i, X i * C (P.mat i j : ℂ)

theorem matrix_degree (P : Body) (j : P.A) : (matrix P j).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le (fun i _ => (totalDegree_mul ..).trans ?_)
  rw [totalDegree_X,totalDegree_C]

def pull (P : Body) (F : MvPolynomial P.A ℂ) : MvPolynomial P.V ℂ :=
  ∑ d ∈ F.support, C (coeff d F) * ∏ j, matrix P j ^ d j

theorem pull_degree (F : MvPolynomial P.A ℂ) : (pull P F).totalDegree ≤ F.totalDegree := by
  apply totalDegree_finsetSum_le
  intro d hd
  have hle := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (by simp)] at hle
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finset_prod ..).trans ((sum_le_sum ?_).trans hle)
  intro j _
  exact (totalDegree_pow ..).trans
    ((Nat.mul_le_mul_left _ (matrix_degree P j)).trans_eq (Nat.mul_one _))

theorem pull_eval (F : MvPolynomial P.A ℂ) (c : P.V → ℂ) :
    eval c (pull P F) = eval (fun j => ∑ i, c i * (P.mat i j : ℂ)) F := by
  rw [eval_eq' _ F]
  simp only [pull,matrix,map_sum,map_mul,map_prod,map_pow,eval_C,eval_X]

def packet (P : Body) (k : P.V → ℕ) : Pt P :=
  fun j => ∑ i, (k i : ℤ) * P.mat i j

theorem packet_inside (hp : Join.Based P) (k : P.V → ℕ) (hk : (∑ i,k i) ≤ n) :
    inside P n (packet P k) := by
  apply Join.enlarge hp hk
  refine ⟨fun i => (k i : ℝ),fun _ => by positivity, by simp,?_⟩
  intro j
  simp [packet,node]

theorem extend_zero (hp : Join.Based P) {F : MvPolynomial P.A ℂ}
    (hf : F.totalDegree ≤ n)
    (hz : ∀ i : Scene P n, eval (fun j => (i.val j : ℂ)) F = 0)
    (x : Scene P m) : eval (fun j => (x.val j : ℂ)) F = 0 := by
  have he : pull P F = 0 := by
    by_contra hne
    obtain ⟨k,hk,he⟩ := witness hne
    have hh := hz ⟨packet P k,packet_inside hp k (hk.trans ((pull_degree F).trans hf))⟩
    apply he
    rw [pull_eval]
    simpa [packet] using hh
  obtain ⟨c,_,_,hx⟩ := x.property
  have hc : (fun j => (x.val j : ℂ)) =
      (fun j => ∑ i, (c i : ℂ) * (P.mat i j : ℂ)) := by
    funext j
    simpa [node] using congrArg (fun v : ℝ => (v : ℂ)) (hx j)
  rw [hc, ←pull_eval, he, map_zero]

theorem equal_ranks (hp : Join.Based P) (hl : l ≤ n) (hn : n ≤ m) :
    h P m l = h P n l := by
  let f (i : Scene P n) : Scene P m := ⟨i.val,Join.enlarge hp hn i.property⟩
  let L : degreeFiltration P m l →ₗ[ℂ] degreeFiltration P n l :=
    { toFun := fun u => ⟨fun i => u.val (f i),by
        obtain ⟨F,hF,he⟩ := u.property
        exact ⟨F,hF,fun i => he (f i)⟩⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    obtain ⟨F,hF,he⟩ := u.property
    have hz (i : Scene P n) : eval (fun j => (i.val j : ℂ)) F = 0 := by
      exact (he (f i)).trans (congrFun (congrArg Subtype.val hu) i)
    exact Subtype.ext (funext fun i => (he i).symm.trans (extend_zero hp (hF.trans hl) hz i))
  have hs : Function.Surjective L := by
    intro u
    obtain ⟨F,hF,he⟩ := u.property
    refine ⟨⟨fun i => eval (fun j => (i.val j : ℂ)) F,⟨F,hF,fun _ => rfl⟩⟩,?_⟩
    exact Subtype.ext (funext he)
  exact (LinearEquiv.ofBijective L ⟨hi,hs⟩).finrank_eq

end Cone

/-- On the associated graded rows the first difference in the dilation
index is supported inside j ≥ n. The polytope may be lower-dimensional. -/
theorem row_cone (P : GeoJoin.Body) [Nonempty P.V] (n j : ℕ) (hj : j < n) :
    (PowerSeries.coeff n (Reeve.binomialFactor 1 0 * grades P)).coeff j = 0 := by
  obtain ⟨v⟩ := (inferInstance : Nonempty P.V)
  have hp := Join.based_shift P v
  have hm := Join.models_shift (actual_grades P) (-P.mat v)
  cases n with
  | zero => omega
  | succ n =>
    rw [Reeve.binomialFactor,pow_zero,map_one,one_mul,pow_one,sub_mul,one_mul,
      map_sub,PowerSeries.coeff_succ_X_mul,Polynomial.coeff_sub,hm,hm,grade_eq,grade_eq,
      ehr,ehr,Cone.equal_ranks hp (show j ≤ n by omega) (Nat.le_succ _),
      Cone.equal_ranks hp (show j-1 ≤ n by omega) (Nat.le_succ _),sub_self]

end Persist
