import RaBase
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.WellKnown

/- Independent rank argument for both choices of interior. All polynomial
   spaces use the real filtration. No normality condition on the body. -/
noncomputable section
namespace Persist.Growth.Grid
open GeoJoin MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 1400000

private def slack (d n : ℕ) :
    {a : Fin d → ℕ // (∑ i,a i) ≤ n} ≃
      {b : Option (Fin d) → ℕ // (∑ i,b i) = n} where
  toFun a := ⟨fun j => Option.elim j (n - ∑ i,a.val i) a.val,by
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel a.property⟩
  invFun b := ⟨fun i => b.val (some i),by
    have hb := b.property
    rw [Fintype.sum_option] at hb
    exact (Nat.le_add_left _ _).trans (le_of_eq hb)⟩
  left_inv _ := rfl
  right_inv b := by
    apply Subtype.ext
    funext i
    rcases i with _|i
    · have hb := b.property
      rw [Fintype.sum_option] at hb
      exact Nat.sub_eq_of_eq_add hb.symm
    · rfl

theorem rank_poly (d n : ℕ) :
    Module.finrank ℝ (restrictTotalDegree (Fin d) ℝ n) = (d+n).choose d := by
  let s := {a : Fin d →₀ ℕ | (a.sum fun _ e => e) ≤ n}
  let g : s ≃ {a : Fin d → ℕ // (∑ i,a i) ≤ n} :=
    Finsupp.equivFunOnFinite.subtypeEquiv (by
      intro f
      change (f.sum fun _ e => e) ≤ n ↔ (∑ i,f i) ≤ n
      rw [Finsupp.sum_fintype _ _ (by simp)])
  let h := (g.trans (slack d n)).trans (Sym.equivNatSumOfFintype (Option (Fin d)) n).symm
  letI := Fintype.ofEquiv _ h.symm
  exact (Module.finrank_eq_card_basis (basisRestrictSupport ℝ s)).trans (by
    rw [Fintype.card_congr h, Sym.card_sym_eq_choose,Fintype.card_option,
      Fintype.card_fin,show d+1+n-1=d+n by omega, Nat.choose_symm_add])

variable {σ τ : Type} [Fintype σ] [Fintype τ]

/-- Total-degree interpolation on the full simplex of grid arguments. -/
theorem witness {B : MvPolynomial σ ℝ} (hB : B ≠ 0) :
    ∃ k : σ → ℕ, (∑ i, k i) ≤ B.totalDegree ∧ eval (fun i => (k i : ℝ)) B ≠ 0 := by
  have hne : B.support.Nonempty :=
    nonempty_iff_ne_empty.mpr (fun h => hB (support_eq_empty.mp h))
  obtain ⟨d,hd,hdeg⟩ := exists_mem_eq_sup B.support hne (fun s => s.sum (fun _ e => e))
  change B.totalDegree = d.sum (fun _ e => e) at hdeg
  let S (i : σ) := (range (d i + 1)).image (fun k : ℕ => (k : ℝ))
  have hc (i : σ) : d i < (S i).card := by
    unfold S
    rw [card_image_of_injective _ Nat.cast_injective, card_range]
    exact Nat.lt_succ_self _
  obtain ⟨s, hs, hv⟩ := combinatorial_nullstellensatz_exists_eval_nonzero B d
    (mem_support_iff.mp hd) hdeg S hc
  have hk (i : σ) : ∃ k : ℕ, k ≤ d i ∧ (k : ℝ) = s i := by
    obtain ⟨k, hk, he⟩ := mem_image.mp (hs i)
    exact ⟨k, Nat.le_of_lt_succ (mem_range.mp hk), he⟩
  choose k hk he using hk
  refine ⟨k, ?_, ?_⟩
  · rw [hdeg, Finsupp.sum_fintype _ _ (by simp)]
    exact sum_le_sum (fun i _ => hk i)
  · rwa [show (fun i => (k i : ℝ)) = s from funext he]

theorem pull (L : (σ → ℝ) →ₗ[ℝ] (τ → ℝ)) (b : τ → ℝ)
    (F : MvPolynomial τ ℝ) :
    ∃ G : MvPolynomial σ ℝ, G.totalDegree ≤ F.totalDegree ∧
      ∀ x, eval x G = eval (L x+b) F := by
  let A (j : τ) : MvPolynomial σ ℝ :=
    (∑ i : σ, X i * C (L (Pi.single i 1) j)) + C (b j)
  have ha (j : τ) : (A j).totalDegree ≤ 1 := by
    refine (totalDegree_add ..).trans (max_le ?_ (by simp))
    refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul ..).trans ?_
    simp
  have he (x : σ → ℝ) (j : τ) : eval x (A j) = (L x+b) j := by
    have hx : ∑ i : σ, x i • (Pi.single i 1 : σ → ℝ) = x := by
      funext k
      simp [sum_apply, Pi.single_apply]
    have hz := congrArg (fun y => L y j) hx
    simp only [map_sum, map_smul,sum_apply,Pi.smul_apply,smul_eq_mul] at hz
    simp only [A,map_add,map_sum,map_mul,eval_X,eval_C,Pi.add_apply,hz]
  refine ⟨∑ d ∈ F.support, C (coeff d F) * ∏ j,A j ^ d j,?_,?_⟩
  · apply totalDegree_finsetSum_le
    intro d hd
    have hle := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (by simp)] at hle
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C,zero_add]
    refine (totalDegree_finset_prod ..).trans ((sum_le_sum ?_).trans hle)
    intro j _
    exact (totalDegree_pow ..).trans
      ((Nat.mul_le_mul_left _ (ha j)).trans_eq (Nat.mul_one _))
  · intro x
    rw [eval_eq' _ F]
    simp only [map_sum,map_mul,map_prod,map_pow,eval_C,he]

end Persist.Growth.Grid
