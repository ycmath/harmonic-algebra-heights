import UaForms
import UlLanes

/-! Expand a finite product at a fixed cost. The finite box is uniform
in the axis, so a filtered count is transported by coordinate coercion. -/
noncomputable section
namespace Persist.Horizon.Book
open Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

abbrev Grid (σ : Type) (d : ℕ) := σ → Fin (bound d)
variable {σ : Type} {d : ℕ}

def expand (v : Grid σ d) : σ → ℕ := fun i => (v i).val

lemma expand_injective : Function.Injective (expand (σ := σ) (d := d)) := by
  intro x y h
  funext i
  exact Fin.ext (congrFun h i)

variable [Fintype σ]

lemma grid_count (d : ℕ) (P : (σ → ℕ) → Prop) [DecidablePred P]
    (hP : ∀ x, P x → size x ≤ 2*d) :
    (∑ v : Grid σ d, if P (expand v) then (1 : ℤ) else 0) =
      (Nat.card {x : σ → ℕ // P x} : ℤ) := by
  let f : {v : Grid σ d // P (expand v)} → {x : σ → ℕ // P x} :=
    fun v => ⟨expand v.val,v.property⟩
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (expand_injective (congrArg Subtype.val h))
  have hs : Function.Surjective f := by
    rintro ⟨x,hx⟩
    have hb (i : σ) : x i < bound d := by
      have ht : x i ≤ size x := single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have hh := hP x hx
      unfold bound
      omega
    exact ⟨⟨fun i => ⟨x i,hb i⟩,hx⟩,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),Nat.card_eq_fintype_card,
    Fintype.card_subtype,card_filter]
  simp

omit [Fintype σ] in
lemma grid_mono (s : Finset σ) (a b : σ → ℕ) :
    (∏ i ∈ s, mono (a i) (b i)) = mono (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,sum_insert hi,ih,mono_mul]

def bundle (d : ℕ) (cost : (σ → ℕ) → ℕ) : PS :=
  ∑ v : Grid σ d, mono (cost (expand v)) (size (expand v))

lemma bundle_prod (d : ℕ) (f : σ → ℕ → ℕ) :
    bundle d (fun v => ∑ i, f i (v i)) = ∏ i, partialAxis d (f i) := by
  have he (i : σ) : partialAxis d (f i) =
      ∑ j : Fin (bound d), mono (f i j.val) j.val :=
    (Fin.sum_univ_eq_sum_range (fun j => mono (f i j) j) (bound d)).symm
  simp only [he]
  rw [Fintype.prod_sum]
  unfold bundle
  refine sum_congr rfl (fun v _ => ?_)
  exact (grid_mono univ (fun i => f i (v i).val) (expand v)).symm

lemma slack_count (d j : ℕ) (cost : (σ → ℕ) → ℕ)
    (hb : ∀ x, size x ≤ 2*cost x) :
    (cf d (factor 1 0 * bundle d cost)).coeff j =
      (Nat.card {x : σ → ℕ // cost x ≤ d ∧ size x = j} : ℤ) := by
  rw [bundle,mul_sum,map_sum,Polynomial.finset_sum_coeff,
    ← grid_count d _ (fun x h => (hb x).trans (Nat.mul_le_mul_left _ h.1))]
  refine sum_congr rfl (fun v _ => ?_)
  rw [slack_mono]
  by_cases hv : cost (expand v) ≤ d
  · simp [hv,q,Polynomial.coeff_X_pow,eq_comm]
  simp [hv]

variable [cap : Scale]

lemma regular_cut (t : Data) (s : Bool) (d : ℕ) :
    Same d (bundle d (pay (coin t s))) (∏ i, laneSeries (coin t s i)) := by
  change Same d (bundle d (fun v => ∑ i, bill (coin t s i) (v i))) _
  rw [bundle_prod d (fun i => bill (coin t s i))]
  exact Same.prod univ _ _ (fun i => lane_cut d _ (coin_ok ..))

def each (t : Data) (s : Bool) : Ax t → ℕ → ℕ
  | none => Horizon.take s
  | some i => bill (coin t s i)

lemma charge_eq (t : Data) (s : Bool) :
    charge t s = fun v => ∑ i, each t s i (v i) := by
  funext v
  rw [Fintype.sum_option]
  rfl

lemma total_cut (t : Data) (s : Bool) (d : ℕ) :
    Same d (bundle d (charge t s)) (tilt s * ∏ i, laneSeries (coin t s i)) := by
  rw [charge_eq,bundle_prod d (each t s),Fintype.prod_option]
  exact (tilt_cut d s).mul (Same.prod univ _ _ (fun i => lane_cut d _ (coin_ok ..)))

end Persist.Horizon.Book
