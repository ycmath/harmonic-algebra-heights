import JoinGeoBasic
import JoinModel

noncomputable section
namespace GeoJoin
open Finset Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
variable {n j k d m L : ℕ}

variable {P : Body} {A : Code P}

def column (n : ℕ) (F : Poly P) (x : Scene P n) : ℂ := read P x.val F

theorem in_stage {F : Poly P} (h : F.totalDegree ≤ L) :
    column n F ∈ degreeFiltration P n L := ⟨F,h,fun _ => rfl⟩

theorem lower_ind {A : Code P} {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    (ind : LinearIndependent ℂ A.sym)
    (p : ι → A.I) (hp : Function.Injective p)
    (r : ι → Module.Dual ℂ V)
    (hr : ∀ i : ι, ∀ y : A.D, ∃ f : V, ∀ k : ι,
      A.ord (p i) ≤ A.ord (p k) →
      r k f = if A.ord (p i) = A.ord (p k) then A.sym (p k) y else 0) :
    LinearIndependent ℂ r := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  by_contra hn
  let s : Finset ι := univ.filter (fun i => c i ≠ 0)
  have ha : a ∈ s := mem_filter.mpr ⟨mem_univ _,hn⟩
  obtain ⟨i, hi, hmin⟩ := exists_min_image s (fun j => A.ord (p j)) ⟨a,ha⟩
  let d (k : ι) := if A.ord (p i) = A.ord (p k) then c k else 0
  have he : (∑ k, d k • A.sym (p k)) = 0 := by
    funext y
    obtain ⟨f,hf⟩ := hr i y
    have h0 := congrArg (fun g : Module.Dual ℂ V => g f) hc
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h0
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    refine (sum_congr rfl ?_).trans h0
    intro k _
    by_cases hk : c k = 0
    · simp [d,hk]
    have hle := hmin k (mem_filter.mpr ⟨mem_univ _,hk⟩)
    rw [hf k hle]
    unfold d
    split <;> simp
  have hi0 := (Fintype.linearIndependent_iff.mp (ind.comp p hp)) d he i
  exact (mem_filter.mp hi).2 (by simpa [d] using hi0)

end GeoJoin
