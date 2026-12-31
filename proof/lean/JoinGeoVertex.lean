import JoinGeoBasic

/-! The point and the actual double Reeve tetrahedron. -/
noncomputable section
namespace GeoJoin
open Finset
open scoped Classical
set_option maxHeartbeats 2300000

theorem ind_iff (P : Body) :
    AffineIndependent ℝ (node P) ↔
      ∀ w : P.V → ℝ, ∑ i,w i = 0 → (∀ j, ∑ i,w i * node P i j = 0) → ∀ i,w i=0 := by
  rw [affineIndependent_iff_of_fintype]
  constructor
  · intro h w hw hv
    apply h w hw
    rw [weightedVSub_eq_linear_combination _ hw]
    funext j
    simpa only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using hv j
  · intro h w hw hv
    rw [weightedVSub_eq_linear_combination _ hw] at hv
    apply h w hw
    intro j
    simpa only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hv j

theorem inside_pure (n : ℕ) (a : Pt GeoJoin.pure) : inside GeoJoin.pure n a := by
  refine ⟨fun _ => (n:ℝ),fun _ => Nat.cast_nonneg n,?_,?_⟩
  · simp [GeoJoin.pure]
  · intro j
    exact Empty.elim j

theorem pure_card (n : ℕ) : Nat.card (Scene GeoJoin.pure n)=1 := by
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩, ⟨⟨0,inside_pure n 0⟩⟩⟩
  intro x y
  exact Subtype.ext (funext fun i => Empty.elim i)

theorem valid_pure : Valid GeoJoin.pure := by
  constructor
  · exact ⟨(), rfl⟩
  · simp [GeoJoin.pure]
  · letI : Subsingleton GeoJoin.pure.V := inferInstanceAs (Subsingleton Unit)
    exact affineIndependent_of_subsingleton _ _
  · intro n x
    constructor
    · intro _
      exact ⟨fun _ => 0,fun _ => inside_pure _ _,funext fun i => Empty.elim i⟩
    · intro _
      exact inside_pure _ _
  · intro n
    letI : Subsingleton (Scene GeoJoin.pure n) :=
      (Nat.card_eq_one_iff_unique.mp (pure_card n)).1
    infer_instance

end GeoJoin
