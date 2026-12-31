import RjRank

/-! The graded series genuinely exists in ℤ[q][[t]], even when some rows
are empty. The positive-height convention for the relative interior is
established without assuming full dimension or irredundant generators. -/
noncomputable section
namespace Persist.Growth
open GeoJoin Reeve Finset
open scoped Classical
set_option maxHeartbeats 1700000

variable {P : Body} {s : Bool} {n : ℕ} {x : Pt P} {E F : GradedSeries}

theorem sites_inside (hx : sites s P n x) : inside P n x := by
  cases s with
  | false => exact hx
  | true => exact Extension.Center.inside hx

theorem sites_finite (s : Bool) (P : Body) (n : ℕ) : Finite (Subtype (sites s P n)) := by
  haveI := scene_finite P n
  let f : Subtype (sites s P n) → Scene P n := fun i => ⟨i.val, sites_inside i.property⟩
  exact Finite.of_injective f (fun _ _ he => Subtype.ext (congrArg (fun z : Scene P n => z.val) he))

theorem center_pos [Nonempty P.V] (hx : Extension.Center P n x) : 0 < n := by
  obtain ⟨c,hc,hs,-⟩ := hx
  have hp : (0 : ℝ) < n := hs ▸ sum_pos (fun j _ => hc j) univ_nonempty
  exact_mod_cast hp

theorem center_empty [Nonempty P.V] (x : Pt P) : ¬ sites true P 0 x :=
  fun hx => lt_irrefl 0 (center_pos (P:=P) (n:=0) (x:=x) hx)

theorem SceneSeries.zero [Nonempty P.V] (h : SceneSeries true P E) :
    PowerSeries.coeff 0 E = 0 := by
  haveI : IsEmpty (Subtype (sites true P 0)) := ⟨fun x => center_empty x.val x.property⟩
  apply Polynomial.ext
  intro j
  rw [h]
  simp [rankJump,Module.finrank_zero_of_subsingleton]

theorem SceneSeries.unique (ha : SceneSeries s P E) (hb : SceneSeries s P F) : E = F :=
  PowerSeries.ext fun n => Polynomial.ext fun j => (ha n j).trans (hb n j).symm

theorem finite_jump (P : Body) (S : Pt P → Prop) [Finite (Subtype S)] :
    ∃ d, ∀ k, d < k → rankJump P S k = 0 := by
  obtain ⟨d,hd⟩ := Fiber.eval_top P S
  have h {j : ℕ} (hj : d ≤ j) : Fiber.stage P S j = ⊤ := by
    refine top_unique (le_trans hd.ge ?_)
    rintro f ⟨F,hF,hf⟩
    exact ⟨F,hF.trans hj,hf⟩
  refine ⟨d,?_⟩
  intro k hk
  rw [rankJump,if_neg (show k≠0 by omega),Fiber.rank_eq,Fiber.rank_eq,
      h (by omega),h (by omega),Nat.sub_self]

theorem scene_exists (s : Bool) (P : Body) : ∃ F, SceneSeries s P F := by
  haveI := sites_finite s P
  choose d hd using fun n => finite_jump P (sites s P n)
  refine ⟨PowerSeries.mk (fun n => ∑ i ∈ range (d n+1),
    Polynomial.monomial i (rankJump P (sites s P n) i : ℤ)), ?_⟩
  intro n L
  rw [PowerSeries.coeff_mk,Polynomial.finset_sum_coeff]
  by_cases h : L ≤ d n
  · simp [Polynomial.coeff_monomial,eq_comm,h]
  · simp [Polynomial.coeff_monomial,eq_comm,h,hd n L (by omega)]

/-- Transfer an existing ambient-interior computation on a full simplex. -/
theorem scene_of_open (hp : Simple P) (h : ModelsOpen P E) :
    SceneSeries true P E := by
  haveI := hp.ne
  intro n j
  cases n with
  | zero =>
    haveI : IsEmpty (Subtype (sites true P 0)) := ⟨fun x => center_empty x.val x.property⟩
    rw [h.1]
    simp [rankJump,Module.finrank_zero_of_subsingleton]
  | succ n =>
    have he : insideOpen P (n+1) = sites true P (n+1) :=
      funext fun y => propext (Layers.interior_center P hp _ (Nat.succ_pos n) y)
    rw [h.2,he]

end Persist.Growth
