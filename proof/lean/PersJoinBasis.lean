import PersJoinFlags

/-!
At a fixed dilate, lift every selected symbol to a row of the dual
evaluation space. Independence follows by probing the least degree.
For spanning, subtract rows of the matching order until the residual
annihilates an entire interpolation space.
-/
noncomputable section
namespace Persist.Join
open GeoJoin Finset
open scoped Classical
set_option maxHeartbeats 1200000

variable {P : Body} {n d : ℕ}

theorem column_zero (P : Body) (n : ℕ) : column n (0 : Poly P) = 0 := by
  funext x
  simp [column,GeoJoin.read]

def rows (hp : Based P) (n : ℕ) (i : Level (code hp) n) : Row P n :=
  Classical.choose (realization (hp := hp) i.val i.property)

theorem rows_low (hp : Based P) (i : Level (code hp) n) :
    Vanish n (age (hp := hp) i.val) (rows hp n i) :=
  (Classical.choose_spec (realization (hp := hp) i.val i.property)).1

theorem rows_top (hp : Based P) (i : Level (code hp) n) (y : Dir P) :
    rows hp n i (column n (probe P (age (hp := hp) i.val) y)) = (code hp).sym i.val y :=
  (Classical.choose_spec (realization (hp := hp) i.val i.property)).2 y

theorem rows_ind (hp : Based P) (n : ℕ) : LinearIndependent ℂ (rows hp n) := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  refine lower_ind (code_ind hp) (fun i : ↥s => i.val.val)
    (fun _ _ he => Subtype.ext (Subtype.ext he)) _ ?_
  intro i y
  refine ⟨column n (probe P ((code hp).ord i.val.val) y), ?_⟩
  intro k hk
  rcases hk.eq_or_lt with he|hl
  · rw [if_pos he,he]
    exact rows_top hp k.val y
  rw [if_neg hl.ne]
  exact rows_low hp k.val _ ((probe_degree ..).trans_lt hl)

theorem finite_level (hp : Based P) (n : ℕ) [Finite (Scene P n)] :
    Finite (Level (code hp) n) :=
  (rows_ind hp n).finite

/-- The tag eliminates all contributions of the wrong order. -/
theorem tagged (hp : Based P) (i : Level (code hp) n) {F : Poly P}
    (hd : F.totalDegree ≤ d) :
    (code hp).sym i.val (d,F) =
      if (code hp).ord i.val = d then rows hp n i (column n F) else 0 := by
  rw [← rows_top hp i (d,F)]
  change _ = if age (hp := hp) i.val = d then _ else _
  by_cases he : age (hp := hp) i.val = d
  · rw [he, if_pos rfl]
    simp only [probe,hd,and_self,if_true]
  · simp only [probe,Ne.symm he, false_and, if_false, column_zero, map_zero, if_neg he]

theorem raise_order (hp : Based P) [Fintype (Level (code hp) n)] {r : Row P n}
    (hr : Vanish n d r) :
    ∃ s ∈ Submodule.span ℂ (Set.range (rows hp n)), Vanish n (d+1) (r - s) := by
  let u : Symbol P := fun y => r (column n (probe P d y))
  have hu : u ∈ Submodule.span ℂ
      (Set.range (fun i : Level (code hp) n => (code hp).sym i.val)) := by
    rw [level_range]
    exact (flags hp n).full ⟨d,r,hr,fun _ => rfl⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
  let b := fun i : Level (code hp) n => if (code hp).ord i.val = d then c i else 0
  refine ⟨∑ i, b i • rows hp n i,
    (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨b,rfl⟩, ?_⟩
  intro F hF
  have hd := Nat.le_of_lt_succ hF
  have he := congrFun hc (d,F)
  simp only [sum_apply,Pi.smul_apply,u] at he
  rw [LinearMap.sub_apply,sub_eq_zero,LinearMap.sum_apply]
  have hf : probe P d (d,F) = F := if_pos ⟨rfl,hd⟩
  rw [hf] at he
  rw [←he]
  apply sum_congr rfl
  intro i _
  rw [tagged hp i hd, LinearMap.smul_apply]
  unfold b
  split <;> simp

theorem rows_span (hp : Based P) [Fintype (Level (code hp) n)]
    (ht : ∃ D, degreeFiltration P n D = ⊤) :
    ⊤ ≤ Submodule.span ℂ (Set.range (rows hp n)) := by
  obtain ⟨D,hD⟩ := ht
  let W := Submodule.span ℂ (Set.range (rows hp n))
  have aux (k d : ℕ) (h : k+d = D+1) (r : Row P n) (hr : Vanish n d r) : r ∈ W := by
    induction k generalizing d r with
    | zero =>
      have he : r = 0 := by
        apply LinearMap.ext
        intro f
        have hf : f ∈ degreeFiltration P n D := by rw [hD]; exact Submodule.mem_top
        obtain ⟨F,hF,he⟩ := hf
        have hx : column n F = f := funext he
        rw [←hx]
        exact hr F (by omega)
      rw [he]
      exact W.zero_mem
    | succ k ih =>
      obtain ⟨s,hs,hv⟩ := raise_order hp hr
      have hm := W.add_mem (ih (d+1) (by omega) (r-s) hv) hs
      rwa [sub_add_cancel] at hm
  intro r _
  exact aux (D+1) 0 rfl r (fun _ hf => False.elim (Nat.not_lt_zero _ hf))

theorem count_level (hp : Based P) (n : ℕ) [Finite (Scene P n)]
    (ht : ∃ D, degreeFiltration P n D = ⊤) :
    Nat.card (Level (code hp) n) = Nat.card (Scene P n) := by
  letI := Fintype.ofFinite (Scene P n)
  haveI := finite_level hp n
  letI := Fintype.ofFinite (Level (code hp) n)
  let b := Module.Basis.mk (rows_ind hp n) (rows_span hp ht)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ←Module.finrank_eq_card_basis b]
  exact (Module.Basis.ofVectorSpace ℂ (Scene P n → ℂ)).toDualEquiv.finrank_eq.symm.trans
    (Module.finrank_pi ℂ)

theorem row_sum [Fintype (Scene P n)] (r : Row P n) (F : Poly P) :
    ∑ i : Scene P n, r (Pi.single i 1) * read P i.val F = r (column n F) := by
  have he : (∑ i : Scene P n, read P i.val F • (Pi.single i 1 : Scene P n → ℂ)) =
      column n F := by
    funext x
    simp [sum_apply,Pi.single_apply,column]
  rw [←he, map_sum]
  exact sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul, mul_comm])

theorem code_test (hp : Based P) (fs : ∀ n, Finite (Scene P n))
    (i : (code hp).I) : Test (code hp) i := by
  let n := (code hp).cost i
  letI := fs n
  letI := Fintype.ofFinite (Scene P n)
  obtain ⟨r,hr,hu⟩ := realization (hp := hp) (n := n) i le_rfl
  refine ⟨Scene P n, inferInstance, Subtype.val, fun j => r (Pi.single j 1),
    fun j => j.property, ?_, ?_⟩
  · intro F hF
    exact (row_sum r F).trans (hr F hF)
  · intro y
    exact (row_sum r _).trans (hu y)

theorem code_basis (hp : Based P) (fs : ∀ n, Finite (Scene P n))
    (ht : ∀ n, ∃ D, degreeFiltration P n D = ⊤) : Basis (code hp) := by
  haveI := fs
  exact ⟨fun n => finite_level hp n,fun n => count_level hp n (ht n),code_ind hp,probe_degree P,
    code_test hp fs⟩

end Persist.Join
