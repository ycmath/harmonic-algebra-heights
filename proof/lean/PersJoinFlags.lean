import JoinFormal

/-!
For a polytope with the origin among its lattice vertices, the rows of the
dual evaluation map persist at all later dilates.  Record the first nonzero
homogeneous part of each such row, and extend an independent subset of these
symbols one dilate at a time.  The degree tag in the probe separates symbols
of different orders.  No hypothesis about simplices or integer decomposition
is needed.
-/
noncomputable section
namespace Persist.Join
open GeoJoin Finset
open scoped Classical

variable {P Q : Body} {n m d : ℕ}

def Based (P : Body) : Prop := ∃ i, P.mat i = 0

theorem enlarge (hp : Based P) (hn : n ≤ m) {x : Pt P} (hx : inside P n x) :
    inside P m x := by
  obtain ⟨i,hi⟩ := hp
  have hz : inside P (m-n) 0 := by
    refine ⟨fun j => if j=i then (↑(m-n) : ℝ) else 0, ?_, ?_, ?_⟩
    · intro j; dsimp; split <;> positivity
    · simp
    · intro k; simp [ite_mul,node,hi]
  simpa [Nat.add_sub_of_le hn] using inside_add hx hz

abbrev Dir (P : Body) := ℕ × Poly P
abbrev Symbol (P : Body) := Dir P → ℂ
abbrev Row (P : Body) (n : ℕ) := Module.Dual ℂ (Scene P n → ℂ)

def probe (P : Body) (d : ℕ) (y : Dir P) : Poly P :=
  if y.1 = d ∧ y.2.totalDegree ≤ d then y.2 else 0

theorem probe_degree (P : Body) (d : ℕ) (y : Dir P) :
    (probe P d y).totalDegree ≤ d := by
  unfold probe
  split
  · exact ‹_ ∧ _›.2
  · simp

def Vanish (n d : ℕ) (r : Row P n) : Prop :=
  ∀ F : Poly P, F.totalDegree < d → r (column n F) = 0

def Tested (P : Body) (n : ℕ) : Set (Symbol P) :=
  {u | ∃ d, ∃ r : Row P n, Vanish n d r ∧ ∀ y, r (column n (probe P d y)) = u y}

def restrict (hp : Based P) (hn : n ≤ m) :
    (Scene P m → ℂ) →ₗ[ℂ] (Scene P n → ℂ) where
  toFun f i := f ⟨i.val, enlarge hp hn i.property⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem tested_mono (hp : Based P) : Monotone (Tested P) := by
  intro n m hnm
  rintro u ⟨d,r,hv,hu⟩
  exact ⟨d,r.comp (restrict hp hnm),hv,hu⟩

structure Flag (P : Body) (n : ℕ) where
  carrier : Set (Symbol P)
  tested : carrier ⊆ Tested P n
  ind : LinearIndepOn ℂ id carrier
  full : Tested P n ⊆ Submodule.span ℂ carrier

def extendFlag {s : Set (Symbol P)} (hi : LinearIndepOn ℂ id s)
    (ht : s ⊆ Tested P n) : Flag P n :=
  ⟨hi.extend ht,hi.extend_subset ht,hi.linearIndepOn_extend ht,hi.subset_span_extend ht⟩

def flags (hp : Based P) : (n : ℕ) → Flag P n
  | 0 => extendFlag (linearIndepOn_empty _ _) (Set.empty_subset _)
  | n+1 =>
    let old := flags hp n
    extendFlag old.ind (old.tested.trans (tested_mono hp (Nat.le_succ n)))

def chosen (hp : Based P) (n : ℕ) := (flags hp n).carrier

theorem chosen_mono (hp : Based P) : Monotone (chosen hp) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (flags hp n).ind.subset_extend
    ((flags hp n).tested.trans (tested_mono hp (Nat.le_succ n)))

abbrev Label (hp : Based P) := ↥(⋃ n, chosen hp n)

def birth {hp : Based P} (i : Label hp) : ℕ := Nat.find (Set.mem_iUnion.mp i.property)

theorem birth_le {hp : Based P} (i : Label hp) :
    birth i ≤ n ↔ i.val ∈ chosen hp n := by
  exact ⟨fun h => chosen_mono hp h (Nat.find_spec (Set.mem_iUnion.mp i.property)),
         fun h => Nat.find_min' _ h⟩

theorem born {hp : Based P} (i : Label hp) : i.val ∈ Tested P (birth i) :=
  (flags hp _).tested ((birth_le i).mp le_rfl)

def age {hp : Based P} (i : Label hp) := Classical.choose (born i)

theorem realization {hp : Based P} (i : Label hp) (hi : birth i ≤ n) :
    ∃ r : Row P n, Vanish n (age i) r ∧ ∀ y, r (column n (probe P (age i) y)) = i.val y := by
  obtain ⟨r,hv,hu⟩ := Classical.choose_spec (born i)
  exact ⟨r.comp (restrict hp hi),hv,hu⟩

def code (hp : Based P) : Code P where
  I := Label hp
  D := Dir P
  cost := birth
  ord := age
  sym := Subtype.val
  probe := probe P

theorem code_ind (hp : Based P) : LinearIndependent ℂ (code hp).sym :=
  linearIndepOn_iUnion_of_directed (s := chosen hp) (v := id)
    (fun a b => ⟨max a b, chosen_mono hp (le_max_left ..), chosen_mono hp (le_max_right ..)⟩)
    (fun n => (flags hp n).ind)

theorem level_range (hp : Based P) (n : ℕ) :
    Set.range (fun i : Level (code hp) n => (code hp).sym i.val) = chosen hp n := by
  ext u
  constructor
  · rintro ⟨i,rfl⟩
    exact (birth_le i.val).mp i.property
  · intro hu
    let i : Label hp := ⟨u,Set.mem_iUnion.mpr ⟨n,hu⟩⟩
    exact ⟨⟨i,(birth_le i).mpr hu⟩,rfl⟩

end Persist.Join
