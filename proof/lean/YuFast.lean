import YuUnit

noncomputable section
namespace Persist.Twelve
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000
namespace Read

def other (c : Shape) : Bool := decide (c≠pure 1)
def outside (L : List Shape) := L.filter other
def ones (L : List Shape) := (L.filter (fun x => !other x)).length
def ordered (L : List Shape) := outside L ++ List.replicate (ones L) (pure 1)
def orderIdx {σ : Type} (c : σ → Shape) (E : List σ) :=
  E.filter (other ∘ c) ++ E.filter (fun x => !other (c x))

lemma order_perm {σ : Type} (c : σ → Shape) (E : List σ) :
    (orderIdx c E).Perm E := List.filter_append_perm _ _
lemma order_ok {σ : Type} (c : σ → Shape) (E : List σ) :
    (orderIdx c E).map c = ordered (E.map c) := by
  have h : (E.map c).filter (fun x => !other x)=List.replicate (ones (E.map c)) (pure 1) := by
    apply List.eq_replicate_iff.mpr
    exact ⟨rfl,by intro x hx;simpa [other] using (List.mem_filter.mp hx).2⟩
  rw [ordered,←h,orderIdx,List.map_append,outside,List.filter_map,List.filter_map]
  rfl

lemma reorder (t : Data) (s : Bool) :
    let l := seq s (inputs t)
    initial s (ordered l)=initial s l ∧ periodic (ordered l)=periodic l := by
  intro l
  have h := order_perm (coin t s) (roster t)
  have hd := h.symm.nodup (unique t)
  have he := fun i => h.mem_iff.mpr (listed t i)
  have h1 := initial_eq _ (coin_ok t s) s _ hd he
  have h2 := periodic_eq _ (coin_ok t s) _ hd he
  rw [order_ok] at h1 h2
  unfold l
  rw [←input_eq,h1,h2,initial_eq _ (coin_ok t s) _ _ (unique _) (listed _),
    periodic_eq _ (coin_ok t s) _ (unique _) (listed _)]
  exact ⟨rfl,rfl⟩

def fastFront (s : Bool) : List Shape → ℕ → ℕ → ℕ
  | [],u,m => flat s u m
  | c::l,u,m => sumTo (fun i => if bill c i ≤ m then
      radix^i*fastFront s l u (m-bill c i) else 0) (m+1)
lemma fastFront_eq (s : Bool) (L : List Shape) (u m : ℕ) :
    fastFront s L u m=front s (L ++ List.replicate u (pure 1)) m := by
  induction L generalizing m with
  | nil => exact flat_exact s u m
  | cons c l ih =>
    rw [fastFront,List.cons_append,front]
    refine congrArg (fun f => sumTo f (m+1)) ?_
    funext i
    simp only [ih]
def firstFast (s : Bool) (L : List Shape) :=
  fastFront s (outside (seq s L)) (ones (seq s L)) 12

theorem firstFast_eq (t : Data) (s : Bool) (L : List Shape) (h : inputs t=L) :
    firstFast s L=initial s (seq s L) := by
  rw [←h,firstFast,fastFront_eq]
  exact (reorder t s).1

def fastMoved (L : List Shape) : ℤ :=
  (firstFast true L:ℤ)-firstFast false L
lemma fastMoved_eq (t : Data) (L : List Shape) (h : inputs t=L) :
    moved L=fastMoved L := by
  rw [fastMoved,firstFast_eq t _ _ h,firstFast_eq t _ _ h];rfl

end Read

end Persist.Twelve
