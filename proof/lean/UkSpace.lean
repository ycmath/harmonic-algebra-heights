import UpFits

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

abbrev Trace := ℤ × Pol × PS
def entry (d : ℕ) (l : Word) : Trace := (1, second d (word l), signal d l)
def Valid (d : ℕ) (l : Word) := ∃ c : Scale, c.level = d ∧ @legalWord c l
def Cells (d M B : ℕ) : Submodule ℤ Trace :=
  Submodule.span ℤ { t | ∃ l : Word, Valid d l ∧ Fits M B l ∧ t = entry d l }

def silent (n : ℕ) (t : Trace) : Prop := ∀ j, 1≤j → j≤n → cf j t.2.2 = 0

theorem Seed {d M B : ℕ} {l : Word} (p : Valid d l) (q₀ : Fits M B l) :
    entry d l ∈ Cells d M B :=
  Submodule.subset_span ⟨l,p,q₀,rfl⟩

theorem cells_mono {d M B M' B' : ℕ} (hm : M ≤ M') (hb : B' ≤ B) :
    Cells d M B ≤ Cells d M' B' := by
  apply Submodule.span_mono
  rintro t ⟨l,p,q₀,rfl⟩
  refine ⟨l,p,?_,rfl⟩
  intro x hx
  obtain ⟨u,w,v⟩ := q₀ x hx
  exact ⟨u,w.trans hm,v.imp_right fun z => ⟨z.1,hb.trans z.2⟩⟩

def Actual (d : ℕ) (t : Trace) : Prop :=
  ∃ (P Q : Body) (r a b : ℕ), Realizes P r a ∧ Realizes Q r b ∧
    Joint.Ordinary.Equal P Q ∧ (a:ℤ)-b=t.1 ∧
    jet (grades P)-jet (grades Q) = t.2.2 ∧
    (∀ n j, 2≤n → (genCount P n j:ℤ)-genCount Q n j =
      (q^(d*(n-2))*t.2.1).coeff j)

end Persist.Horizon.Book
