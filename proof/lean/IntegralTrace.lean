import WjFamily

/-! Every integer combination at one capacity. There are no bounds on
the individual letters beyond legality in the indicated scale. -/
noncomputable section
namespace Persist.Horizon.Book
open scoped Classical
open Paired

theorem integral_trace {d : ℕ} {t : Trace}
    (h : t ∈ Submodule.span ℤ {u : Trace | ∃ l : Word, Valid d l ∧ u = entry d l}) :
    ActualIn Reader.membership d t := by
  refine Submodule.span_induction (p := fun v _ => ActualIn Reader.membership d v)
    ?_ (ActualIn.zero d) (fun _ _ _ _ a b => a.add b) (fun k _ _ a => a.smul k) h
  rintro _ ⟨l,hl,rfl⟩
  exact ActualIn.of_valid hl

#print axioms integral_trace
end Persist.Horizon.Book
