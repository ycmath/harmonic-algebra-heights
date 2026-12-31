import UsChecks

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

def compose (d : ℕ) (l : List Switch) (w : Word) := mix l (fun v => entry d (v++w))

lemma mass_zero (d : ℕ) (l : List Switch) (w : Word) (hn : l≠[]) :
    (compose d l w).1=0 := by
  rw [compose,mix_trace]
  exact mix_constant l hn 1

lemma read_tail (d : ℕ) (l : List Switch) (w : Word) :
    (compose d l w).2.1 = mix l (fun v => second d (word (v++w))) := by
  rw [compose,mix_trace];rfl

lemma read_signal (d n : ℕ) (l : List Switch) (w : Word) :
    cf n (compose d l w).2.2 = mix l (fun v => coeffSignal d n (v++w)) := by
  rw [compose,mix_trace]
  exact mix_map l (fun v => signal d (v++w)) (cf n) (map_sub _)

section
variable [sc : Scale] {M B : ℕ}

theorem under_budget {s : List Switch} (hs : Safe M B s) (f : Word → Trace)
    (hf : ∀ l, AllReady M B l → price l=budget s → f l∈Cells L M B) :
    mix s f ∈ Cells L M B := by
  induction s generalizing f with
  | nil => exact hf [] (by simp [AllReady]) rfl
  | cons a s ih =>
    obtain ⟨u,v,e⟩ := hs _ List.mem_cons_self
    rw [mix]
    apply ih (fun i h => hs i (List.mem_cons_of_mem _ h))
    intro l hl he
    apply Submodule.sub_mem
    · apply hf _ (good_app.mpr ⟨u,hl⟩)
      rw [price_append,budget_cons,he];rfl
    · apply hf _ (good_app.mpr ⟨v,hl⟩)
      rw [price_append,budget_cons,he,chargeSwitch,e]

theorem compose_mem {s : List Switch} (hs : Safe M B s) (hm : 1≤M) (h : budget s + 8 ≤ L) :
    compose L s (fill (L-8-budget s)) ∈ Cells L M B := by
  apply under_budget hs
  intro l hl he
  have e := (good_app.mpr ⟨hl,all_fill (B:=B) (L-8-budget s) hm⟩)
  apply Seed
  · refine ⟨sc,rfl,?_,fun x hx => (e x hx).1⟩
    rw [price_append,he,price_fill]
    omega
  exact fun x hx => (e x hx).2
end

end Persist.Horizon.Book
