import DiscreteRolle

noncomputable section
namespace Persist.Horizon.Audit
open GeoJoin Finset Reeve Polynomial Growth CentralJoin Reader
open scoped Classical
set_option maxHeartbeats 2000000

theorem enough {m : ℕ} {f : ℕ → ℤ} {v : Finset ℕ}
    (size : m ≤ v.card) (eq : ∀ n ∈ v, f n = 0) : changes m f := by
  intro s
  let u (i : ℕ) := if hi : i < m then v.orderEmbOfCardLe size ⟨i,hi⟩ else 0
  refine ⟨u,?_,?_⟩
  · intro i hi
    simp only [u,dif_pos hi,dif_pos (show i < m by omega)]
    exact (v.orderEmbOfCardLe size).strictMono
      (show (⟨i,by omega⟩ : Fin m) < ⟨i+1,hi⟩ from Nat.lt_succ_self _)
  intro i hi
  rw [show u i = v.orderEmbOfCardLe size ⟨i,hi⟩ by simp [u,hi],
    eq _ (v.orderEmbOfCardLe_mem size _),mul_zero]

theorem enough_pos {m : ℕ} {f : ℕ → ℤ} {v : Finset ℕ}
    (size : m ≤ v.card+1) (pos : 0 ∉ v) (first : f 0 = 0)
    (eq : ∀ n ∈ v, f n = 0) : changes m f := by
  apply enough (v:=insert 0 v)
  · rwa [Finset.card_insert_of_notMem pos]
  exact fun i hi => (mem_insert.mp hi).elim (fun e => e.symm ▸ first) (eq _)
end Persist.Horizon.Audit
