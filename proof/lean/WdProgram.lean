import WdFinite

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

open Range
def Simultaneous (n m d : ℕ) (s : Demands) :=
  ∃ (Q : Body) (b : ℕ), Realizes Q d b ∧ 0 < b ∧
    ∀ u ∈ s, ∃ (P : Body) (a : ℕ), Realizes P d a ∧ 0 < a ∧ (a:ℤ)-b=u.1 ∧
      Joint.Shared P Q ∧ RelativeRows n m P Q u.2

theorem Library.gives {n m d : ℕ} {s : Demands} (g : Library n m d s) :
    Simultaneous n m d s := by
  obtain ⟨Q,b,hq,hb,selected⟩ := g
  refine ⟨Q,b,hq,hb,?_⟩
  intro u hu
  obtain ⟨P,a,hp,ha,eq,e,r⟩ := selected u hu
  exact ⟨P,a,hp,ha,eq,Joint.shared hp hq r.ordinary r.same,r.rows e⟩

def threshold (n : ℕ) (s : Demands) : ℕ :=
  max (minimal n) (s.sup fun u => (Finset.range (n+1)).sup fun i => (cf i u.2).natDegree)

lemma scale_for (n m : ℕ) (h : minimal n ≤ m) : ∃ z : Stretch, @RoomFor z n m := by
  letI c : Stretch := ⟨m/minimal n⟩
  have hp := min_pos n
  refine ⟨c,hp.trans_le h,?_,?_⟩
  · have ht := Nat.lt_mul_div_succ m hp
    exact ht.le
  · change minimal n*(m/minimal n + 1)≤2*m
    rw [mul_add,mul_one]
    have := Nat.mul_div_le m (minimal n)
    omega

theorem program (n : ℕ) (hn : 1≤n) (s : Demands)
    (hc : ∀ u∈s, Conforming n u.2) (m : ℕ) (hm : threshold n s ≤ m) :
    ∃ d₀, ∀ d≥d₀, Simultaneous n m d s := by
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hm
  obtain ⟨z,hz⟩ := scale_for n m h₀
  letI := z
  have hd (u : ℤ × PS) (hu : u∈s) : Covered n m u.2 := by
    intro i hi
    exact (Finset.le_sup (s:=Finset.range (n+1))
      (f:=fun j => (cf j u.2).natDegree) (mem_range.mpr (Nat.lt_succ_of_le hi))).trans
        ((Finset.le_sup (s:=s)
          (f:=fun v => (Finset.range (n+1)).sup fun j => (cf j v.2).natDegree) hu).trans h₁)
  obtain ⟨d₀,g⟩ := compile_all n m s fun u hu =>
    ⟨hc _ hu, realizes_prescription hz hn u.1 u.2 (hc _ hu) (hd _ hu)⟩
  refine ⟨d₀,?_⟩
  intro d hs
  have e := (g.pad (d-d₀)).gives
  rwa [Nat.add_sub_of_le hs] at e

end Persist.Horizon.Book
