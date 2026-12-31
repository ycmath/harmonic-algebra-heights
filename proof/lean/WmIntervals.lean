import WmSmall

/- Fix a finite list of requests and
   place every request at every point of a consecutive obstruction interval.
   The amount at the reference may be prescribed in a linear range. -/
noncomputable section
namespace Persist.Horizon.Book.Amplify
open GeoJoin Harmonic Finset Growth CentralJoin Range PowerSeries
open Paired
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

variable {n m d a b e c l k : ℕ} {s : Demands} {P Q : Body}

def Wide (J : Property) (n m d b k : ℕ) (s : Demands) :=
  0 < b ∧ ∃ Q : Body, Member J Q d b ∧
    ∀ u ∈ s, ∀ i : ℕ, i ≤ k → ∃ (P : Body) (a : ℕ),
      Member J P d a ∧ 0 < a ∧ (a : ℤ) - b = u.1+i ∧ Printed n m P Q u.2

def Booster (J : Property) (n e c l : ℕ) :=
  ∃ T : Body, Member J T e c ∧ ∀ j : ℕ, j ≤ l →
    ∃ U : Body, Member J U e (c+j) ∧ Recorded n U T 1

variable {J : Property}

lemma Booster.zero (n : ℕ) (hp : Member J P e c) : Booster J n e c 0 := by
  refine ⟨P,hp,?_⟩
  intro j hj
  rw [show j=0 by omega]
  exact ⟨P,hp,Recorded.refl ..⟩

variable [Closed J]

lemma Booster.one (n : ℕ) : ∃ e c, Booster J n e c 1 := by
  obtain ⟨x,hx,hm,hg,hs⟩ := through n n le_rfl
  obtain ⟨R,T,e,a,c,hr,ht,ho,he,hj,gt⟩ := Paired.actual J hx
  have h0 := rows_silent hj hs
  have obs := shared_rows hr.real ht.real ho (h0 1 (by omega)) gt hg
  refine ⟨e,c,T,ht,?_⟩
  intro j hl
  rcases Nat.eq_zero_or_pos j with rfl|hj'
  · exact ⟨T,ht,Recorded.refl ..⟩
  rw [show c+j=a by omega]
  refine ⟨R,hr,ho,obs.2.2.2.2,?_⟩
  intro i lo hi
  rw [hj,hs i lo (by omega)]
  simp [jet]

lemma Wide.boost (g : Wide J n m d b k s) (y : Booster J n e c l) :
    Wide J n m (d+e) (b+c) (k+l) s := by
  obtain ⟨hb,Q,hq,gs⟩ := g
  obtain ⟨T,ht,ys⟩ := y
  let v := hq.real.1.ne.some
  refine ⟨by omega,Vertex.S Q T v,hq.join ht v,?_⟩
  intro u hu i hi
  obtain ⟨P,a,hp,ha,he,hf⟩ := gs u hu (min i k) (min_le_right ..)
  obtain ⟨U,hr,hs⟩ := ys (i-k) (by omega)
  let w := hp.real.1.ne.some
  refine ⟨Vertex.S P U w,a+(c+(i-k)),hp.join hr w,
          by omega,by omega,hf.vanishes,?_⟩
  simpa only [mul_one] using hf.relation.prod hs (target_constant hf.vanishes _) (map_one _)
       w v (Joint.Trade.Threshold.from_realizes hr.real) (Joint.Trade.Threshold.from_realizes ht.real)

lemma Wide.repeat_boost (g : Wide J n m d b k s) (y : Booster J n e c l) (r : ℕ) :
    Wide J n m (d+r*e) (b+r*c) (k+r*l) s := by
  induction r with
  | zero => simpa using g
  | succ r ih =>
    rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc]
    exact ih.boost y

lemma Wide.raise (g : Wide J n m d b k s) (r : ℕ) :
    Wide J n m (d+r*6) (b+r) k s := by
  have hx := six_ok J
  simpa using g.repeat_boost (Booster.zero n hx) r

lemma Wide.pad (g : Wide J n m d b k s) (r : ℕ) :
    Wide J n m (d+r) b k s := by
  have z : Member J (D GeoJoin.pure GeoJoin.pure) 1 0 :=
    ⟨Twelve.Join.padded Joint.Trade.point_core.realizes,Closed.segment⟩
  simpa using g.repeat_boost (Booster.zero n z) r

lemma base (hn : 1≤n) (hs : ∀ u ∈ s, Conforming n u.2) (hm : threshold n s ≤ m) :
    ∃ d b, Wide J n m d b 0 s := by
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hm
  obtain ⟨z,hz⟩ := scale_for n m h₀
  letI := z
  have hd (u : ℤ × PS) (hu : u∈s) : Covered n m u.2 := by
    intro i hi
    exact (Finset.le_sup (s:=Finset.range (n+1))
      (f:=fun j => (cf j u.2).natDegree) (mem_range.mpr (Nat.lt_succ_of_le hi))).trans
        ((Finset.le_sup (s:=s)
          (f:=fun v => (Finset.range (n+1)).sup fun j => (cf j v.2).natDegree) hu).trans h₁)
  obtain ⟨d,Q,b,hq,hb,g⟩ := Paired.compile_all n m s fun u hu =>
    ⟨hs _ hu, Paired.prescription J hz hn u.1 u.2 (hs _ hu) (hd _ hu)⟩
  refine ⟨d,b,hb,Q,hq,?_⟩
  intro u hu i hi
  rw [show i=0 by omega,Int.natCast_zero,add_zero]
  exact g _ hu

end Persist.Horizon.Book.Amplify
