import YaBody

/-! A support matrix with integral walls at one determines every
signed barycentric coordinate. The proof includes real dilations. -/
noncomputable section
namespace Persist.Twelve.Geometry.Dual
open GeoJoin Finset CentralJoin
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 210000

variable {P : Body}
structure Frame (P : Body) where
  ne : Nonempty P.V
  card : Fintype.card P.V = Fintype.card P.A+1
  f : P.V → Pt P →+ ℤ
  low : ∀ i,f i (P.mat i)<1
  on : ∀ i j,j≠i → f i (P.mat j)=1

lemma linear (P : Body) (f : Pt P →+ ℤ) (x : Pt P) :
    (f x:ℝ) = ∑ j,(x j:ℝ)*(f (Pi.single j 1):ℝ) := by
  have e : x = ∑ j,x j • (Pi.single j 1 : Pt P) := by
    funext i
    simp [sum_apply,Pi.single_apply]
  conv_lhs => rw [e]
  rw [map_sum,Int.cast_sum]
  apply sum_congr rfl
  intro j _
  rw [map_zsmul,zsmul_eq_mul,Int.cast_id,Int.cast_mul]

namespace Frame
variable (p : Frame P)

lemma identity (i : P.V) (c : P.V → ℝ) (x : Pt P)
    (hx : ∀ j,(x j:ℝ)=∑ k,c k*node P k j) :
    (∑ k,c k) - (p.f i x:ℝ) = c i * (1-(p.f i (P.mat i):ℝ)) := by
  have e : (p.f i x:ℝ) = ∑ k,c k*(p.f i (P.mat k):ℝ) := by
    rw [linear P (p.f i) x]
    simp_rw [hx,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [linear P (p.f i) (P.mat k),mul_sum]
    apply sum_congr rfl
    intro j _
    rw [node,mul_assoc]
  rw [e,←sum_sub_distrib,sum_eq_single_of_mem i (mem_univ _)]
  · ring
  intro k _ hk
  simp [p.on i k hk]

include p in
theorem simple : Simple P := by
  refine ⟨p.ne,(ind_iff P).mpr ?_,p.card⟩
  intro c hc he i
  have hv := p.identity i c 0 (fun j => by simp [he])
  have ht : (p.f i (P.mat i):ℝ)<1 := by exact_mod_cast p.low i
  rw [hc,map_zero,Int.cast_zero,sub_zero] at hv
  exact (mul_eq_zero.mp hv.symm).resolve_right (sub_pos.mpr ht).ne'

def evaluate (P : Body) : (P.V → ℝ) →ₗ[ℝ] (Option P.A → ℝ) where
  toFun c := fun i => i.elim (∑ j,c j) (fun k => ∑ j,c j*node P j k)
  map_add' c d := by
    funext i
    cases i <;> simp [sum_add_distrib,add_mul]
  map_smul' r c := by
    funext i
    cases i <;> simp [mul_assoc,mul_sum]

include p in
lemma inverse (h : ℝ) (x : Pt P) :
    ∃ c : P.V → ℝ,(∑ i,c i)=h ∧ ∀ j,(x j:ℝ)=∑ i,c i*node P i j := by
  have inj : Function.Injective (evaluate P) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c e
    exact funext ((ind_iff _).mp p.simple.ind c (congrFun e none) (fun j => congrFun e (some j)))
  have sz : Module.finrank ℝ (P.V → ℝ) = Module.finrank ℝ (Option P.A → ℝ) := by
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_option,p.card]
  obtain ⟨c,hc⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank sz).mp inj
    (fun i => i.elim h (fun j => (x j:ℝ)))
  exact ⟨c,congrFun hc none,fun j => (congrFun hc (some j)).symm⟩

lemma mode_at (o : Bool) (h : ℝ) (x : Pt P) (c : P.V → ℝ) (hc : (∑ i,c i)=h)
    (hx : ∀ j,(x j:ℝ)=∑ i,c i*node P i j) (i : P.V) :
    Cap.mode o (c i) ↔ Cap.mode o (h-(p.f i x:ℝ)) := by
  have e := p.identity i c x hx
  rw [hc] at e
  have ht : (p.f i (P.mat i):ℝ)<1 := by exact_mod_cast p.low i
  rw [e]
  cases o
  · exact (mul_nonneg_iff_of_pos_right (sub_pos.mpr ht)).symm
  exact (mul_pos_iff_of_pos_right (sub_pos.mpr ht)).symm

theorem reaches (o : Bool) (h : ℝ) (x : Pt P) :
    Cap.reach P o h x ↔ ∀ i,Cap.mode o (h-(p.f i x:ℝ)) := by
  constructor
  · rintro ⟨c,hc,hs,hx⟩ i
    exact (p.mode_at o h x c hs hx i).mp (hc i)
  intro hm
  obtain ⟨c,hc,hx⟩ := p.inverse h x
  exact ⟨c,fun i => (p.mode_at o h x c hc hx i).mpr (hm i),hc,hx⟩

theorem inside_iff (n : ℕ) (x : Pt P) :
    inside P n x ↔ ∀ i,p.f i x ≤ n := by
  change Cap.reach P false n x ↔ _
  rw [p.reaches]
  simp [Cap.mode,sub_nonneg]
  norm_cast

include p in
theorem walls : UnitWalls P := by
  intro i
  exact ⟨_,p.low i,p.on i⟩

end Frame
end Persist.Twelve.Geometry.Dual
