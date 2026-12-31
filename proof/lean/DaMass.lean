import DaGeometry

noncomputable section
namespace Persist.CentralJoin
open GeoJoin Finset Polynomial
open Reeve (GradedSeries binomialFactor)
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 225000

variable {P Q : Body} {n m : ℕ}

/-- The even and odd parts of a row come from two rows of the ordinary
free join. No graded equivalence between these sets is asserted. -/
def expand (P Q : Body) (m : ℕ) (z : Pt (fuse P Q)) : Pt (D P Q) :=
  pack P Q (2*z none-m) (fst P Q z) (snd P Q z)

lemma expand_mem (p : Quant P) (q : Quant Q) (hm : m ≤ n) (z : Scene (fuse P Q) m) :
    inside (D P Q) n (expand P Q m z.val) := by
  obtain ⟨i,x,y,hi,hx,hy,e⟩ := split_point z.property
  rw [←e,inside_iff p q]
  refine ⟨i,m-i,?_,?_,hx,hy⟩ <;> simp only [expand,pack_none,point] <;> omega

lemma expand_inj (P Q : Body) (m : ℕ) : Function.Injective (expand P Q m) := by
  intro a b e
  funext j
  change Option (P.A ⊕ Q.A) at j
  rcases j with _|(j|j)
  · have h := congrFun e none
    simp only [expand,pack_none] at h
    omega
  · exact congrFun e (some (.inl j))
  exact congrFun e (some (.inr j))

def parity (p : Quant P) (q : Quant Q) (n : ℕ) :
    Scene (fuse P Q) (n+1) ⊕ Scene (fuse P Q) n → Scene (D P Q) (n+1) :=
  Sum.elim (fun x => ⟨_,expand_mem p q le_rfl x⟩) (fun y => ⟨_,expand_mem p q (Nat.le_succ n) y⟩)

lemma parity_inj (p : Quant P) (q : Quant Q) (n : ℕ) : Function.Injective (parity p q n) := by
  rintro (x|x) (y|y) e
  · exact congrArg Sum.inl (Subtype.ext (expand_inj P Q _ (congrArg Subtype.val e)))
  · have h := congrFun (congrArg Subtype.val e) none
    simp only [parity,Sum.elim_inl,Sum.elim_inr,expand,pack_none] at h
    omega
  · have h := congrFun (congrArg Subtype.val e) none
    simp only [parity,Sum.elim_inl,Sum.elim_inr,expand,pack_none] at h
    omega
  exact congrArg Sum.inr (Subtype.ext (expand_inj P Q _ (congrArg Subtype.val e)))

lemma invert (P Q : Body) (w : Pt (D P Q)) (a m : ℕ) (ha : a/2 ≤ m)
    (e : 2*((a/2:ℕ):ℤ)-m=w none) (hx : inside P (a/2) (fst P Q w))
    (hy : inside Q (m-a/2) (snd P Q w)) :
    ∃ z : Scene (fuse P Q) m,expand P Q m z.val=w := by
  have hz := inside_point hx hy
  rw [Nat.add_sub_of_le ha] at hz
  refine ⟨⟨_,hz⟩,?_⟩
  change pack P Q (2*((a/2:ℕ):ℤ)-m) (fst P Q w) (snd P Q w)=w
  rw [e,repack]

lemma parity_surj (p : Quant P) (q : Quant Q) (n : ℕ) : Function.Surjective (parity p q n) := by
  rintro ⟨w,hw⟩
  obtain ⟨a,ha,e,hx,hy⟩ := (split_iff p q (n+1) w).mp hw
  by_cases h : a%2=0
  · rw [show (2*(n+1)-a)/2=n+1-a/2 by omega] at hy
    obtain ⟨z,hz⟩ := invert P Q w a (n+1) (by omega) (by omega) hx hy
    exact ⟨.inl z,Subtype.ext hz⟩
  rw [show (2*(n+1)-a)/2=n-a/2 by omega] at hy
  obtain ⟨z,hz⟩ := invert P Q w a n (by omega) (by omega) hx hy
  exact ⟨.inr z,Subtype.ext hz⟩

theorem size_D (p : Quant P) (q : Quant Q) (n : ℕ) :
    Nat.card (Scene (D P Q) (n+1)) =
      Nat.card (Scene (fuse P Q) (n+1)) + Nat.card (Scene (fuse P Q) n) := by
  haveI := scene_finite (fuse P Q)
  rw [←Nat.card_congr (Equiv.ofBijective (parity p q n) ⟨parity_inj p q n,parity_surj p q n⟩),
      Nat.card_sum]

def row (P : Body) (n : ℕ) := PowerSeries.coeff n (grades P)
def core (P Q : Body) : GradedSeries := binomialFactor 1 0 * grades P * grades Q
def strip (P Q : Body) (n : ℕ) := PowerSeries.coeff n (core P Q)

theorem row_zero (P : Body) : row P 0 = 1 := (actual_grades P).at_zero

theorem row_mass (P : Body) (n : ℕ) : eval 1 (row P n) = (Nat.card (Scene P n):ℤ) := by
  obtain ⟨d,hc,hr⟩ := (actual_grades P).row_fin n
  rw [row,hr,←hc]
  change (evalRingHom (1:ℤ)) _ = _
  rw [map_sum]
  simp

theorem core_eq (P Q : Body) [Nonempty P.V] [Nonempty Q.V] :
    core P Q = binomialFactor 1 1 * grades (fuse P Q) :=
  (join_law (actual_grades P) (actual_grades Q) (actual_grades (fuse P Q))).symm

theorem strip_zero (P Q : Body) [Nonempty P.V] [Nonempty Q.V] : strip P Q 0 = 1 := by
  rw [strip,core_eq,binomialFactor,pow_one,pow_one,sub_mul,one_mul,mul_assoc,map_sub,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_zero_X_mul,mul_zero,sub_zero,(actual_grades _).at_zero]

theorem strip_step (P Q : Body) [Nonempty P.V] [Nonempty Q.V] (n : ℕ) :
    strip P Q (n+1) = row (fuse P Q) (n+1) - X * row (fuse P Q) n := by
  rw [strip,core_eq,binomialFactor,pow_one,pow_one,sub_mul,one_mul,mul_assoc,map_sub,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul]
  rfl

theorem mass_step (p : Quant P) (q : Quant Q) (n : ℕ) :
    eval 1 (row (D P Q) (n+1)) = eval 1 (row (fuse P Q) (n+1)) + eval 1 (row (fuse P Q) n) := by
  rw [row_mass,row_mass,row_mass,size_D p q,Nat.cast_add]

theorem residual_mass (p : Quant P) (q : Quant Q) (n : ℕ) :
    eval 1 (row (D P Q) (n+1) - (X^2 * row (D P Q) n + X * strip P Q n + strip P Q (n+1))) = 0 := by
  haveI := p.simple.ne
  haveI := q.simple.ne
  rw [strip_step,eval_sub,eval_add,eval_add,eval_mul,eval_mul,eval_pow,eval_X,
      eval_sub,eval_mul,eval_X,mass_step p q]
  cases n with
  | zero => rw [strip_zero,row_zero,row_zero];simp;ring
  | succ n =>
    rw [strip_step,eval_sub,eval_mul,eval_X,mass_step p q]
    ring

theorem mass_rigid {f : Polynomial ℤ} (h : ∀ j,0 ≤ f.coeff j) (hz : eval 1 f=0) : f=0 := by
  by_contra hn
  rw [eval_eq_sum,Polynomial.sum] at hz
  refine (ne_of_gt (Finset.sum_pos ?_ (support_nonempty.mpr hn))) hz
  intro i hi
  rw [one_pow,mul_one]
  exact lt_of_le_of_ne (h i) (mem_support_iff.mp hi).symm

end Persist.CentralJoin
