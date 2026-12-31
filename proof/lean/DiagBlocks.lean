import DiagBlocksCost
import DiagBlocksMul

/-! The diagonal determines a product of linear factors. Each basic
orientation contributes its actual dimension. Each two-level join adds
one factor of dimension one. An ordinary vertex sum adds no factor. -/
noncomputable section
namespace Persist.Horizon.Audit.Diagonal
open GeoJoin Harmonic Growth CentralJoin Reader PowerSeries
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 230000

namespace Blocks

lemma diag_zero (P : Body) : coeff 0 (diag P) = 1 := by
  rw [diag,coeff_mk,show coeff 0 (Reader.norm P) = 1 from norm_zero P]
  simp

lemma diag_next (P : Body) (i : ℕ) :
    coeff (i+1) (diag P) = (coeff (i+1) (grades P)).coeff (i+1) -
      (coeff i (grades P)).coeff (i+1) := by
  rw [diag,coeff_mk,Reader.norm,bn_coe,Reeve.binomialFactor,pow_zero,map_one,
    one_mul,pow_one,sub_mul,one_mul,map_sub,coeff_succ_X_mul,Polynomial.coeff_sub]

lemma atom_one (d : ℕ) : atoms [d] = 1+C (d:ℤ)*X := by
  simp [atoms]

lemma seed [sc : Scale] (t : Data) (s : Bool) :
    diag (body t s) = atoms [4+t.k+t.l] := by
  rw [atom_one]
  apply PowerSeries.ext
  intro i
  match i with
  | 0 => rw [diag_zero]; simp
  | 1 =>
    rw [diag_next _ 0,seed_count t s 1 1 (by decide),one_axis_card,
      (actual_grades _).at_zero]
    rw [map_add,coeff_one,coeff_C_mul,coeff_X,Polynomial.coeff_one]
    simp
  | i+2 =>
    rw [diag_next _ (i+1),seed_count t s (i+1+1) (i+1+1) (by omega),
      seed_count t s (i+1) (i+1+1) (by omega),sub_self,map_add,coeff_one,coeff_C_mul,coeff_X,
      if_neg (by omega),if_neg (by omega),mul_zero,zero_add]

lemma append (l r : List ℕ) : atoms (l ++ r) = atoms l * atoms r := by
  simp [atoms]

lemma prepend_one (l : List ℕ) : atoms (1 :: l) = (1+X) * atoms l := by
  simp [atoms]

lemma join_weights {l r : List ℕ} (hl : ∀ d∈l, d=1 ∨ 6≤d)
    (hr : ∀ d∈r, d=1 ∨ 6≤d) : ∀ d ∈ l++r, d=1 ∨ 6≤d :=
  fun d hd => (List.mem_append.mp hd).elim (hl d) (hr d)

end Blocks

/-- The multiset can be chosen to have the correct total dimension,
with no entries between the segment and the smallest seed. -/
theorem diagonal_dimensions {P : Body} (p : Reader.Family P) :
    ∃ l : List ℕ, diag P = atoms l ∧ l.sum = dim P ∧ ∀ d∈l, d=1 ∨ 6≤d := by
  induction p with
  | point =>
    refine ⟨[],?_,?_,by simp⟩
    · rw [Blocks.point];rfl
    rw [Reader.Certified.point.real.2.2.1];rfl
  | seed t s =>
    refine ⟨[4+t.k+t.l],Blocks.seed t s,?_,?_⟩
    · rw [(Reader.Certified.seed t s).real.2.2.1];simp
    intro d hd
    rw [List.mem_singleton.mp hd]
    exact Or.inr (by have := axes_min t;omega)
  | insert v p q ih jh =>
    obtain ⟨_,hp⟩ := p.certified
    obtain ⟨_,hq⟩ := q.certified
    obtain ⟨l,el,sl,wl⟩ := ih
    obtain ⟨r,er,sr,wr⟩ := jh
    refine ⟨l++r,?_,?_,Blocks.join_weights wl wr⟩
    · rw [Blocks.vertex v (Joint.Trade.Threshold.from_realizes hq.real),el,er,Blocks.append]
    rw [List.sum_append,sl,sr,(hp.insert hq v).real.2.2.1]
  | double p q ih jh =>
    obtain ⟨_,hp⟩ := p.certified
    obtain ⟨_,hq⟩ := q.certified
    obtain ⟨l,el,sl,wl⟩ := ih
    obtain ⟨r,er,sr,wr⟩ := jh
    refine ⟨1 :: (l++r),?_,?_,?_⟩
    · rw [Blocks.double (Joint.Trade.Threshold.from_realizes hp.real)
        (Joint.Trade.Threshold.from_realizes hq.real),el,er,Blocks.prepend_one,Blocks.append]
    · rw [List.sum_cons,List.sum_append,sl,sr,(hp.double hq).real.2.2.1,add_comm 1]
    intro d hd
    exact (List.mem_cons.mp hd).elim Or.inl (Blocks.join_weights wl wr d)

theorem diagonal_product {P : Body} (p : Reader.Family P) :
    ∃ l : List ℕ, diag P = atoms l := by
  obtain ⟨l,h,_⟩ := diagonal_dimensions p
  exact ⟨l,h⟩

end Persist.Horizon.Audit.Diagonal
