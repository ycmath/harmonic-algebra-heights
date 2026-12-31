import RwCount

/- Coordinate substitution by constants and the factorial pairing.
   A constant on an omitted axis drops the degree of every term
   using that axis. At zero it kills the term in every degree. -/
noncomputable section
namespace Persist.Harmonic.Face.Axis
open MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

variable {σ τ : Type} {e : σ ↪ τ} {v : τ → MvPolynomial σ ℝ}
variable {F : MvPolynomial σ ℝ} {G : MvPolynomial τ ℝ} {j : ℕ}

def Fixed (e : σ ↪ τ) (v : τ → MvPolynomial σ ℝ) := ∀ i, v (e i) = X i
def Outside (e : σ ↪ τ) (v : τ → MvPolynomial σ ℝ) :=
  ∀ k, k ∉ Set.range e → ∃ c : ℝ, v k = C c
def ZeroOutside (e : σ ↪ τ) (v : τ → MvPolynomial σ ℝ) :=
  ∀ k, k ∉ Set.range e → v k = 0

lemma fixed_rename (hi : Fixed e v) (F : MvPolynomial σ ℝ) :
    aeval v (rename e F) = F := by
  rw [aeval_rename,show v ∘ e = X from funext hi]
  exact rename_id_apply _

lemma hom (hi : Fixed e v) (ho : ZeroOutside e v) (hg : IsHomogeneous G j) :
    IsHomogeneous (aeval v G) j := by
  have h (i : τ) : IsHomogeneous (v i) 1 := by
    by_cases he : i ∈ Set.range e
    · obtain ⟨k,rfl⟩ := he
      rw [hi k]
      exact isHomogeneous_X _ _
    rw [ho i he]
    exact isHomogeneous_zero ..
  simpa only [one_mul] using hg.aeval v h

lemma mon_degree (hi : Fixed e v) (ho : Outside e v) (a : τ →₀ ℕ) (c : ℝ) :
    (aeval v (monomial a c)).totalDegree ≤ a.degree := by
  rw [aeval_monomial,algebraMap_eq]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finset_prod ..).trans ?_
  show (∑ i ∈ a.support, (v i^a i).totalDegree) ≤ ∑ i ∈ a.support, a i
  apply sum_le_sum
  intro i _
  by_cases he : i ∈ Set.range e
  · obtain ⟨k,rfl⟩ := he
    rw [hi k,totalDegree_X_pow]
  obtain ⟨r,hr⟩ := ho i he
  rw [hr,←map_pow,totalDegree_C]
  exact Nat.zero_le _

lemma degree (hi : Fixed e v) (ho : Outside e v) (G : MvPolynomial τ ℝ) :
    (aeval v G).totalDegree ≤ G.totalDegree := by
  conv_lhs => rw [G.as_sum,map_sum]
  exact totalDegree_finsetSum_le (fun a ha =>
    (mon_degree hi ho a _).trans (le_totalDegree ha))

lemma outside_factor (a : τ →₀ ℕ) (k : τ) (hk : k ∈ a.support) :
    ∃ b : τ →₀ ℕ, a = Finsupp.single k 1 + b := by
  have hl : Finsupp.single k 1 ≤ a :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk))
  exact exists_add_of_le hl

variable [Fintype σ] [Fintype τ]

lemma fac_map (e : σ ↪ τ) (a : σ →₀ ℕ) : Moments.fac (a.embDomain e) = Moments.fac a := by
  have h {ι : Type} [Fintype ι] (u : ι →₀ ℕ) :
      Moments.fac u = u.prod (fun _ n => (n.factorial:ℝ)) :=
    (Finsupp.prod_fintype u (fun _ n => (n.factorial:ℝ)) (by simp)).symm
  rw [h,h,Finsupp.prod_embDomain]

lemma annihilate (hf : IsHomogeneous F j) (g : MvPolynomial σ ℝ) (hg : g.totalDegree < j) :
    Moments.test F g = 0 := by
  rw [Moments.test_alt]
  apply sum_eq_zero
  intro a ha
  rw [Moments.homogeneous_coeff hf a ((le_totalDegree ha).trans_lt hg),mul_zero,mul_zero]

omit [Fintype τ] in
lemma out_zero (hi : Fixed e v) (ho : Outside e v) (a : τ →₀ ℕ) (c : ℝ)
    (k : τ) (hk : k ∈ a.support) (hke : k ∉ Set.range e)
    (h : ZeroOutside e v ∨ (IsHomogeneous F j ∧ a.degree ≤ j)) :
    Moments.test F (aeval v (monomial a c)) = 0 := by
  obtain ⟨b,hb⟩ := outside_factor a k hk
  have hm : monomial a c = X k * monomial b c := by
    rw [X,monomial_mul,one_mul,hb]
  rw [hm,map_mul,aeval_X]
  rcases h with h|⟨hf,ha⟩
  · rw [h k hke,zero_mul,map_zero]
  obtain ⟨r,hr⟩ := ho k hke
  rw [hr]
  apply annihilate hf
  refine (totalDegree_mul ..).trans_lt ?_
  rw [totalDegree_C,zero_add]
  rw [hb,map_add,Finsupp.degree_single] at ha
  exact (mon_degree hi ho b c).trans_lt (by omega)

lemma pair_term (hi : Fixed e v) (ho : Outside e v) (a : τ →₀ ℕ) (c : ℝ)
    (h : ZeroOutside e v ∨ (IsHomogeneous F j ∧ a.degree ≤ j)) :
    c * (Moments.fac a * coeff a (rename e F)) =
      Moments.test F (aeval v (monomial a c)) := by
  by_cases hs : (a.support : Set τ) ⊆ Set.range e
  · obtain ⟨b,rfl⟩ : ∃ b : σ →₀ ℕ, b.embDomain e = a :=
      ⟨_,Finsupp.embDomain_comapDomain hs⟩
    rw [fac_map,coeff_rename_embDomain]
    have hm : monomial (b.embDomain e) c = rename e (monomial b c) := by
      rw [rename_monomial,Finsupp.embDomain_eq_mapDomain]
    rw [hm,fixed_rename hi]
    have he : (monomial b c : MvPolynomial σ ℝ) = c • monomial b 1 := by
      rw [smul_monomial,smul_eq_mul,mul_one]
    rw [he,map_smul,smul_eq_mul,Moments.test_monomial]
  obtain ⟨k,hk,hke⟩ := Set.not_subset.mp hs
  have hz : coeff a (rename e F) = 0 := by
    apply coeff_rename_eq_zero
    intro b hb
    rw [←Finsupp.embDomain_eq_mapDomain e] at hb
    have hx := Finsupp.embDomain_notin_range e b k hke
    rw [hb] at hx
    exact False.elim (Finsupp.mem_support_iff.mp hk hx)
  rw [hz,mul_zero,mul_zero,out_zero hi ho a c k hk hke h]

theorem adjoint (hi : Fixed e v) (ho : Outside e v)
    (h : ZeroOutside e v ∨ (IsHomogeneous F j ∧ G.totalDegree ≤ j)) :
    Moments.test (rename e F) G = Moments.test F (aeval v G) := by
  rw [Moments.test_alt]
  conv_rhs => rw [G.as_sum,map_sum,map_sum]
  refine sum_congr rfl fun a ha => pair_term hi ho a _ (j:=j) ?_
  exact h.imp id (fun ⟨hf,hg⟩ => ⟨hf,(le_totalDegree ha).trans hg⟩)

end Persist.Harmonic.Face.Axis
