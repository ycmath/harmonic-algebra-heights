import PersJoinBasis

/-!
Use the free-join tests and dimension argument of P10 (JoinLift, JoinDual,
JoinRank, JoinCard) with just the two geometric inputs those steps need:
nested dilates and finite scenes.  The profile construction supplies the
remaining linear algebra for each factor.
-/
noncomputable section
namespace Persist.Join
open GeoJoin GeoJoin.Lift Finset
open scoped Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 160000

variable {P Q : Body} {A : Code P} {B : Code Q} {n L : ℕ}

theorem based_fuse (P : Body) (hq : Based Q) : Based (fuse P Q) := by
  obtain ⟨k,hk⟩ := hq
  refine ⟨Sum.inr k,?_⟩
  funext j
  change Option (P.A ⊕ Q.A) at j
  rcases j with _|(_|_) <;> simp [fuse,hk]

theorem sizes (fp : ∀ n, Finite (Scene P n)) (fq : ∀ n, Finite (Scene Q n)) (ha : Basis A) (hb : Basis B)
    (F : ℕ → A.D × B.D × ℂ → Poly (fuse P Q)) :
    (∀ n,Finite (Level (joined A B F) n)) ∧
    ∀ n,Nat.card (Level (joined A B F) n)=Nat.card (Scene (fuse P Q) n) := by
  haveI := ha.finite
  haveI := hb.finite
  haveI := fp
  haveI := fq
  constructor
  · intro n
    exact Finite.of_equiv _ (sliceEq A B F n).symm
  intro n
  rw [Nat.card_congr (sliceEq A B F n),Nat.card_congr (sections P Q n),
    Nat.card_sigma,Nat.card_sigma]
  exact sum_congr rfl (fun i _ => by simp only [Nat.card_prod,ha.count,hb.count])

theorem based_pair_inside {a : A.I} {b : B.I} {s : Sample P} {t : Sample Q} (hp : Based P) (hq : Based Q)
    (hs : Cert A a s) (ht : Cert B b t) (r : ℕ) :
    ∀ i, inside (fuse P Q) (A.cost a + B.cost b + r) ((pair s t (A.cost a) r).pt i) := by
  rintro ⟨i,j,k⟩
  have hk := k.isLt
  have hl := enlarge hp (show A.cost a ≤ A.cost a + k.val by omega) (hs.inside i)
  have hr := enlarge hq (show B.cost b ≤ B.cost b + (r - k.val) by omega) (ht.inside j)
  have he := inside_point hl hr
  rw [show A.cost a + k.val + (B.cost b + (r - k.val)) = A.cost a + B.cost b + r by omega] at he
  exact he

theorem based_lift_test (A : Code P) (B : Code Q) (ha : Basis A) (hb : Basis B)
    (hp : Based P) (hq : Based Q) :
    ∀ i, Test (joined A B (liftProbe A B)) i := by
  rintro ⟨a,b,r⟩
  obtain ⟨s,hs⟩ := (cert_iff A a).mp (ha.test a)
  obtain ⟨t,ht⟩ := (cert_iff B b).mp (hb.test b)
  apply (cert_iff _ _).mpr
  exact ⟨GeoJoin.Lift.pair s t (A.cost a) r, based_pair_inside hp hq hs ht r,
    pair_low hs ht r, pair_top ha hb hs ht r⟩

theorem merge_basis_of_based (hp : Based P) (hq : Based Q)
    (fp : ∀ n, Finite (Scene P n)) (fq : ∀ n, Finite (Scene Q n))
    (ha : Basis A) (hb : Basis B) : Basis (merge A B) := by
  obtain ⟨hf,hc⟩ := sizes fp fq ha hb (liftProbe A B)
  exact ⟨hf,hc,joined_ind ha hb _,lift_degree A B ha hb,based_lift_test A B ha hb hp hq⟩

theorem based_witness (hp : Based P) (ha : Basis A) (i : Level A n) :
    ∃ φ : Module.Dual ℂ (Scene P n → ℂ),
      (∀ L : ℕ,L < A.ord i.val → φ ∈ (degreeFiltration P n L).dualAnnihilator) ∧
      ∀ y : A.D, ∀ z, z ≤ A.ord i.val →
        φ (column n (A.probe z y)) =
        if z=A.ord i.val then A.sym i.val y else 0 := by
  obtain ⟨S,hS,x,c,hx,hf,hg⟩ := ha.test i.val
  let f := fun i' => (⟨x i',enlarge hp i.property (hx i')⟩ : Scene P n)
  let φ : Module.Dual ℂ (Scene P n → ℂ) :=
    ∑ i', c i' • LinearMap.proj (R:=ℂ) (φ:=fun _ : Scene P n => ℂ) (f i')
  have he (M : Poly P) : φ (column n M)=∑ i',c i'*read P (x i') M := by
    simp only [φ,column,f,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.proj_apply,smul_eq_mul]
  refine ⟨φ,?_,?_⟩
  · intro L hL
    apply (Submodule.mem_dualAnnihilator φ).mpr
    rintro g ⟨M,hm,hg'⟩
    have hh : column n M = g := funext hg'
    rw [←hh,he,hf _ (hm.trans_lt hL)]
  intro y z hz
  rw [he]
  rcases hz.eq_or_lt with ht|ht
  · subst z; rw [if_pos rfl,hg]
  rw [if_neg ht.ne,hf _ ((ha.degree z y).trans_lt ht)]

theorem based_rank (hp : Based P) (fp : ∀ n, Finite (Scene P n)) (ha : Basis A) (n L : ℕ) [Fintype (Level A n)] :
    h P n L=(univ.filter (fun i : Level A n => A.ord i.val ≤ L)).card := by
  haveI := fp n
  letI := Fintype.ofFinite (Scene P n)
  choose r hr using based_witness (n:=n) hp ha
  let W := degreeFiltration P n L
  let lo := univ.filter (fun i : Level A n => A.ord i.val ≤ L)
  let hi := univ.filter (fun i : Level A n => ¬A.ord i.val ≤ L)
  have eb (T : Finset (Level A n)) :
      Function.Injective (fun i : ↥T => i.val.val) :=
    fun a b h => Subtype.ext (Subtype.ext h)
  let R := fun i : ↥lo => (r i.val).domRestrict W
  have rl : LinearIndependent ℂ R := by
    refine lower_ind ha.independent (fun i : ↥lo => i.val.val) (eb lo) R ?_
    intro i y
    have h₁ : A.ord i.val.val ≤ L := (mem_filter.mp i.property).2
    exact ⟨⟨column n (A.probe (A.ord i.val.val) y),
       in_stage ((ha.degree ..).trans h₁)⟩,fun k hk => (hr k.val).2 y _ hk⟩
  have lower : lo.card ≤ Module.finrank ℂ W := by
    have he := rl.fintype_card_le_finrank
    rw [Fintype.card_coe] at he
    exact he.trans_eq (Module.Basis.ofVectorSpace ℂ W).toDualEquiv.finrank_eq.symm
  let a : ↥hi → W.dualAnnihilator := fun i =>
    ⟨r i.val, (hr i.val).1 L (lt_of_not_ge (mem_filter.mp i.property).2)⟩
  have rh : LinearIndependent ℂ a := by
    apply LinearIndependent.of_comp W.dualAnnihilator.subtype
    refine lower_ind ha.independent (fun i : ↥hi => i.val.val) (eb hi) _ ?_
    intro i y
    exact ⟨column n (A.probe (A.ord i.val.val) y),fun k hk => (hr k.val).2 y _ hk⟩
  have upper : hi.card ≤ Module.finrank ℂ W.dualAnnihilator := by
    simpa only [Fintype.card_coe] using rh.fintype_card_le_finrank
  have he := ha.count n
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at he
  have ht : lo.card + hi.card = Fintype.card (Scene P n) :=
    (card_filter_add_card_filter_not (s:=univ)
      (fun i : Level A n => A.ord i.val ≤ L)).trans ((card_univ).trans he)
  have hs := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [Module.finrank_pi] at hs
  change Module.finrank ℂ W = lo.card
  omega

theorem based_layer (hp : Based P) (fp : ∀ n, Finite (Scene P n)) (ha : Basis A) (n L : ℕ) [Fintype (Level A n)] :
    ehr P n L=(univ.filter (fun i : Level A n => A.ord i.val=L)).card := by
  have h := based_rank hp fp ha n
  unfold ehr
  cases L with
  | zero => simp [h]
  | succ L =>
    rw [if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,h,h]
    let s : Finset (Level A n) := univ.filter (fun i => A.ord i.val ≤ L+1)
    have hle : s.filter (fun i => A.ord i.val ≤ L) = univ.filter (fun i => A.ord i.val ≤ L) := by
      ext i
      simp [s]
      omega
    have heq : s.filter (fun i => ¬A.ord i.val ≤ L) =
        univ.filter (fun i => A.ord i.val = L+1) := by
      ext i
      simp [s]
      omega
    have he := card_filter_add_card_filter_not (s:=s) (fun i => A.ord i.val ≤ L)
    rw [hle,heq] at he
    rw [← he, Nat.add_sub_cancel_left]

end Persist.Join
