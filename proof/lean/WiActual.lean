import WdLaw

/-! A closed class can test the simplex together with its dimension
and its obstruction. These are the only operations used to turn a
formal integral combination into an actual pair. -/
noncomputable section
namespace Persist.Horizon.Book.Paired
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

abbrev Property := Body → ℕ → ℕ → Prop

class Closed (C : Property) : Prop where
  point : C GeoJoin.pure 0 0
  segment : C (D GeoJoin.pure GeoJoin.pure) 1 0
  seed : ∀ [_c : Scale] (t : Data) (s : Bool), C (body t s) (4+t.k+t.l) (if s then 1 else 0)
  insert : ∀ {P Q : Body} {d e a b : ℕ} (v : P.V),
    Realizes P d a → Realizes Q e b → C P d a → C Q e b → C (Vertex.S P Q v) (d+e) (a+b)

structure Member (C : Property) (P : Body) (d a : ℕ) : Prop where
  real : Realizes P d a
  prop : C P d a

def ActualIn (C : Property) (d : ℕ) (t : Trace) : Prop :=
  ∃ (P Q : Body) (r a b : ℕ), Member C P r a ∧ Member C Q r b ∧
    Joint.Ordinary.Equal P Q ∧ (a:ℤ)-b=t.1 ∧
    jet (grades P)-jet (grades Q) = t.2.2 ∧
    (∀ n j, 2≤n → (genCount P n j:ℤ)-genCount Q n j =
      (q^(d*(n-2))*t.2.1).coeff j)

variable {C : Property} {d : ℕ} {t u : Trace}

variable [Closed C]

theorem Member.join {P Q : Body} {d e a b : ℕ} (p : Member C P d a)
    (q₀ : Member C Q e b) (v : P.V) : Member C (Vertex.S P Q v) (d+e) (a+b) :=
  ⟨Twelve.Join.joined v p.real q₀.real,Closed.insert v p.real q₀.real p.prop q₀.prop⟩

theorem ActualIn.of_valid {l : Word} (h : Valid d l) : ActualIn C d (entry d l) := by
  obtain ⟨c,rfl,hw⟩ := h
  letI : Scale := c
  obtain ⟨s,he,hg⟩ := realize l hw
  obtain ⟨hp,hq,ho⟩ := Match.realize s
  refine ⟨body s true,body s false,4+s.k+s.l,1,0,⟨hp,Closed.seed s true⟩,
    ⟨hq,Closed.seed s false⟩,ho,?_,?_,hg⟩
  · simp [entry]
  rw [he,he]
  rfl

theorem ActualIn.zero (d : ℕ) : ActualIn C d 0 := by
  have h : Member C GeoJoin.pure 0 0 := ⟨Joint.Trade.point_core.realizes,Closed.point⟩
  refine ⟨GeoJoin.pure,GeoJoin.pure,0,0,0,h,h,fun _ => rfl,?_,?_,?_⟩
  · simp
  · simp
  intro n j _
  simp

theorem ActualIn.add (h : ActualIn C d t) (k : ActualIn C d u) : ActualIn C d (t+u) := by
  obtain ⟨P,Q,r,a,b,hp,hq,ho,hη,hj,hg⟩ := h
  obtain ⟨R,T,s,c,e,hr,ht,ko,kη,kj,kg⟩ := k
  let v : P.V := hp.real.1.ne.some
  let w : Q.V := hq.real.1.ne.some
  have qR := Joint.Trade.Threshold.from_realizes hr.real
  have qT := Joint.Trade.Threshold.from_realizes ht.real
  refine ⟨Vertex.S P R v,Vertex.S Q T w,r+s,a+c,b+e,
    hp.join hr v,hq.join ht w,
    Twelve.Join.ordinary v w qR qT ho ko,?_,?_,?_⟩
  · rw [Prod.fst_add,←hη,←kη,Nat.cast_add,Nat.cast_add]
    ring
  · rw [jet_vertex v qR,jet_vertex w qT,Prod.snd_add,Prod.snd_add,←hj,←kj]
    abel
  intro n j hn
  rw [Twelve.Join.delta v w qR qT n j (by omega),hg n j hn,kg n j hn,
    Prod.snd_add,Prod.fst_add,mul_add,Polynomial.coeff_add]

omit [Closed C] in
theorem ActualIn.neg (h : ActualIn C d t) : ActualIn C d (-t) := by
  obtain ⟨P,Q,r,a,b,hp,hq,ho,hη,hj,hg⟩ := h
  refine ⟨Q,P,r,b,a,hq,hp,fun n => (ho n).symm,?_,?_,?_⟩
  · rw [Prod.fst_neg,←hη,neg_sub]
  · rw [Prod.snd_neg,Prod.snd_neg,←hj,neg_sub]
  intro n j hn
  rw [Prod.snd_neg,Prod.fst_neg,mul_neg,Polynomial.coeff_neg,←hg n j hn,neg_sub]

theorem ActualIn.smul (h : ActualIn C d t) (a : ℤ) : ActualIn C d (a • t) := by
  induction a using Int.induction_on with
  | zero => rw [zero_smul]; exact ActualIn.zero d
  | succ i ih =>
    rw [add_smul,one_smul]
    exact ih.add h
  | pred i ih =>
    rw [sub_smul,one_smul,sub_eq_add_neg]
    exact ih.add h.neg

theorem actual (C : Property) [Closed C] {d M B : ℕ} {t : Trace} (h : t ∈ Cells d M B) : ActualIn C d t := by
  unfold Cells at h
  refine Submodule.span_induction (p := fun t _ => ActualIn C d t) ?_ (ActualIn.zero d)
    (fun _ _ _ _ hp hq => hp.add hq) (fun a _ _ hp => hp.smul a) h
  rintro _ ⟨l,hl,_,rfl⟩
  exact ActualIn.of_valid hl

end Persist.Horizon.Book.Paired
