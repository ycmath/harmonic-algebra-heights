import LegacyGrammar

/-! Carries the grammar along Twelve.Join's YsList.lean proof.
No new balance computation is assumed or substituted. -/
noncomputable section
namespace Persist.Horizon.Audit.Legacy
open GeoJoin Harmonic Growth CentralJoin Reader
open scoped Classical ENat
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
open Twelve.Join
def Marked (m a b : ℕ) (f : Signal) : Prop :=
  ∃ P Q : Body, Generated P ∧ Generated Q ∧ Realizes P m a ∧ Realizes Q m b ∧ Joint.Ordinary.Equal P Q ∧
    ∀ n j,0<n → (genCount P n j:ℤ)-genCount Q n j=f n j

def MarkedEntry (m a b : ℕ) (f : Signal) : Prop :=
  (m=0 ∧ a=0 ∧ b=0 ∧ f=0) ∨ Marked m a b f

variable {m k a b u v : ℕ} {f g : Signal}

theorem Marked.add (p : Marked m a b f) (q : Marked k u v g) :
    Marked (m+k) (a+u) (b+v) (f+g) := by
  obtain ⟨P,Q,mp,mq,hp,hq,he,hs⟩ := p
  obtain ⟨R,S,mr,ms,hr,ht,ha,hb⟩ := q
  let v : P.V := hp.1.ne.some
  let w : Q.V := hq.1.ne.some
  have qR := Joint.Trade.Threshold.from_realizes hr
  have qT := Joint.Trade.Threshold.from_realizes ht
  refine ⟨Vertex.S P R v,Vertex.S Q S w,.insert v mp mr,.insert w mq ms,joined v hp hr,joined w hq ht,
    ordinary v w qR qT he ha,?_⟩
  intro n j hn
  rw [delta v w qR qT n j hn,Pi.add_apply,Pi.add_apply,hs _ _ hn,hb _ _ hn]

theorem Marked.swap (p : Marked m a b f) : Marked m b a (-f) := by
  obtain ⟨P,Q,mp,mq,hp,hq,he,hs⟩ := p
  refine ⟨Q,P,mq,mp,hq,hp,fun n => (he n).symm,?_⟩
  intro n j hn
  rw [Pi.neg_apply,Pi.neg_apply,←hs _ _ hn]
  ring

theorem MarkedEntry.add (p : MarkedEntry m a b f) (q : MarkedEntry k u v g) :
    MarkedEntry (m+k) (a+u) (b+v) (f+g) := by
  rcases p with ⟨rfl,rfl,rfl,rfl⟩|p
  · simpa using q
  rcases q with ⟨rfl,rfl,rfl,rfl⟩|q
  · simpa [MarkedEntry] using (show MarkedEntry m a b f from Or.inr p)
  exact Or.inr (p.add q)

theorem Marked.times (p : Marked m a b f) (r : ℕ) :
    MarkedEntry (r*m) (r*a) (r*b) (fun n j => (r:ℤ)*f n j) := by
  induction r with
  | zero =>
    left
    simp
    rfl
  | succ r ih =>
    have e : (fun n j => (((r+1:ℕ):ℤ))*f n j) = (fun n j => (r:ℤ)*f n j) + f := by
      funext n j
      simp [add_mul]
    rw [e,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    exact ih.add (Or.inr p)

def OurSeeds : Prop :=
  ∀ t : Twelve.Data, Realizes (Twelve.body t true) (4+t.k+t.l) 1 ∧
    Realizes (Twelve.body t false) (4+t.k+t.l) 0 ∧
    Joint.Ordinary.Equal (Twelve.body t true) (Twelve.body t false)

theorem one_block (hc : OurSeeds) (t : Twelve.Data) :
    Marked (4+t.k+t.l) 1 0 (inc t) :=
  ⟨Twelve.body t true,Twelve.body t false,.seed ..,.seed ..,(hc t).1,(hc t).2.1,(hc t).2.2,fun _ _ _ => rfl⟩

theorem signed (hc : OurSeeds) (t : Twelve.Data) (z : ℤ) :
    MarkedEntry (z.natAbs*(4+t.k+t.l)) z.toNat (-z).toNat (fun n j => z*inc t n j) := by
  by_cases h : 0≤z
  · have e : z.natAbs=z.toNat := by omega
    have h₁ : (-z).toNat=0 := by omega
    have h₂ := (one_block hc t).times z.toNat
    rw [Nat.mul_one,Nat.mul_zero,Int.toNat_of_nonneg h] at h₂
    rwa [e,h₁]
  have e : z.natAbs=(-z).toNat := by omega
  have h₁ : z.toNat=0 := by omega
  have h₂ := (one_block hc t).swap.times (-z).toNat
  rw [Nat.mul_zero,Nat.mul_one,Int.toNat_of_nonneg (by omega : 0≤-z)] at h₂
  rw [e,h₁]
  simpa only [Pi.neg_apply,neg_mul_neg] using h₂

lemma catalog (hc : OurSeeds) (l : List (Twelve.Data × ℤ)) :
    MarkedEntry (mass l) (Twelve.Join.plus l) (Twelve.Join.minus l) (balance l) := by
  induction l with
  | nil =>
    left
    refine ⟨rfl,rfl,rfl,?_⟩
    funext n j
    rfl
  | cons z l ih =>
    have e : balance (z::l) = (fun n j => z.2*inc z.1 n j) + balance l := by
      funext n j
      simp [balance]
    rw [e]
    simpa only [mass,Twelve.Join.plus,Twelve.Join.minus,List.map_cons,List.sum_cons] using (signed hc z.1 z.2).add ih

theorem generated_balance (hc : OurSeeds) (l : List (Twelve.Data × ℤ))
    (hp : 0 < mass l) (he : ∀ n j,0<n → balance l n j=0) :
    ∃ P Q, Generated P ∧ Generated Q ∧ Realizes P (mass l) (Twelve.Join.plus l) ∧ Realizes Q (mass l) (Twelve.Join.minus l) ∧
      Joint.Ordinary.Equal P Q ∧ Sheets.same P Q := by
  rcases catalog hc l with ⟨hz,_⟩|⟨P,Q,mp,mq,p,q,h,hf⟩
  · omega
  refine ⟨P,Q,mp,mq,p,q,h,?_⟩
  intro n j hn
  have e := (hf n j hn).trans (he n j hn)
  exact Int.ofNat_inj.mp (sub_eq_zero.mp e)

theorem actual631 :
    ∃ P Q : Body, Generated P ∧ Generated Q ∧ Realizes P 631 40 ∧
      Realizes Q 631 39 ∧ Joint.Shared P Q := by
  have h := generated_balance Twelve.Match.realize Twelve.Read.plan
    (by rw [Twelve.Read.sample_mass]; decide) Twelve.Read.exact_balance
  rw [Twelve.Read.sample_mass,Twelve.Read.sample_plus,Twelve.Read.sample_minus] at h
  obtain ⟨P,Q,p,q,hp,hq,s,g⟩ := h
  exact ⟨P,Q,p,q,hp,hq,Joint.shared hp hq s g⟩

end Persist.Horizon.Audit.Legacy
