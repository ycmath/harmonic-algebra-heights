import UkLow

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

def chargeSwitch (x : Switch) := price x.1
def budget (s : List Switch) := (s.map chargeSwitch).sum

@[simp] theorem budget_append (x y : List Switch) :
    budget (x++y)=budget x+budget y := by simp [budget]

@[simp] theorem budget_cons (a : Switch) (l : List Switch) :
    budget (a::l)=chargeSwitch a + budget l := rfl

@[simp] theorem budget_nil : budget []=0 := rfl

@[simp] theorem price_append (x y : Word) : price (x++y)=price x+price y := by
  simp [price]

@[simp] theorem price_fill (n : ℕ) : price (fill n)=n := by simp [price,fill]

@[simp] theorem price_repeat (n a b : ℕ) : price (List.replicate n (a,b))=n*a := by
  simp [price]

@[simp] theorem price_nil : price []=0 := rfl
@[simp] theorem price_cons (x : Letter) (w : Word) : price (x::w)=x.1+price w := rfl

section Choices
variable [inst : Scale] (M B : ℕ)
def Ready (x : Letter) :=
  permits x ∧ 0<x.1 ∧ x.1≤M ∧ (x.2=0 ∨ (x.1 ∣ x.2 ∧ B≤x.2))
def AllReady (w : Word) := ∀ x∈w, Ready M B x
def Clean (x : Switch) :=
  AllReady M B x.1 ∧ AllReady M B x.2 ∧ price x.1=price x.2
def Safe (s : List Switch) := ∀ x∈s,Clean M B x

variable {M B} {a b : Word} {x y : List Switch}

@[simp] theorem good_app : AllReady M B (a++b) ↔ AllReady M B a ∧ AllReady M B b := by
  simp only [AllReady,List.mem_append,or_imp,forall_and]

@[simp] theorem safe_app : Safe M B (x++y) ↔ Safe M B x ∧ Safe M B y := by
  simp only [Safe,List.mem_append,or_imp,forall_and]

lemma ready_pure (a : ℕ) (ha : chain a) (hm : a≤M) : Ready M B (a,0) :=
  ⟨⟨ha,Or.inl rfl⟩,(inst.admissible a ha).1,hm,Or.inl rfl⟩

lemma ready_attach (a b : ℕ) (ha : chain a) (hb : chain b) (hab : a ∣ b)
    (hm : a≤M) (hl : B≤b) : Ready M B (a,b) :=
  ⟨⟨ha,Or.inr ⟨hab,hb⟩⟩,(inst.admissible a ha).1,hm,Or.inr ⟨hab,hl⟩⟩

lemma all_fill (n : ℕ) (hm : 1≤M) : AllReady M B (fill n) := by
  intro i hi
  have h := (List.mem_replicate.mp hi).2
  subst i
  exact ready_pure _ one_chain hm
end Choices

end Persist.Horizon.Book
