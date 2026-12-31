import WmLinear

noncomputable section
open GeoJoin Persist Persist.Horizon Persist.Horizon.Reader Persist.CentralJoin
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 260000

namespace RefereeAudit
variable [sc : Scale]

def active (t : Data) (i : Lane t) := ∃ j : Slots t, t.p j = i

def printed (t : Data) : Prop := ∀ i, ¬ active t i → t.q i = 1

def cleaned (t : Data) (i : Lane t) : ℕ := if active t i then t.q i else 1

lemma idle_weight {t : Data} {i : Lane t} (h : ¬ active t i) : W t i = 0 := by
  unfold W amount
  exact Finset.sum_eq_zero (fun j _ => if_neg (fun h' => h ⟨j,h'⟩))

def trim (t : Data) : Data where
  k := t.k
  l := t.l
  a := t.a
  q := cleaned t
  p := t.p
  w := t.w
  total := t.total
  aux := t.aux
  ok := by
    intro i
    change OK ⟨t.a i,cleaned t i,W t i⟩
    by_cases h : active t i
    · rw [cleaned,if_pos h]
      exact t.ok i
    rw [cleaned,if_neg h,idle_weight h]
    exact pure_ok _ (t.ok i).1
  straight := t.straight
  long := by
    intro i
    change chain (block ⟨t.a i,cleaned t i,W t i⟩)
    by_cases h : active t i
    · rw [cleaned,if_pos h]
      exact t.long i
    rw [cleaned,if_neg h,idle_weight h]
    simpa only [block,mul_one,Nat.sub_zero] using t.straight i
  small := t.small
  depth := by
    intro j
    rw [cleaned,if_pos (show active t (t.p j) from ⟨j,rfl⟩)]
    exact t.depth j

lemma trim_printed (t : Data) : printed (trim t) := by
  intro i h
  exact if_neg h

lemma trim_period (t : Data) (i : Lane t) :
    period (lane (trim t) i) = period (lane t i) := by
  change period ⟨t.a i,cleaned t i,W t i⟩ = period ⟨t.a i,t.q i,W t i⟩
  by_cases h : active t i
  · rw [cleaned,if_pos h]
  have h₁ := (t.ok i).1
  have h₂ := (Geometry.block_denom t i).2.1
  simp only [lane,block,idle_weight h,Nat.sub_zero] at h₂
  rw [cleaned,if_neg h,idle_weight h]
  simp only [period,block,Nat.sub_zero,mul_one,one_mul]
  apply Nat.eq_of_mul_eq_mul_left h₁.1
  rw [Nat.mul_div_cancel' h₁.2.1,← mul_assoc,Nat.mul_div_cancel' h₂]

lemma trim_tx (t : Data) (i : Lane t) :
    tx (trim t) i = tx t i := by
  funext a
  rcases a with _|(_|(_|(_|r|j)))
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [tx,Horizon.pack,trim_period]
  by_cases h : t.p j=i
  · have ha : active t i := ⟨j,h⟩
    simp only [tx,Horizon.pack,lane,trim,cleaned,if_pos ha,W]
  simp only [tx,Horizon.pack,trim,h,if_false]

lemma trim_body (t : Data) (s : Bool) : body (trim t) s = body t s := by
  have hc : centre (trim t) s = centre t s := by
    funext a
    rcases a with _|(_|(_|(_|r|j))) <;> rfl
  have hv (i : Vert t) : raw (trim t) s i = raw t s i := by
    rcases i with _|(_|(_|(_|(_|i|j))))
    · rfl
    · funext a; rcases a with _|(_|(_|(_|r|j))) <;> rfl
    · funext a; rcases a with _|(_|(_|(_|r|j))) <;> rfl
    · funext a; rcases a with _|(_|(_|(_|r|j))) <;> rfl
    · funext a; rcases a with _|(_|(_|(_|r|j))) <;> rfl
    · exact trim_tx t i
    · funext a; rcases a with _|(_|(_|(_|r|j))) <;> rfl
  have hr : (fun i : Vert t => raw (trim t) s i - centre (trim t) s) =
            (fun i : Vert t => raw t s i - centre t s) := by
    funext i j
    exact congrArg₂ (fun x y : ℤ => x - y) (congrFun (hv i) j) (congrFun hc j)
  exact congrArg (fun mat : Vert t → Ax t → ℤ => Body.mk (Ax t) (Vert t) mat) hr

inductive PrintedFamily : Body → Prop
  | point : PrintedFamily GeoJoin.pure
  | seed [c : Scale] (t : Data) (s : Bool) : printed t → PrintedFamily (body t s)
  | insert {P Q : Body} (v : P.V) :
      PrintedFamily P → PrintedFamily Q → PrintedFamily (Vertex.S P Q v)
  | double {P Q : Body} : PrintedFamily P → PrintedFamily Q → PrintedFamily (D P Q)

omit sc in
theorem same_family (P : Body) : PrintedFamily P ↔ Family P := by
  constructor
  · intro h
    induction h with
    | point => exact Family.point
    | seed t s _ => exact Family.seed t s
    | insert v _ _ p q => exact Family.insert v p q
    | double _ _ p q => exact Family.double p q
  intro h
  induction h with
  | point => exact PrintedFamily.point
  | seed t s =>
    rw [← trim_body t s]
    exact PrintedFamily.seed (trim t) s (trim_printed t)
  | insert v _ _ p q => exact PrintedFamily.insert v p q
  | double _ _ p q => exact PrintedFamily.double p q

end RefereeAudit
