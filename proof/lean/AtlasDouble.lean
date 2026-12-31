import AtlasBasic

/-! The two-level operation adds a good variable of period two. Its
two packet summands use heights n and n+1 in a genuine induction. -/
noncomputable section
namespace Persist.Horizon.Audit.Cone.Atlas
open GeoJoin Harmonic MvPolynomial CentralJoin
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000
variable {P Q : Body} {a b : ℕ}

def doubleE (p : Chart P a) (q : Chart Q b) : (D P Q).A → ℕ :=
  fun i => i.elim 2 (Sum.elim p.e q.e)

def doubleJ (p : Chart P a) (q : Chart Q b) : Finset (D P Q).A :=
  (p.J.disjSum q.J).map Function.Embedding.some

lemma none_good (p : Chart P a) (q : Chart Q b) :
    (none : Option (P.A ⊕ Q.A)) ∉ doubleJ p q := by
  simp [doubleJ]

lemma some_inl (p : Chart P a) (q : Chart Q b) (i : P.A) :
    some (Sum.inl i) ∈ doubleJ p q ↔ i ∈ p.J := by
  exact (Finset.mem_map' Function.Embedding.some).trans Finset.inl_mem_disjSum

lemma some_inr (p : Chart P a) (q : Chart Q b) (i : Q.A) :
    some (Sum.inr i) ∈ doubleJ p q ↔ i ∈ q.J := by
  exact (Finset.mem_map' Function.Embedding.some).trans Finset.inr_mem_disjSum

lemma fit_double (p : Chart P a) (q : Chart Q b) (hp : Quant P) (hq : Quant Q) (n : ℕ) :
    ∀ j, ∀ F ∈ part (D P Q) n j, Fits (doubleE p q) (doubleJ p q) n F := by
  induction n with
  | zero =>
    intro j F hF
    exact zero_height _ _ hF
  | succ n ih =>
    intro j F hF
    rw [CentralJoin.packet_span hp hq] at hF
    refine fits_span ?_ hF
    rintro _ (⟨r,s,i,k,hrs,_,f,hf,g,hg,rfl⟩|⟨k,_,f,hf,rfl⟩|⟨k,_,f,hf,rfl⟩)
    · rw [←hrs]
      apply fits_product (n:=r) (m:=s)
      · exact fits_rename (Face.inclL P Q) (fun _ => rfl)
          (fun i => (some_inl p q i).mp) (p.fit r i f hf)
      exact fits_rename (Face.inclR P Q) (fun _ => rfl)
        (fun i => (some_inr p q i).mp) (q.fit s k g hg)
    · rw [Nat.add_comm n 1]
      have h := fits_one_axis (e:=doubleE p q) none rfl (none_good p q) 1 (by decide)
      rw [pow_one] at h
      exact fits_product h (ih k f hf)
    rw [Nat.add_comm n 1]
    exact fits_product (fits_one_axis (e:=doubleE p q) none rfl (none_good p q) 2 le_rfl)
      (ih k f hf)

def double (p : Chart P a) (q : Chart Q b) (hp : Quant P) (hq : Quant Q) :
    Chart (D P Q) (a+b) where
  e := doubleE p q
  J := doubleJ p q
  pos := by
    rintro (_|(i|i))
    · exact show 0<2 by decide
    · exact p.pos i
    exact q.pos i
  count := by rw [doubleJ,Finset.card_map,Finset.card_disjSum,p.count,q.count]
  fit := fit_double p q hp hq
  present := by
    rintro (_|(i|i)) hi
    · exact CentralJoin.square_part hp hq
    · have h := CentralJoin.left_part Q
        (p.present i (fun h => hi ((some_inl p q i).mpr h)))
      rw [Face.left,map_pow,rename_X] at h
      exact h
    have h := CentralJoin.right_part P
      (q.present i (fun h => hi ((some_inr p q i).mpr h)))
    rw [Face.right,map_pow,rename_X] at h
    exact h
  shifts := by
    rintro (_|(i|i)) hi m
    · exact (none_good p q hi).elim
    · have h := CentralJoin.left_part Q (p.shifts i ((some_inl p q i).mp hi) m)
      rw [Face.left,map_pow,rename_X] at h
      exact h
    have h := CentralJoin.right_part P (q.shifts i ((some_inr p q i).mp hi) m)
    rw [Face.right,map_pow,rename_X] at h
    exact h

end Persist.Horizon.Audit.Cone.Atlas
