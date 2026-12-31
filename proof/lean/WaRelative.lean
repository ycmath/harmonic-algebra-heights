import UyLaw

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

/-- A finite prescription for the quotient E_P/E_Q, expressed after
cross multiplication. The request lists the nonconstant correction. -/
def targetSeries (m : ℕ) (p : PS) : PS :=
  1 + PowerSeries.C (q^m) * p

def Conforming (n : ℕ) (p : PS) : Prop :=
  cf 0 p=0 ∧ cf 1 p=0 ∧ ∀ i, i≤n → (cf i p).eval 1=0

def Covered (n m : ℕ) (p : PS) : Prop :=
  ∀ i, i≤n → (cf i p).natDegree ≤ m

def agrees (n : ℕ) (t : Trace) (F : PS) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → cf i t.2.2 = cf i (jet F)

def RelativeRows (n m : ℕ) (P Q : Body) (p : PS) : Prop :=
  ∀ i, i≤n → cf i (grades P)=cf i (grades Q * targetSeries m p)

theorem target_constant {n : ℕ} {p : PS} (e : Conforming n p) (m : ℕ) :
    constantCoeff (targetSeries m p)=1 := by
  have h : constantCoeff p=0 := by rw [←coeff_zero_eq_constantCoeff];exact e.1
  simp [targetSeries,h]

theorem target_coeff (m : ℕ) (p : PS) (i : ℕ) :
    cf i (targetSeries m p)=(if i=0 then 1 else 0)+q^m*cf i p := by
  rw [targetSeries,map_add,cf,coeff_one,coeff_C_mul]

theorem target_first {n : ℕ} {p : PS} (e : Conforming n p) (m : ℕ) :
    cf 1 (jet (targetSeries m p))=0 := by
  rw [jet_rec _ (target_constant e _),target_coeff m p 1,e.2.1]
  simp [cf,coeff_zero_eq_constantCoeff]

end Persist.Horizon.Book
