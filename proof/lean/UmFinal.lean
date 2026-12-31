import UfFinal
import UgQuot
import UmTail

/-! Joint realization of the two physical simplices of every legal
word. The same data realize both graded series and the generator
difference at every height from two onward. -/
noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000
variable [cap : Scale]

theorem grades_data (l : Word) (h : legalWord l) (s : Bool) :
    grades (body (data l h) s) = output L s l := by
  ext n j
  have he := (Same.refl (factor 1 0)).mul (total_cut (data l h) s (L*n))
  rw [counted (data l h) s n j,output,extract_cf,packet_eq l h s,← he (L*n) le_rfl]
  exact (slack_count _ _ _ (charge_ge (data l h) s)).symm

theorem gen_data (l : Word) (h : legalWord l) (n j : ℕ) (hn : 2 ≤ n) :
    (genCount (body (data l h) true) n j : ℤ) - genCount (body (data l h) false) n j =
      (q^(L*(n-2)) * second L (word l)).coeff j := by
  rw [counted_gen,counted_gen,Factors.none_R _ _ _ hn,Factors.T_tail _ _ _ hn,
      Nat.cast_zero,sub_zero,second,straight_eq l h]
  exact (tail_count L n j hn _ (pay_ge _ (coin_ok (data l h) true)) _
    (regular_cut (data l h) true L)).symm

theorem realize (l : Word) (h : legalWord l) :
    ∃ t : Data, (∀ s, grades (body t s) = output L s l) ∧
      ∀ n j, 2 ≤ n →
        (genCount (body t true) n j : ℤ) - genCount (body t false) n j =
          (q^(L*(n-2)) * second L (word l)).coeff j :=
  ⟨data l h,grades_data l h,gen_data l h⟩

end Persist.Horizon.Book
