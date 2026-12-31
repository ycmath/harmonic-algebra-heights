import YaHit
import YbBill

/-! The sharp no-subset bound for the divisors of 12. Partition the
sub-12 denominations into two chains. Above 17, either one chain
already supplies 12, or the two can make 6+6 or 9+3. -/
noncomputable section
namespace Persist.Twelve.Pack
open Finset
open scoped Classical
set_option maxHeartbeats 1800000

def twelve {σ : Type} [Fintype σ] (w x : σ → ℕ) : Prop :=
  ∃ y ≤ x, Joint.pay w y = 12

def values : Fin 6 → ℕ := ![1,2,4,3,6,12]

lemma listed {v : ℕ} (h : denom v) : ∃ i, values i=v := by
  have hx : ∀ k : Fin 13, (0 < k.val ∧ k.val ∣ 12) → ∃ j, values j = k.val := by decide
  exact hx ⟨v,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h.2)⟩ h

lemma twos (a b n : ℕ) (h : 2*n ≤ a+2*b) :
    ∃ x y, x≤a ∧ y≤b ∧ x+2*y=2*n := by
  exact ⟨2*(n-min n b),min n b,by omega,min_le_right _ _,by omega⟩

lemma sixes (a b c : ℕ) (h : 6 ≤ a+2*b+4*c) (h₀ : 2 ≤ a+2*b) :
    ∃ x y z, x≤a ∧ y≤b ∧ z≤c ∧ x+2*y+4*z=6 := by
  obtain ⟨x,y,hx,hy,e⟩ := twos a b (3-2*min 1 c) (by omega)
  exact ⟨x,y,min 1 c,hx,hy,min_le_right _ _,by omega⟩

lemma choose (a b c d e f : ℕ) (h : 18 ≤ a+2*b+4*c+3*(d+2*e)+12*f) :
    ∃ A B C D E F, A≤a ∧ B≤b ∧ C≤c ∧ D≤d ∧ E≤e ∧ F≤f ∧
      A+2*B+4*C+3*(D+2*E)+12*F=12 := by
  by_cases hf : 1 ≤ f
  · exact ⟨0,0,0,0,0,1,by omega,by omega,by omega,by omega,by omega,hf,rfl⟩
  by_cases h1 : 12 ≤ a+2*b+4*c
  · obtain ⟨x,y,hx,hy,g⟩ := twos a b (6-2*min 3 c) (by omega)
    exact ⟨x,y,min 3 c,0,0,0,hx,hy,min_le_right _ _,by omega,by omega,by omega,by omega⟩
  by_cases h2 : 4 ≤ d+2*e
  · obtain ⟨x,y,hx,hy,g⟩ := twos d e 2 (by omega)
    exact ⟨0,0,0,x,y,0,by omega,by omega,by omega,hx,hy,by omega,by omega⟩
  by_cases h3 : 2 ≤ a+2*b
  · obtain ⟨x,y,z,hx,hy,hz,g⟩ := sixes a b c (by omega) h3
    obtain ⟨u,v,hu,hv,e⟩ := twos d e 1 (by omega)
    exact ⟨x,y,z,u,v,0,hx,hy,hz,hu,hv,by omega,by omega⟩
  exact ⟨1,0,2,1,0,0,by omega,by omega,by omega,by omega,by omega,by omega,rfl⟩

lemma subtotal (x : Fin 6 → ℕ) :
    Joint.pay values x = x 0+2*x 1+4*x 2+3*(x 3+2*x 4)+12*x 5 := by
  rw [Joint.pay]
  simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
  change 1*x 0 + (2*x 1 + (4*x 2 + (3*x 3 + (6*x 4 + 12*x 5)))) = _
  omega

theorem six (x : Fin 6 → ℕ) (h : 18 ≤ Joint.pay values x) : twelve values x := by
  rw [subtotal] at h
  obtain ⟨a,b,c,d,e,f,ha,hb,hc,hd,he,hf,g⟩ := choose _ _ _ _ _ _ h
  refine ⟨![a,b,c,d,e,f],?_,?_⟩
  · intro j
    fin_cases j
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
    exact hf
  rw [subtotal]
  exact g

end Persist.Twelve.Pack
