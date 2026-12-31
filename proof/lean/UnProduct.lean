import UnDegree

/-! A difference of a product splits into two terms, with the undifferenced
factor evaluated at one of the two arms. Together with shift invariance
this lets the strict degree bounds add. -/
noncomputable section
namespace Persist.Horizon.Book.Mixed
open PowerSeries
set_option maxHeartbeats 2200000

lemma Low.mul {d r i j : ℕ} {f g : PS → Pol} (hd : 0<d)
    (hf : Low d r i f) (hg : Low d r j g) :
    Low d r (i+j-1) (fun Y => f Y * g Y) := by
  induction i generalizing f g j with
  | zero =>
    rw [Low] at hf
    exact Low.of_zero hd (fun Y hy => by rw [hf Y hy,zero_mul])
  | succ i ih =>
    induction j generalizing f g with
    | zero =>
      rw [Low] at hg
      exact Low.of_zero hd (fun Y hy => by rw [hg Y hy,mul_zero])
    | succ j jh =>
      rw [show i+1+(j+1)-1=(i+j)+1 by omega, Low]
      intro a ha
      have hdf : Low d r i (delta d r a f) := by rw [Low] at hf;exact hf a ha
      have hdg : Low d r j (delta d r a g) := by rw [Low] at hg;exact hg a ha
      have p := ih hdf (hg.shift (bot d r a) (bot_one hd r a))
      have q := jh (hf.shift (top d r a) (top_one hd r a)) hdg
      rw [show i+(j+1)-1=i+j by omega] at p
      rw [show i+1+j-1=i+j by omega] at q
      have he : delta d r a (fun Y => f Y*g Y) =
          (fun Y => delta d r a f Y * g (bot d r a * Y) +
             f (top d r a * Y) * delta d r a g Y) := by
        funext Y
        dsimp only [delta]
        ring
      rw [he]
      exact p.add q

lemma off_charge (d r : ℕ) (hr : 2≤r) (A : List ℕ) (ha : ∀ a∈A,0<a)
    (P Y : PS) (i : ℕ) (hi : i < (d+1)*A.length) :
    cf i (P * (A.map (normDiff d r)).prod * Y) = 0 :=
  X_pow_dvd_iff.mp (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (all_div d r hr A ha) P) Y) i hi

lemma low_row (d r : ℕ) (hr : 2≤r) (n : ℕ) (hn : 1≤n) (P : PS) :
    Low d r n (fun Y => cf n (extractRows d (P*Y))) := by
  apply Low.of_exact
  intro A ha he Y _
  simp only [extract_cf,product_act]
  exact off_charge d r hr A ha _ _ _ (by rw [he,add_mul,one_mul];omega)

end Persist.Horizon.Book.Mixed
