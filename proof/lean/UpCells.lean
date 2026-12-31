import UkSpace
import UpFinal

/-! Each coefficient or evaluation is additive. The support restrictions
therefore hold on the full integral span, with arbitrary signs. -/
noncomputable section
namespace Persist.Horizon.Book
open PowerSeries
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

lemma cells_linear {d M B n : ℕ} {t : Trace}
    (h : t ∈ Cells d M B) (φ : Pol →+ ℤ)
    (hφ : ∀ l : Word, Fits M B l → φ (coeffSignal d n l) = 0) :
    φ (cf n t.2.2) = 0 := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,_,hl,rfl⟩ := hx
    exact hφ l hl
  | zero => simp
  | add x y _ _ hx hy => simp only [Prod.snd_add,map_add,hx,hy,zero_add]
  | smul a x _ hx =>
    change φ (cf n (a • x.2.2)) = 0
    rw [map_zsmul,map_zsmul,hx,smul_zero]

theorem cells_bottom {d M B n j : ℕ} {t : Trace}
    (hd : 0<d) (hm : 6≤M) (hb : 0<B) (h : t ∈ Cells d M B)
    (hn : 1≤n) (hj : j≤d/M) : (cf n t.2.2).coeff j=0 :=
  cells_linear (n:=n) h (Polynomial.lcoeff ℤ j).toAddMonoidHom
    (fun _ hl => bottom hd hm hb hl hn hj)

theorem cells_top {d M B n j : ℕ} {t : Trace}
    (hd : 0<d) (hm : 6≤M) (hb : 0<B) (h : t ∈ Cells d M B)
    (hn : 1≤n) (hj : n*d+n*d/B<j) : (cf n t.2.2).coeff j=0 :=
  cells_linear (n:=n) h (Polynomial.lcoeff ℤ j).toAddMonoidHom
    (fun _ hl => top hd hm hb hl hn hj)

theorem cells_vanishes {d M B : ℕ} {t : Trace}
    (h : t ∈ Cells d M B) (n : ℕ) : (cf n t.2.2).eval 1=0 :=
  cells_linear (n:=n) h (Polynomial.evalRingHom (1:ℤ)).toAddMonoidHom
    (fun l _ => vanishes d n l)

end Persist.Horizon.Book
