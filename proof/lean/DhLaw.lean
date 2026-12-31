import DhProducts

noncomputable section
namespace Persist.CentralJoin
open GeoJoin Harmonic Finset Growth
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

open Reeve Polynomial
variable {P Q : Body}

def extra (j : ℕ) : ℤ := (if j=1 then 1 else 0)+(if j=2 then 1 else 0)
                             - (if j=0 then 1 else 0)
def adjust (P : Body) (j : ℕ) : ℤ := (genCount P 1 j:ℤ)+extra j

theorem first_row (p : Quant P) (q : Quant Q) :
    row (D P Q) 1 = row P 1 + row Q 1 + X + X^2 - 1 := by
  haveI := p.simple.ne
  haveI := q.simple.ne
  have h := row_step p q 0
  rw [frameRow,row_zero,strip_zero,mul_one,mul_one,strip_step,row_zero,mul_one] at h
  have e : row (fuse P Q) 1-X = row P 1+row Q 1-1 :=
    Collision.First.joined P Q
  rw [Nat.zero_add] at h
  rw [h,e];ring

theorem first_add (p : Quant P) (q : Quant Q) (j : ℕ) :
    adjust (D P Q) j=adjust P j+adjust Q j := by
  have h := congrArg (fun f : ℤ[X] => f.coeff j) (first_row p q)
  dsimp only [row] at h
  simp only [coeff_sub,coeff_add,coeff_X_pow,coeff_X,coeff_one,Face.actual,
    Face.rank,part_rank] at h
  simp only [adjust,extra,Profile.unit_height]
  split_ifs at h ⊢ <;> omega

theorem generator_law (p : Quant P) (q : Quant Q) (n j : ℕ) (hn : 0 < n) :
    (genCount (D P Q) n j:ℤ)=genCount P n j + (genCount Q n j:ℤ) +
        if n=1 then extra j else 0 := by
  split
  next e =>
    subst n
    have h := first_add p q j
    unfold adjust at h
    omega
  rw [higher p q n j (by omega),Nat.cast_add,add_zero]

lemma one_grade :
    Persist.plus 1 1 ≠ 0 ∧ qdeg (Persist.plus 1 1)=1 := by
  have h : Growth.flip (Persist.plus 1 1) = 1 + C X * X := by
    simp only [Persist.plus,pow_one,map_add,map_one,map_mul,flip_CX,flip_X,mul_comm]
  have he : qdeg (Persist.plus 1 1) = 1 := by
    have hd : (C X * X : BiPoly).natDegree = 1 := by simp
    rw [qdeg,h,natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_one,hd];omega),hd]
  refine ⟨?_,he⟩
  intro hz
  rw [hz,qdeg,map_zero,natDegree_zero] at he
  omega

def Price (P : Body) (y : ℕ) : Prop :=
  ∃ h : RationalAt false P, amount false P h = y

theorem Price.both {y : ℕ} (u : Price P y) (p : Quant P) : Exhibits P y y := by
  haveI := p.simple.ne
  obtain ⟨h,hx⟩ := u
  let g := RationalSeries.rep (F:=series false P) h
  have hn := g.num_ne (model false P).nz
  let A := RationalSeries.num (F:=series false P) h
  let B := RationalSeries.denom (F:=series false P) h
  have ho : Clearing (series true P) (X*A) B := by
    refine ⟨g.nz,?_⟩
    rw [p.open_series,←closed,mul_left_comm,g.eq,Polynomial.coe_mul,Polynomial.coe_X]
  refine ⟨h,ho.rat,hx,?_⟩
  rw [amount_of ho.rat (model _ _) ho,qdeg_mul X_ne_zero hn,
      show qdeg X = 0 by rw [qdeg,flip_X,natDegree_C],zero_add]
  exact hx

theorem Price.join {u v : ℕ} (a : Price P u) (b : Price Q v) (p : Quant P) (q : Quant Q) :
    Price (D P Q) (u+v) := by
  haveI := p.simple.ne
  haveI := q.simple.ne
  haveI := (quant p q).simple.ne
  obtain ⟨ca,hx⟩ := a
  obtain ⟨cb,hy⟩ := b
  have ha : RationalSeries (grades P) := by rw [←closed];exact ca
  have hb : RationalSeries (grades Q) := by rw [←closed];exact cb
  have f := RationalSeries.rep (F:=grades P) ha
  have g := RationalSeries.rep (F:=grades Q) hb
  rw [amount_of ca (actual P) f] at hx
  rw [amount_of cb (actual Q) g] at hy
  have hn := f.num_ne (actual P).nz
  have hm := g.num_ne (actual Q).nz
  have hl := bn_nonzero 1 0 (by decide)
  have hr := bn_nonzero 1 2 (by decide)
  have k := one_grade.1
  have hc : Clearing (grades (D P Q))
      (bn 1 0 * Persist.plus 1 1 * ha.num * hb.num)
      (bn 1 2 * ha.denom * hb.denom) := by
    refine ⟨mul_ne_zero (mul_ne_zero hr f.nz) g.nz,?_⟩
    simp only [Polynomial.coe_mul,←f.eq,←g.eq]
    linear_combination ((ha.denom:GradedSeries)*(hb.denom:GradedSeries)) * D_grades p q
  have hd : RationalAt false (D P Q) := by rw [RationalAt,closed];exact hc.rat
  refine ⟨hd,?_⟩
  rw [amount_of hd (actual _) hc,dim_D p.simple q.simple,
    qdeg_mul (mul_ne_zero (mul_ne_zero hl k) hn) hm,
    qdeg_mul (mul_ne_zero hl k) hn,qdeg_mul hl k,
    qdeg_mul (mul_ne_zero hr f.nz) g.nz,qdeg_mul hr f.nz,qdeg_bn,qdeg_bn,one_grade.2]
  omega

end Persist.CentralJoin
