import UiSection

noncomputable section
namespace Persist.Growth.Parity
open GeoJoin Reeve Polynomial Finset
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

/- Scalar coordinates of arbitrary integral affine maps on actual sites.
   The definition needs only preservation of integral convex combinations
   with real weights, so it applies to intrinsic affine spaces too. -/
variable {P : Body}

def Represents (P : Body) (x : Pt P) (c : P.V → ℝ) : Prop :=
  (∀ i,0≤c i) ∧ (∑ i,c i)=1 ∧ ∀ j,(x j:ℝ)=∑ i,c i * node P i j

def HeightLaw (P : Body) (f : Pt P → ℤ) : Prop :=
  ∀ x c, Represents P x c → (f x:ℝ)=∑ i,c i*(f (P.mat i):ℝ)

def Unsplittable (P : Body) : Prop :=
  ∀ f : Pt P → ℤ, HeightLaw P f → (∀ i, f (P.mat i)=0 ∨ f (P.mat i)=1) →
    ∀ x y, inside P 1 x → inside P 1 y → f x = f y

lemma vertex (P : Body) (v : P.V) : inside P 1 (P.mat v) := by
  refine ⟨fun i => if i=v then 1 else 0,fun _ => by dsimp;split <;> norm_num,by simp,?_⟩
  intro j
  simp [ite_mul,node]

def AffineOnto (P Q : Body) : Prop :=
  ∃ F : Pt P → Pt Q, (∀ x, inside P 1 x → inside Q 1 (F x)) ∧
    (∀ y, inside Q 1 y → ∃ x, inside P 1 x ∧ F x=y) ∧
    ∀ i, HeightLaw P (fun x => F x i)

def NoFreeJoin (P : Body) : Prop :=
  ∀ A B : Body, Nonempty A.V → Nonempty B.V → ¬AffineOnto P (fuse A B)

lemma Unsplittable.noJoin (h : Unsplittable P) : NoFreeJoin P := by
  rintro A B ⟨i⟩ ⟨j⟩ ⟨F,hF,hG,hH⟩
  let k : (fuse A B).A := none
  have e (v : P.V) : F (P.mat v) k=0 ∨ F (P.mat v) k=1 := by
    obtain ⟨t,x,y,ht,_,_,hu⟩ := split_point (hF _ (vertex P v))
    rw [←hu]
    change (t:ℤ)=0 ∨ (t:ℤ)=1
    omega
  obtain ⟨x,hx,ex⟩ := hG _ (inside_point (vertex A i) (inside_zero B))
  obtain ⟨y,hy,ey⟩ := hG _ (inside_point (inside_zero A) (vertex B j))
  have hc : F x k = F y k := h _ (hH k) e x y hx hy
  rw [ex,ey] at hc
  norm_num [point,k] at hc

end Persist.Growth.Parity
