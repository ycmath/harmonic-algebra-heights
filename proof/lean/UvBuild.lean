import UjFinal
import UkNormals
import UoFront
import UsTrace

/-! Lists of low switches can be concatenated, repeated and split
while controlling their total budget and both initial exponents. -/
noncomputable section
namespace Persist.Horizon.Book.Assembly
open PowerSeries
set_option maxHeartbeats 2200000

variable [sc : Scale]

def Can (M B n i c : ℕ) : Prop :=
  ∃ x : List Switch, Safe M B x ∧ Front (lowProduct x) n i ∧ budget x ≤ c

namespace Can
variable {M B n m i j c e : ℕ}

lemma empty : Can M B 0 0 0 :=
  ⟨[],by simp [Safe],front_one,le_rfl⟩

lemma single {u : Switch} (hu : Clean M B u) (hf : Front (diffWord u) n i)
    (hc : chargeSwitch u ≤ c) : Can M B n i c := by
  refine ⟨[u],?_,?_,?_⟩
  · simpa only [Safe,List.mem_singleton,forall_eq] using hu
  · simpa only [lowProduct,List.map_singleton,List.prod_singleton] using hf
  simpa only [budget_cons,budget_nil,add_zero] using hc

lemma add (x : Can M B n i c) (y : Can M B m j e) :
    Can M B (n+m) (i+j) (c+e) := by
  obtain ⟨u,hu,hf,hc⟩ := x
  obtain ⟨v,hv,hg,he⟩ := y
  exact ⟨u++v,safe_app.mpr ⟨hu,hv⟩,by simpa [lowProduct] using hf.mul hg,
    by rw [budget_append];exact Nat.add_le_add hc he⟩

lemma copies (x : Can M B n i c) (r : ℕ) : Can M B (r*n) (r*i) (r*c) := by
  induction r with
  | zero => simpa only [zero_mul] using (empty (M:=M) (B:=B))
  | succ r ih =>
    rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    exact ih.add x

lemma mix_levels (x : Can M B n i c) (y : Can M B n (i+1) c)
    (r s : ℕ) (hs : s ≤ r) : Can M B (r*n) (r*i+s) (r*c) := by
  have he := (x.copies (r-s)).add (y.copies s)
  rw [mul_add s i, mul_one,←add_assoc ((r-s)*i),
    ←add_mul,←add_mul,←add_mul,Nat.sub_add_cancel hs] at he
  exact he

lemma positive (x : Can M B n i c) (hn : 0<n) :
    ∃ l : List Switch, l ≠ [] ∧ Front (lowProduct l) n i ∧ Safe M B l ∧ budget l ≤ c := by
  obtain ⟨l,hl,hf,hc⟩ := x
  refine ⟨l,?_,hf,hl,hc⟩
  intro he
  subst l
  have e := hf.1.below 0 hn
  simp [cf,lowProduct] at e

end Can

lemma single_ready {M B : ℕ} {z : Letter} (hz : Ready M B z) : AllReady M B [z] := by
  intro i hi
  rwa [List.mem_singleton.mp hi]

lemma repeat_ready {M B : ℕ} {z : Letter} (n : ℕ) (hz : Ready M B z) :
    AllReady M B (List.replicate n z) := by
  intro i hi
  rwa [(List.mem_replicate.mp hi).2]

lemma penny_can {M B : ℕ} (hm : 1 ≤ M) (hl : B ≤ L) (hc : chain L) : Can M B 1 1 1 := by
  refine Can.single (u:=penny L) ?_ (front_penny _ L_big) (by simp [chargeSwitch,penny])
  exact ⟨single_ready (ready_attach 1 L one_chain hc (one_dvd _) hm hl),
    single_ready (ready_pure 1 one_chain hm),rfl⟩

end Persist.Horizon.Book.Assembly
