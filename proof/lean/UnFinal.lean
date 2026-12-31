import UnRec

/-! Exact high differences of the actual logarithmic signals. This
includes a list of length zero and height one. -/
noncomputable section
namespace Persist.Horizon.Book
open PowerSeries
set_option maxHeartbeats 2400000

theorem mix_high (d r : ℕ) (hd : 0<d) (hr : 2≤r)
    (A : List ℕ) (ha : ∀ a ∈ A, 0<a) (w : Word) (n : ℕ) (_hn : 1≤n)
    (h : n≤A.length+1) :
    mix (A.map (high d r)) (fun l => coeffSignal d n (l++w)) =
    (n:Pol) * cf (d*n) (deltaCore * (A.map (normDiff d r)).prod * word w) := by
  have he : (fun l => coeffSignal d n (l++w)) =
      (fun l => Mixed.obs d n (word l * word w)) := by
    funext l
    rw [coeffSignal,signal,map_sub,Mixed.obs,output,output,word_append]
  have hs : Mixed.obs d n =
      (fun Y => Mixed.part d (packet true) n Y - Mixed.part d (packet false) n Y) := rfl
  have hm (s : Bool) := Mixed.part_act d r hd hr (packet s) (packet_zero s) n A ha
    h (word w) (word_zero w)
  rw [he,Mixed.normalize hd r _ (Mixed.obs_inert d hd n) _ (word_zero w),hs,
    Mixed.sub_act,hm,hm,deltaCore,sub_mul,sub_mul,map_sub,mul_sub]

theorem mix_high_off (d r : ℕ) (hd : 0<d) (hr : 2≤r)
    (A : List ℕ) (ha : ∀ a ∈ A, 0<a) (w : Word) (n : ℕ) (hn : 1≤n)
    (h : n≤A.length) :
    mix (A.map (high d r)) (fun l => coeffSignal d n (l++w)) = 0 := by
  have hi : d*n < (d+1)*A.length := by
    have := Nat.mul_le_mul_left d h
    rw [add_mul,one_mul]
    omega
  rw [mix_high d r hd hr A ha w n hn (Nat.le_succ_of_le h),
    Mixed.off_charge d r hr A ha _ _ _ hi,mul_zero]

theorem mix_high_second (d r : ℕ) (hd : 0<d) (hr : 2≤r)
    (A : List ℕ) (ha : ∀ a ∈ A, 0<a) (hne : A≠[]) (w : Word) :
    mix (A.map (high d r)) (fun l => second d (word (l++w))) = 0 := by
  simp only [word_append]
  rw [Mixed.normalize hd r _ (Mixed.second_inert d) _ (word_zero w)]
  exact (Mixed.second_low d r hr).apply hd A ha (List.length_pos_of_ne_nil hne) _
    (word_zero w)

end Persist.Horizon.Book
