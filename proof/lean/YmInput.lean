import YmCode

noncomputable section
namespace Persist.Twelve
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000
namespace Read

structure Record where
  seed : Data
  count : ℤ
  types : List Shape
  x : ℤ
  y : ℕ
  fits : inputs seed=types
  front_ok : moved types=x
  later_ok : more types=y

def Record.pair (r : Record) : Data × ℤ := (r.seed,r.count)
def Record.hval (r : Record) : ℤ := r.count*r.x
def Record.tval (r : Record) : ℤ := r.count*r.y

lemma head_code (r : Record) : (head r.seed true:ℤ)-head r.seed false = r.x := by
  rw [←read_head,←read_head,r.fits]
  exact r.front_ok
lemma tail_code (r : Record) : tail r.seed = r.y := by
  rw [←read_tail,r.fits];exact r.later_ok

theorem certified (L : List Record) (hm : Join.mass (L.map Record.pair) < 1000000)
    (h : (L.map Record.hval).sum=0) (g : (L.map Record.tval).sum=0) :
    ∀ n j, 0 < n → Join.balance (L.map Record.pair) n j=0 := by
  refine check _ hm ?_ ?_
  · rw [List.map_map]
    refine Eq.trans ?_ h
    refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
    exact congrArg (fun x : ℤ => a.count*x) (head_code a)
  rw [List.map_map]
  refine Eq.trans ?_ g
  refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
  exact congrArg (fun x : ℕ => a.count*x) (tail_code a)

end Read

end Persist.Twelve
