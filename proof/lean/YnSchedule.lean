import YnCase00
import YnCase01
import YnCase02
import YnCase03
import YnCase04
import YnCase05
import YnCase06
import YnCase07
import YnCase08
import YnCase09
import YnCase10
import YnCase11
import YnCase12
import YnCase13
import YnCase14
import YnCase15
import YnCase16
import YnCase17
import YnCase18
import YnCase19
import YnCase20
import YnCase21
import YnCase22
import YnCase23
import YnCase24

noncomputable section
namespace Persist.Twelve.Read
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000
def schedule : List Record := [
  rec00,rec01,rec02,rec03,rec04,rec05,rec06,
  rec07,rec08,rec09,rec10,rec11,rec12,rec13,
  rec14,rec15,rec16,rec17,rec18,rec19,rec20,
  rec21,rec22,rec23,rec24,rec25,rec26,rec27,
  rec28,rec29,rec30,rec31,rec32,rec33,rec34,
  rec35,rec36,rec37,rec38,rec39,rec40,rec41,
  rec42,rec43,rec44,rec45,rec46,rec47,rec48]

def plan := schedule.map Record.pair

theorem sample_mass : Join.mass plan = 631 := by decide +kernel
theorem sample_plus : Join.plus plan = 40 := by decide +kernel
theorem sample_minus : Join.minus plan = 39 := by decide +kernel
theorem head_zero : (schedule.map Record.hval).sum = 0 := by decide +kernel
theorem tail_zero : (schedule.map Record.tval).sum = 0 := by decide +kernel

theorem exact_balance : ∀ n j, 0<n → Join.balance plan n j = 0 :=
  certified schedule (show Join.mass plan < 1000000 by rw [sample_mass];decide) head_zero tail_zero

end Persist.Twelve.Read
