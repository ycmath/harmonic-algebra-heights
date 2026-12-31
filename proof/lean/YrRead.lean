import YaRead
import YbFinal

/-! Kernel arithmetic. The only recursive arguments are list suffixes
and small natural counters. At a coordinate of size a, append exactly
the intermediate charges whose complementary split preserves the bill. -/
noncomputable section
namespace Persist.Twelve.Read

def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sumTo f k + f k

def prefixes (c : Shape) (a b : ℕ) : ℕ → ℕ
  | 0 => b
  | k+1 =>
    let old := prefixes c a b k
    if bill c (k+1)+bill c (a-(k+1)) = bill c a then
      old ||| (b <<< bill c (k+1))
    else old

def advance (c : Shape) (a b : ℕ) := prefixes c a b a

def front (s : Bool) : List Shape → ℕ → ℕ
  | [],m => sumTo (fun i => if Twelve.take s i ≤ m then radix^i else 0) (m+1)
  | c::l,m =>
    sumTo (fun i => if bill c i ≤ m then radix^i * front s l (m-bill c i) else 0) (m+1)

def later : List Shape → ℕ → ℕ → ℕ
  | [],_,b => if b.testBit 12 then 0 else 1
  | c::l,m,b =>
    if b.testBit 12 then 0 else
    sumTo (fun i => if bill c i ≤ m then
      radix^(bill c i-i) * later l (m-bill c i) (advance c i b) else 0) (m+1)

def initial (s : Bool) (l : List Shape) : ℕ := front s l 12
def periodic (l : List Shape) : ℕ := later l 17 1

end Persist.Twelve.Read
