import RdPairs
import RjRows
import RsRegular

/-! The same monomial clears the inverse powers in the denominator and
the reflected numerator. Each attached axis contributes one power of q
to the numerator, and the old two-dimensional section contributes two. -/
noncomputable section
namespace Persist.Layers
open GeoJoin Growth Reeve Finset Polynomial
open scoped Classical
set_option maxHeartbeats 2400000

namespace Reflection


lemma one_factor (a b : ℕ) (ht : t≠0) (hq : q≠0) :
    t^a*q^b*ev t⁻¹ q⁻¹ (bn a b) = (-1:ℂ) * ev t q (bn a b) := by
  have hh := mul_ne_zero (pow_ne_zero a ht) (pow_ne_zero b hq)
  rw [ev_bn,ev_bn,inv_pow,inv_pow,←mul_inv,mul_sub,mul_inv_cancel₀ hh]
  ring

end Reflection

end Persist.Layers
