import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace Boundary

theorem counterexample : ¬ ∀ x : ℝ, x ^ 2 ≥ x := by
  intro h
  have hhalf := h (1 / 2)
  norm_num at hhalf

theorem include_one (x : ℝ) (hx : 1 ≤ x) : x ^ 2 ≥ x := by
  have h := mul_nonneg (zero_le_one.trans hx) (sub_nonneg.mpr hx)
  rwa [mul_sub, mul_one, ← pow_two, sub_nonneg] at h

#print axioms counterexample
#print axioms include_one

end Boundary
