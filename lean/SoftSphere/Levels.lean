-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Defs.Main
import Mathlib

@[expose] public section

/-!
# The levels `1/(n + 1/2)`, and trivial groups
-/

namespace SoftSphere

universe u

/-! ### The levels `1/(n + 3/2)` -/

theorem noncritical_half (n m : ℕ) : (m : ℝ) * (1 / ((n : ℝ) + 1 + 1 / 2)) ≠ 1 := by
  intro h
  have hpos : (0 : ℝ) < (n : ℝ) + 1 + 1 / 2 := by positivity
  rw [mul_one_div, div_eq_one_iff_eq hpos.ne'] at h
  have h2 : ((2 * m : ℕ) : ℝ) = ((2 * n + 3 : ℕ) : ℝ) := by
    push_cast
    linarith
  have h3 : 2 * m = 2 * n + 3 := by exact_mod_cast h2
  omega

theorem antitone_levels : Antitone fun n : ℕ => 1 / ((n : ℝ) + 1 + 1 / 2) := fun m n h => by
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem tendsto_levels : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1 + 1 / 2)) Filter.atTop (nhds 0) := by
  refine tendsto_const_nhds.div_atTop ?_
  exact Filter.tendsto_atTop_add_const_right _ _
    (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- The trivial group is free. -/
theorem isFreeGroup_of_subsingleton {G : Type u} [Group G] [Subsingleton G] : IsFreeGroup G := by
  have e : FreeGroup PEmpty.{u + 1} ≃* G :=
    { toFun := fun _ => 1, invFun := fun _ => 1, left_inv := fun _ => Subsingleton.elim _ _,
      right_inv := fun _ => Subsingleton.elim _ _, map_mul' := fun _ _ => Subsingleton.elim _ _ }
  exact IsFreeGroup.ofMulEquiv e

end SoftSphere
