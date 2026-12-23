-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Defs.Main
import Mathlib

@[expose] public section

/-!
# The asymptotic homotopy lifting property

Definitions 1.1, 1.3 and 5.1 of J. R. Carrión and C. Schafhauser, *An asymptotic homotopy lifting property*, arXiv:2311.06677.
-/

namespace SoftSphere

open scoped NNReal

universe u

/-- An asymptotic morphism from `A` to `B`: a family of functions `φ t : A → B`, `t ∈ [0, ∞)`, such that `t ↦ φ t a` is
continuous for every `a`, and which is linear, `*`-preserving and multiplicative in the limit `t → ∞`. -/
structure IsAsymptoticMorphism {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : ℝ≥0 → A → B) : Prop where
  continuous : ∀ a, Continuous fun t => φ t a
  linear : ∀ (a₁ a₂ : A) (r₁ r₂ : ℂ), Filter.Tendsto
    (fun t => ‖φ t (r₁ • a₁ + r₂ • a₂) - (r₁ • φ t a₁ + r₂ • φ t a₂)‖) Filter.atTop (nhds 0)
  star : ∀ a, Filter.Tendsto (fun t => ‖φ t (star a) - star (φ t a)‖) Filter.atTop (nhds 0)
  mul : ∀ a₁ a₂, Filter.Tendsto (fun t => ‖φ t (a₁ * a₂) - φ t a₁ * φ t a₂‖) Filter.atTop (nhds 0)

/-- The asymptotic homotopy lifting property of the pair `(A, π)`: if `θ` is an asymptotic morphism into the paths in `B` that
starts at `π ∘ φ` up to equivalence, then there is an asymptotic morphism `Θ` into the paths in `E` that starts at `φ` and is mapped
to `θ` by `π`, both up to equivalence. The last condition is uniform on the path. -/
def HasAsymptoticHomotopyLifting (A : Type u) [NonUnitalCStarAlgebra A] {E B : Type u} [NonUnitalCStarAlgebra E]
    [NonUnitalCStarAlgebra B] (π : E →⋆ₙₐ[ℂ] B) : Prop :=
  ∀ (φ : ℝ≥0 → A → E) (θ : ℝ≥0 → A → C(unitInterval, B)), IsAsymptoticMorphism φ → IsAsymptoticMorphism θ →
    (∀ a, Filter.Tendsto (fun t => ‖θ t a 0 - π (φ t a)‖) Filter.atTop (nhds 0)) →
    ∃ Θ : ℝ≥0 → A → C(unitInterval, E), IsAsymptoticMorphism Θ ∧
      (∀ a, Filter.Tendsto (fun t => ‖Θ t a 0 - φ t a‖) Filter.atTop (nhds 0)) ∧
      ∀ a, ∀ ε > 0, ∀ᶠ t in Filter.atTop, ∀ s, ‖π (Θ t a s) - θ t a s‖ ≤ ε

end SoftSphere
