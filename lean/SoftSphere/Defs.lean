-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Defs.Main
import Mathlib

@[expose] public section

/-!
# States, the excess over a level, and the flow: definitions used in the proofs
-/

namespace SoftSphere

open scoped ComplexOrder

/-- A state of a unital `C*`-algebra, as a linear functional. -/
structure IsState {D : Type*} [CStarAlgebra D] (φ : D →ₗ[ℂ] ℂ) : Prop where
  map_one : φ 1 = 1
  nonneg : ∀ a, 0 ≤ φ (star a * a)

/-- The excess `z = (|x| - δ)₊` of a self-adjoint element over the level `δ`. -/
noncomputable def excess {D : Type*} [CStarAlgebra D] (δ : ℝ) (x : D) : D :=
  cfc (fun t : ℝ => max (|t| - δ) 0) x

/-! ### The flow -/

/-- `a_τ(q) = (τ μ(q) + μ(q) τ) / 2`. -/
noncomputable def drift {D : Type*} [CStarAlgebra D] (τ : D) (q : Matrix (Fin 2) (Fin 2) D) : D :=
  (2⁻¹ : ℂ) • (τ * mu q + mu q * τ)

/-- `F_τ(q) = -(a q + q a - 2 q a q)`, where `a = a_τ(q)` acts as `diag(a, a)`. -/
noncomputable def field {D : Type*} [CStarAlgebra D] (τ : D) (q : Matrix (Fin 2) (Fin 2) D) :
    Matrix (Fin 2) (Fin 2) D :=
  -(Matrix.scalar (Fin 2) (drift τ q) * q + q * Matrix.scalar (Fin 2) (drift τ q)
    - 2 • (q * Matrix.scalar (Fin 2) (drift τ q) * q))

/-- `q` solves `q' = F_τ(q)`, `q(0) = p` on `[0, 1]`. Derivatives are taken entry by entry. -/
structure IsFlow {D : Type*} [CStarAlgebra D] (τ : D) (p : Matrix (Fin 2) (Fin 2) D)
    (q : ℝ → Matrix (Fin 2) (Fin 2) D) : Prop where
  init : q 0 = p
  deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j,
    HasDerivWithinAt (fun r => q r i j) (field τ (q s) i j) (Set.Icc 0 1) s

end SoftSphere
