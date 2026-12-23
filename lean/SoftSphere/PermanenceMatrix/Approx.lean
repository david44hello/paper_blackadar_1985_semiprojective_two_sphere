-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.PermanenceMatrix.Corner
import Mathlib

@[expose] public section

/-!
# The diagonal approximate unit in a representation of `M₂(A)`
-/

namespace SoftSphere.MatrixSwap

open scoped TensorProduct InnerProductSpace Topology
open Filter TensorProduct

universe u

variable {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [PartialOrder A] [StarOrderedRing A]
  (Φ : CStarMatrix (Fin 2) (Fin 2) A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K))

/-- `Φ(diag(u* u, u* u)) ⊗ 1` is the identity in the limit on the range of `(Φ ⊗ ρ)(z)`. -/
theorem tendsto_diag_comp {l : Filter A} (hl : l.IsIncreasingApproximateUnit)
    (z : CStarMatrix (Fin 2) (Fin 2) A ⊗[ℂ] B) :
    Tendsto (fun u => TensorProduct.mapL (Φ (matDiag (star u * u))) (ContinuousLinearMap.id ℂ K) ∘L tensorRep Φ ρ z -
      tensorRep Φ ρ z) l (𝓝 0) := by
  induction z with
  | add x y hx hy =>
    refine (tendsto_add_zero hx hy).congr fun u => ?_
    simp only [map_add, ContinuousLinearMap.comp_add]
    abel
  | tmul M b =>
    have h (u : A) : TensorProduct.mapL (Φ (matDiag (star u * u))) (ContinuousLinearMap.id ℂ K) ∘L
        tensorRep Φ ρ (M ⊗ₜ[ℂ] b) - tensorRep Φ ρ (M ⊗ₜ[ℂ] b) =
        ∑ r, ∑ s, TensorProduct.mapL (Φ (matUnit r s (star u * u * M r s - M r s))) (ρ b) := by
      have h₁ : matDiag (star u * u) * M - M = ∑ r, ∑ s, matUnit r s (star u * u * M r s - M r s) := by
        conv_lhs => rw [matDiag_mul, ← sum_matUnit M]
        simp only [map_sub, Finset.sum_sub_distrib, sum_matUnit]
      refine ContinuousLinearMap.ext fun v => ?_
      induction v with
      | add v w hv hw => rw [map_add, map_add, hv, hw]
      | tmul h k =>
        have h₂ : Φ (matDiag (star u * u)) (Φ M h) - Φ M h =
            ∑ r, ∑ s, Φ (matUnit r s (star u * u * M r s - M r s)) h := by
          rw [rep_mul_apply, ← sub_apply, ← map_sub, h₁]
          simp only [map_sum, sum_apply]
        rw [sub_apply, ContinuousLinearMap.comp_apply, tensorRep_tmul, TensorProduct.mapL_tmul,
          TensorProduct.mapL_tmul, ContinuousLinearMap.id_apply, ← sub_tmul, h₂]
        simp only [sum_apply, TensorProduct.mapL_tmul, TensorProduct.sum_tmul]
    simp only [h]
    exact tendsto_sum_zero fun r s => tendsto_mapL_matUnit Φ (tendsto_star_mul_self_mul hl _) r s _

end SoftSphere.MatrixSwap
