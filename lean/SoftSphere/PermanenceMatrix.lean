-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Defs
public import SoftSphere.PermanenceMatrix.Cut
public import SoftSphere.PermanenceMatrix.Approx
import Mathlib

@[expose] public section

/-!
# Exactness of `2 × 2` matrices

Both `M₂(A) ⊗ B` and `A ⊗ M₂(B)` consist of the `2 × 2` matrices over `A ⊗ B`. The linear bijection `swapMat` between
them preserves the minimal norm. Hence exactness of `A` for the surjection `M₂(B) → M₂(Q)` gives exactness of `M₂(A)` for
`B → Q`.
-/

namespace SoftSphere

open scoped TensorProduct InnerProductSpace Topology
open Filter TensorProduct

universe u

namespace MatrixSwap

section Norm

variable {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {H K K₂ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
  [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
  (Φ : CStarMatrix (Fin 2) (Fin 2) A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (ι : Fin 2 → K →L[ℂ] K₂)

variable {ι}

/-- The operator `(Φ ⊗ ρ)(z)` is not larger than `(π ⊗ ρ₂)(swapMat z)`. -/
theorem norm_tensorRep_le_swapMat (hι : IsPair ι) (z : CStarMatrix (Fin 2) (Fin 2) A ⊗[ℂ] B) :
    ‖tensorRep Φ ρ z‖ ≤ ‖tensorRep (Φ.comp matDiag) (amplify hι ρ) (swapMat z)‖ := by
  have hl := CStarAlgebra.increasingApproximateUnit (A := A)
  set l := CStarAlgebra.approximateUnit A
  set S := tensorRep (Φ.comp matDiag) (amplify hι ρ) (swapMat z) with hS
  set T := tensorRep Φ ρ z with hT
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun v => ?_
  have h₁ : Tendsto (fun u => ‖cut Φ ι u (T v)‖ ^ 2) l (𝓝 (‖T v‖ ^ 2)) := by
    have h₂ := tendsto_re_inner (tendsto_apply_of_tendsto_sub (tendsto_diag_comp Φ ρ hl z) v)
    exact h₂.congr fun u => (norm_cut_sq Φ hι u (T v)).symm
  have h₂ : Tendsto (fun u => (‖S‖ * ‖v‖ + ‖cut Φ ι u ∘L T - S ∘L cut Φ ι u‖ * ‖v‖) ^ 2) l (𝓝 ((‖S‖ * ‖v‖) ^ 2)) := by
    have h₃ := (((tendsto_norm_of_tendsto_zero (tendsto_cut_defect Φ ρ hι hl.toIsApproximateUnit z)).mul_const
      ‖v‖).const_add (‖S‖ * ‖v‖)).pow 2
    simpa using h₃
  have h₃ : ∀ᶠ u in l, ‖cut Φ ι u (T v)‖ ^ 2 ≤ (‖S‖ * ‖v‖ + ‖cut Φ ι u ∘L T - S ∘L cut Φ ι u‖ * ‖v‖) ^ 2 := by
    filter_upwards [hl.eventually_norm] with u hu
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h₄ : cut Φ ι u (T v) = S (cut Φ ι u v) + (cut Φ ι u ∘L T - S ∘L cut Φ ι u) v := by simp
    rw [h₄]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ContinuousLinearMap.le_opNorm _ _))
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_cut_le Φ hι hu v) (norm_nonneg _))
  have := hl.neBot
  exact le_of_sq_le_sq (le_of_tendsto_of_tendsto h₁ h₂ h₃) (by positivity)

end Norm

section MinNorm

variable {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

theorem minNorm_le_swapMat (z : CStarMatrix (Fin 2) (Fin 2) A ⊗[ℂ] B) : minNorm z ≤ minNorm (swapMat z) := by
  refine minNorm_le (minNorm_nonneg _) fun H K _ _ _ _ _ _ Φ ρ => ?_
  obtain ⟨K₂, _, _, _, ι, hι⟩ := exists_isPair K
  exact (norm_tensorRep_le_swapMat Φ ρ hι z).trans (norm_tensorRep_le_minNorm _ _ _)

/-- The bijection `M₂(A) ⊗ B → A ⊗ M₂(B)` preserves the minimal norm. -/
theorem minNorm_swapMat (z : CStarMatrix (Fin 2) (Fin 2) A ⊗[ℂ] B) : minNorm (swapMat z) = minNorm z := by
  refine le_antisymm ?_ (minNorm_le_swapMat z)
  have h := minNorm_le_swapMat (TensorProduct.comm ℂ A (CStarMatrix (Fin 2) (Fin 2) B) (swapMat z))
  rw [minNorm_comm] at h
  refine h.trans_eq ((minNorm_comm _).symm.trans ?_)
  exact congrArg minNorm (swapMatInv_swapMat z)

end MinNorm

end MatrixSwap

open MatrixSwap in
/-- Exactness passes to `2 × 2` matrices. -/
theorem IsExact.cstarMatrix {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (h : IsExact A) : IsExact (CStarMatrix (Fin 2) (Fin 2) A) := by
  intro B Q _ _ π hπ x ε hε
  let _ := CStarAlgebra.spectralOrder B
  have _ := CStarAlgebra.spectralOrderedRing B
  let _ := CStarAlgebra.spectralOrder Q
  have _ := CStarAlgebra.spectralOrderedRing Q
  obtain ⟨y, hy, hxy⟩ := h (CStarMatrix (Fin 2) (Fin 2) B) (CStarMatrix (Fin 2) (Fin 2) Q)
    (CStarMatrix.mapₙₐ (n := Fin 2) π) (mapMat_surjective π hπ) (swapMat x) ε hε
  refine ⟨swapMatInv y, ?_, ?_⟩
  · have h₁ := lTensor_swapMat π (swapMatInv y)
    rw [swapMat_swapMatInv] at h₁
    rw [← swapMatInv_swapMat (LinearMap.lTensor _ _ _), ← h₁]
    exact (congrArg swapMatInv hy).trans (map_zero _)
  · rw [← minNorm_swapMat (x - _), map_sub, swapMat_swapMatInv, ← minNorm_swapMat (LinearMap.lTensor _ _ _),
      ← lTensor_swapMat]
    exact hxy

end SoftSphere
