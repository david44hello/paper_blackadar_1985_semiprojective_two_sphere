-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Defs
import Mathlib

@[expose] public section

/-!
# Basic properties of the minimal norm
-/

namespace SoftSphere.Permanence

open scoped TensorProduct InnerProductSpace ENNReal NNReal

universe u

/-! ### The minimal norm -/

section MinNorm

variable {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

section

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

@[simp]
theorem tensorRep_tmul (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (a : A) (b : B) :
    tensorRep π ρ (a ⊗ₜ[ℂ] b) = TensorProduct.mapL (π a) (ρ b) := by
  simp [tensorRep]

theorem norm_tensorRep_tmul_le (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (a : A) (b : B) :
    ‖tensorRep π ρ (a ⊗ₜ[ℂ] b)‖ ≤ ‖a‖ * ‖b‖ := by
  rw [tensorRep_tmul]
  refine (TensorProduct.norm_mapL_le _ _).trans ?_
  gcongr
  · exact NonUnitalStarAlgHom.norm_apply_le π a
  · exact NonUnitalStarAlgHom.norm_apply_le ρ b

end

/-- The norms `‖(π ⊗ ρ)(x)‖` are bounded by a number that depends only on `x`. -/
theorem exists_norm_tensorRep_le (x : A ⊗[ℂ] B) :
    ∃ C : ℝ, ∀ (H K : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)), ‖tensorRep π ρ x‖ ≤ C := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact ⟨‖a‖ * ‖b‖, fun H K _ _ _ _ _ _ π ρ => norm_tensorRep_tmul_le π ρ a b⟩
  | add x y hx hy =>
    obtain ⟨C, hC⟩ := hx
    obtain ⟨C', hC'⟩ := hy
    refine ⟨C + C', fun H K _ _ _ _ _ _ π ρ => ?_⟩
    rw [map_add]
    exact (ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add (hC H K π ρ) (hC' H K π ρ))

/-- Every pair of representations gives a lower bound of the minimal norm. -/
theorem norm_tensorRep_le_minNorm {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (x : A ⊗[ℂ] B) :
    ‖tensorRep π ρ x‖ ≤ minNorm x := by
  obtain ⟨C, hC⟩ := exists_norm_tensorRep_le x
  refine le_csSup ⟨C, ?_⟩ ⟨H, K, _, _, _, _, _, _, π, ρ, rfl⟩
  rintro _ ⟨H, K, _, _, _, _, _, _, π, ρ, rfl⟩
  exact hC H K π ρ

/-- A common bound of the norms `‖(π ⊗ ρ)(x)‖` bounds the minimal norm. -/
theorem minNorm_le {x : A ⊗[ℂ] B} {M : ℝ}
    (h : ∀ (H K : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)), ‖tensorRep π ρ x‖ ≤ M) :
    minNorm x ≤ M := by
  refine csSup_le ⟨_, EuclideanSpace ℂ PUnit.{u + 1}, EuclideanSpace ℂ PUnit.{u + 1}, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, 0, 0, rfl⟩ ?_
  rintro _ ⟨H, K, _, _, _, _, _, _, π, ρ, rfl⟩
  exact h H K π ρ

theorem minNorm_add_le (x y : A ⊗[ℂ] B) : minNorm (x + y) ≤ minNorm x + minNorm y :=
  minNorm_le fun H K _ _ _ _ _ _ π ρ => by
    rw [map_add]
    exact (ContinuousLinearMap.opNorm_add_le _ _).trans
      (add_le_add (norm_tensorRep_le_minNorm π ρ x) (norm_tensorRep_le_minNorm π ρ y))

theorem minNorm_tmul_le (a : A) (b : B) : minNorm (a ⊗ₜ[ℂ] b) ≤ ‖a‖ * ‖b‖ :=
  minNorm_le fun _ _ _ _ _ _ _ _ π ρ => norm_tensorRep_tmul_le π ρ a b

theorem minNorm_zero_le : minNorm (0 : A ⊗[ℂ] B) ≤ 0 :=
  minNorm_le fun _ _ _ _ _ _ _ _ π ρ => by
    rw [map_zero]
    exact ContinuousLinearMap.opNorm_zero.le

theorem minNorm_sum_le {κ : Type*} (s : Finset κ) (x : κ → A ⊗[ℂ] B) :
    minNorm (∑ i ∈ s, x i) ≤ ∑ i ∈ s, minNorm (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using minNorm_zero_le
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (minNorm_add_le _ _).trans (by gcongr)

end MinNorm

end SoftSphere.Permanence
