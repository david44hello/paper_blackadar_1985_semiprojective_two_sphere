-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Defs
import Mathlib

@[expose] public section

/-!
# The swap `M₂(A) ⊗ B ≃ A ⊗ M₂(B)`

Both spaces consist of the `2 × 2` matrices over `A ⊗ B`. This file has the linear algebra of the bijection between them.
-/

namespace SoftSphere.MatrixSwap

open scoped TensorProduct InnerProductSpace Topology
open Filter TensorProduct

universe u

/-! ### Matrix units and the swap -/

section Algebra

variable {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The matrix with the entry `a` in the place `(r, s)` and zeros elsewhere. -/
noncomputable def matUnit (r s : Fin 2) : A →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) A where
  toFun a := CStarMatrix.ofMatrix (Matrix.single r s a)
  map_add' a b := by rw [Matrix.single_add]; rfl
  map_smul' c a := by rw [← Matrix.smul_single]; rfl

/-- The entry in the place `(r, s)`. -/
noncomputable def matEntry (r s : Fin 2) : CStarMatrix (Fin 2) (Fin 2) A →ₗ[ℂ] A where
  toFun M := M r s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem matEntry_apply (r s : Fin 2) (M : CStarMatrix (Fin 2) (Fin 2) A) : matEntry r s M = M r s := rfl

theorem matUnit_apply (r s i j : Fin 2) (a : A) : matUnit r s a i j = if r = i ∧ s = j then a else 0 := by
  change Matrix.single r s a i j = _
  rw [Matrix.single_apply]

theorem sum_matUnit (M : CStarMatrix (Fin 2) (Fin 2) A) : ∑ r, ∑ s, matUnit r s (M r s) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, matUnit_apply]

/-- `E₀ₜ u M = ∑ₛ E₀ₛ (u Mₜₛ)`. -/
theorem matUnit_mul (r t : Fin 2) (a : A) (M : CStarMatrix (Fin 2) (Fin 2) A) :
    matUnit r t a * M = ∑ s, matUnit r s (a * M t s) := by
  ext i j
  fin_cases r <;> fin_cases t <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, matUnit_apply, CStarMatrix.mul_apply]

theorem star_matUnit (r s : Fin 2) (a : A) : star (matUnit r s a) = matUnit s r (star a) := by
  ext i j
  fin_cases r <;> fin_cases s <;> fin_cases i <;> fin_cases j <;> simp [matUnit_apply, CStarMatrix.star_apply]

theorem matUnit_mul_matUnit (r s t : Fin 2) (a b : A) : matUnit r s a * matUnit s t b = matUnit r t (a * b) := by
  ext i j
  fin_cases r <;> fin_cases s <;> fin_cases t <;> fin_cases i <;> fin_cases j <;>
    simp [matUnit_apply, CStarMatrix.mul_apply]

/-- `a ↦ Eₛₛ a`. -/
noncomputable def matCorner (s : Fin 2) : A →⋆ₙₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) A where
  toFun a := matUnit s s a
  map_smul' c a := by simp
  map_zero' := by simp
  map_add' a b := by simp
  map_mul' a b := (matUnit_mul_matUnit s s s a b).symm
  map_star' a := (star_matUnit s s a).symm

/-- `a ↦ diag(a, a)`. -/
noncomputable def matDiag : A →⋆ₙₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) A where
  toFun a := matUnit 0 0 a + matUnit 1 1 a
  map_smul' c a := by simp
  map_zero' := by simp
  map_add' a b := by simp only [map_add]; abel
  map_mul' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matUnit_apply, CStarMatrix.mul_apply]
  map_star' a := by simp [star_matUnit]

theorem matDiag_apply (a : A) : matDiag a = matUnit 0 0 a + matUnit 1 1 a := rfl

theorem matDiag_mul (a : A) (M : CStarMatrix (Fin 2) (Fin 2) A) :
    matDiag a * M = ∑ r, ∑ s, matUnit r s (a * M r s) := by
  rw [matDiag_apply, add_mul, matUnit_mul, matUnit_mul, Fin.sum_univ_two (fun r => ∑ s, matUnit r s (a * M r s))]

theorem matDiag_mul_matUnit (a b : A) (r s : Fin 2) : matDiag a * matUnit r s b = matUnit r s (a * b) := by
  ext i j
  fin_cases r <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
    simp [matDiag_apply, matUnit_apply, CStarMatrix.mul_apply]

/-- The linear map `M₂(A) ⊗ B → A ⊗ M₂(B)`, `Eᵣₛ a ⊗ b ↦ a ⊗ Eᵣₛ b`. -/
noncomputable def swapMat : CStarMatrix (Fin 2) (Fin 2) A ⊗[ℂ] B →ₗ[ℂ] A ⊗[ℂ] CStarMatrix (Fin 2) (Fin 2) B :=
  ∑ r, ∑ s, TensorProduct.map (matEntry r s) (matUnit r s)

theorem swapMat_tmul (M : CStarMatrix (Fin 2) (Fin 2) A) (b : B) :
    swapMat (M ⊗ₜ[ℂ] b) = ∑ r, ∑ s, M r s ⊗ₜ[ℂ] matUnit r s b := by
  simp [swapMat]

/-- The inverse of `swapMat`. -/
noncomputable def swapMatInv : A ⊗[ℂ] CStarMatrix (Fin 2) (Fin 2) B →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) A ⊗[ℂ] B :=
  (TensorProduct.comm ℂ B (CStarMatrix (Fin 2) (Fin 2) A)).toLinearMap ∘ₗ swapMat ∘ₗ
    (TensorProduct.comm ℂ A (CStarMatrix (Fin 2) (Fin 2) B)).toLinearMap

theorem swapMatInv_tmul (a : A) (N : CStarMatrix (Fin 2) (Fin 2) B) :
    swapMatInv (a ⊗ₜ[ℂ] N) = ∑ r, ∑ s, matUnit r s a ⊗ₜ[ℂ] N r s := by
  simp [swapMatInv, swapMat_tmul]

theorem swapMatInv_swapMat (z : CStarMatrix (Fin 2) (Fin 2) A ⊗[ℂ] B) : swapMatInv (swapMat z) = z := by
  induction z with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul M b =>
    have h : swapMatInv (swapMat (M ⊗ₜ[ℂ] b)) = (∑ r, ∑ s, matUnit r s (M r s)) ⊗ₜ[ℂ] b := by
      simp [swapMat_tmul, swapMatInv_tmul, Fin.sum_univ_two, matUnit_apply, add_tmul]
    rw [h, sum_matUnit]

theorem swapMat_swapMatInv (z : A ⊗[ℂ] CStarMatrix (Fin 2) (Fin 2) B) : swapMat (swapMatInv z) = z := by
  induction z with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a N =>
    have h : swapMat (swapMatInv (a ⊗ₜ[ℂ] N)) = a ⊗ₜ[ℂ] (∑ r, ∑ s, matUnit r s (N r s)) := by
      simp [swapMat_tmul, swapMatInv_tmul, Fin.sum_univ_two, matUnit_apply, tmul_add]
    rw [h, sum_matUnit]

theorem map_matUnit {Q : Type u} [NonUnitalCStarAlgebra Q] (π : B →⋆ₙₐ[ℂ] Q) (r s : Fin 2) (b : B) :
    CStarMatrix.mapₙₐ (n := Fin 2) π (matUnit r s b) = matUnit r s (π b) := by
  ext i j
  change π (matUnit r s b i j) = _
  rw [matUnit_apply, matUnit_apply]
  split_ifs <;> simp

theorem mapMat_surjective {Q : Type u} [NonUnitalCStarAlgebra Q] (π : B →⋆ₙₐ[ℂ] Q) (hπ : Function.Surjective π) :
    Function.Surjective (CStarMatrix.mapₙₐ (n := Fin 2) π) := by
  intro N
  choose g hg using hπ
  refine ⟨CStarMatrix.ofMatrix fun i j => g (N i j), ?_⟩
  ext i j
  exact hg (N i j)

/-- `swapMat` is natural in `B`. -/
theorem lTensor_swapMat {Q : Type u} [NonUnitalCStarAlgebra Q] (π : B →⋆ₙₐ[ℂ] Q)
    (z : CStarMatrix (Fin 2) (Fin 2) A ⊗[ℂ] B) :
    LinearMap.lTensor A
        (CStarMatrix.mapₙₐ (n := Fin 2) π : CStarMatrix (Fin 2) (Fin 2) B →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) Q)
        (swapMat z) =
      swapMat (LinearMap.lTensor (CStarMatrix (Fin 2) (Fin 2) A) (π : B →ₗ[ℂ] Q) z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul M b =>
    simp only [swapMat_tmul, map_sum, LinearMap.lTensor_tmul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    exact congrArg _ (map_matUnit π r s b)

end Algebra

end SoftSphere.MatrixSwap
