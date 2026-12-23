-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Permanence.Amplification
public import SoftSphere.Permanence.Faithful
public import SoftSphere.Quasicentral
import Mathlib

@[expose] public section

/-!
# Permanence properties of exactness

The minimal norm is computed by one faithful representation of the first factor, see
`Permanence.norm_tensorRep_le_of_injective`. Hence it does not change when the first factor is enlarged, and exactness
passes to subalgebras.
-/

namespace SoftSphere

open scoped TensorProduct InnerProductSpace ENNReal NNReal

universe u

/-! ### Enlarging the first factor -/

namespace Permanence

theorem tensorRep_rTensor {A A' B H K : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A']
    [NonUnitalCStarAlgebra B] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (j : A →⋆ₙₐ[ℂ] A')
    (π : A' →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (x : A ⊗[ℂ] B) :
    tensorRep π ρ (LinearMap.rTensor B (j : A →ₗ[ℂ] A') x) = tensorRep (π.comp j) ρ x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end Permanence

open Permanence

/-- The minimal norm does not change when the first factor is enlarged. -/
theorem minNorm_rTensor {A A' B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B]
    (j : A →⋆ₙₐ[ℂ] A') (hj : Function.Injective j) (x : A ⊗[ℂ] B) :
    minNorm (LinearMap.rTensor B (j : A →ₗ[ℂ] A') x) = minNorm x := by
  refine le_antisymm (minNorm_le fun H K _ _ _ _ _ _ π ρ => ?_) (minNorm_le fun H K _ _ _ _ _ _ π ρ => ?_)
  · rw [tensorRep_rTensor]
    exact norm_tensorRep_le_minNorm _ _ _
  · obtain ⟨H', _, _, _, σ, hσ⟩ := exists_faithful_representation A'
    refine (norm_tensorRep_le_of_injective π (σ := σ.comp j) (hσ.comp hj) ρ x).trans ?_
    rw [← tensorRep_rTensor]
    exact norm_tensorRep_le_minNorm _ _ _

/-! ### Cutting down by a local unit of the ideal -/

namespace Permanence

section Cut

variable {A B Q : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra Q]

/-- The linear map `c ↦ c - b c`. -/
noncomputable def cut (b : B) : B →ₗ[ℂ] B := LinearMap.id - LinearMap.mulLeft ℂ b

@[simp]
theorem cut_apply (b c : B) : cut b c = c - b * c := rfl

theorem norm_one_sub_apply_le {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) {b : B} (hb : ‖(1 : Unitization ℂ B) - b‖ ≤ 1) : ‖1 - ρ b‖ ≤ 1 := by
  have h : 1 - ρ b = Unitization.starLift ρ ((1 : Unitization ℂ B) - b) := by
    rw [map_sub, map_one]
    exact congrArg (1 - ·) (DFunLike.congr_fun (Unitization.starLift.symm_apply_apply ρ) b).symm
  rw [h]
  exact (NonUnitalStarAlgHom.norm_apply_le (Unitization.starLift ρ) _).trans hb

theorem tensorRep_cut {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (b : B) (x : A ⊗[ℂ] B) :
    tensorRep π ρ (LinearMap.lTensor A (cut b) x) = TensorProduct.mapL 1 (1 - ρ b) * tensorRep π ρ x := by
  induction x using TensorProduct.inductionOn with
  | tmul a c =>
    rw [LinearMap.lTensor_tmul, tensorRep_tmul, tensorRep_tmul, ← TensorProduct.mapL_mul, cut_apply, map_sub, map_mul,
      one_mul, sub_mul, one_mul]
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]

/-- Cutting down by `1 - b` does not increase the minimal norm. -/
theorem minNorm_cut_le {b : B} (hb : ‖(1 : Unitization ℂ B) - b‖ ≤ 1) (x : A ⊗[ℂ] B) :
    minNorm (LinearMap.lTensor A (cut b) x) ≤ minNorm x := by
  refine minNorm_le fun H K _ _ _ _ _ _ π ρ => ?_
  rw [tensorRep_cut]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 : ‖TensorProduct.mapL (1 : H →L[ℂ] H) (1 - ρ b)‖ ≤ 1 :=
    (TensorProduct.norm_mapL_le _ _).trans
      ((mul_le_mul h1 (norm_one_sub_apply_le ρ hb) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  calc _ ≤ 1 * ‖tensorRep π ρ x‖ := by gcongr
    _ ≤ minNorm x := by rw [one_mul]; exact norm_tensorRep_le_minNorm π ρ x

/-- An element of the kernel of `id ⊗ π` is a finite sum of elementary tensors with second factors in `ker π`. -/
theorem exists_sum_of_lTensor_eq_zero {π : B →⋆ₙₐ[ℂ] Q} (hπ : Function.Surjective π) {y : A ⊗[ℂ] B}
    (hy : LinearMap.lTensor A (π : B →ₗ[ℂ] Q) y = 0) :
    ∃ (κ : Type u) (_ : Fintype κ) (a : κ → A) (c : κ → B), (∀ i, π (c i) = 0) ∧ y = ∑ i, a i ⊗ₜ[ℂ] c i := by
  have hex : Function.Exact (LinearMap.ker (π : B →ₗ[ℂ] Q)).subtype (π : B →ₗ[ℂ] Q) :=
    LinearMap.exact_subtype_ker_map _
  obtain ⟨z, rfl⟩ := (lTensor_exact A hex hπ y).1 hy
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
  refine ⟨S, inferInstance, fun i => i.1.1, fun i => i.1.2, fun i => i.1.2.2, ?_⟩
  rw [map_sum, ← Finset.sum_coe_sort]
  rfl

/-- For `y` in the kernel of `id ⊗ π` and a tolerance `ε` the ideal `ker π` contains an element that is a unit for `y` up to `ε`. It
depends on `y` and `ε`. -/
theorem exists_cut {π : B →⋆ₙₐ[ℂ] Q} (hπ : Function.Surjective π) {y : A ⊗[ℂ] B}
    (hy : LinearMap.lTensor A (π : B →ₗ[ℂ] Q) y = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : B, π b = 0 ∧ ‖(1 : Unitization ℂ B) - b‖ ≤ 1 ∧ minNorm (LinearMap.lTensor A (cut b) y) ≤ ε := by
  obtain ⟨κ, _, a, c, hc, rfl⟩ := exists_sum_of_lTensor_eq_zero hπ hy
  have hS : 0 < ∑ i, ‖a i‖ + 1 := by positivity
  obtain ⟨e, -, he1, hπe, he⟩ := exists_local_unit (Unitization.starMap π) (fun i => (c i : Unitization ℂ B))
    (fun i => by rw [Unitization.starMap_inr, hc, Unitization.inr_zero]) (div_pos hε hS)
  obtain ⟨b, rfl⟩ : ∃ b : B, (b : Unitization ℂ B) = e := by
    have h1 : e.toProd.1 = 0 := by
      simpa [Unitization.algebraMap_eq_inl] using congrArg (fun z => z.toProd.1) hπe
    exact ⟨e.toProd.2, Unitization.ext h1.symm rfl⟩
  have hb : π b = 0 := by
    rw [Unitization.starMap_inr] at hπe
    exact Unitization.inr_injective (R := ℂ) (by simpa using hπe)
  refine ⟨b, hb, ?_, ?_⟩
  · refine norm_le_one_of_two_smul_sub_one ?_
    rw [← norm_neg]
    convert he1 using 2
    rw [smul_sub, two_smul ℕ (1 : Unitization ℂ B)]
    abel
  · have h : ∀ i, ‖cut b (c i)‖ ≤ ε / (∑ i, ‖a i‖ + 1) := fun i => by
      rw [← Unitization.norm_inr (𝕜 := ℂ), cut_apply, Unitization.inr_sub, Unitization.inr_mul]
      simpa [sub_mul] using he i
    rw [map_sum]
    calc _ ≤ ∑ i, minNorm (LinearMap.lTensor A (cut b) (a i ⊗ₜ[ℂ] c i)) := minNorm_sum_le _ _
      _ ≤ ∑ i, ‖a i‖ * (ε / (∑ i, ‖a i‖ + 1)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [LinearMap.lTensor_tmul]
          refine (minNorm_tmul_le _ _).trans ?_
          gcongr
          exact h i
      _ = (∑ i, ‖a i‖) * (ε / (∑ i, ‖a i‖ + 1)) := by rw [Finset.sum_mul]
      _ ≤ (∑ i, ‖a i‖ + 1) * (ε / (∑ i, ‖a i‖ + 1)) := by gcongr; linarith
      _ = ε := mul_div_cancel₀ _ hS.ne'

theorem lTensor_mulLeft_eq_zero {π : B →⋆ₙₐ[ℂ] Q} {b : B} (hb : π b = 0) (x : A ⊗[ℂ] B) :
    LinearMap.lTensor A (π : B →ₗ[ℂ] Q) (LinearMap.lTensor A (LinearMap.mulLeft ℂ b) x) = 0 := by
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  have : (π : B →ₗ[ℂ] Q) ∘ₗ LinearMap.mulLeft ℂ b = 0 := by
    ext c
    simp [hb]
  rw [this]
  simp

theorem sub_lTensor_mulLeft (b : B) (x : A ⊗[ℂ] B) :
    x - LinearMap.lTensor A (LinearMap.mulLeft ℂ b) x = LinearMap.lTensor A (cut b) x := by
  rw [cut, LinearMap.lTensor_sub, LinearMap.lTensor_id]
  rfl

end Cut

theorem lTensor_rTensor {A A' B Q : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A']
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra Q] (j : A →ₗ[ℂ] A') (f : B →ₗ[ℂ] Q) (x : A ⊗[ℂ] B) :
    LinearMap.lTensor A' f (LinearMap.rTensor B j x) = LinearMap.rTensor Q j (LinearMap.lTensor A f x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

end Permanence

/-- Exactness passes to subalgebras. -/
theorem IsExact.of_injective {A A' : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A']
    (j : A →⋆ₙₐ[ℂ] A') (hj : Function.Injective j) (h : IsExact A') : IsExact A := by
  intro B Q _ _ π hπ x ε hε
  obtain ⟨y, hy, hxy⟩ := h B Q π hπ (LinearMap.rTensor B (j : A →ₗ[ℂ] A') x) (ε / 2) (half_pos hε)
  rw [lTensor_rTensor, minNorm_rTensor j hj] at hxy
  obtain ⟨b, hb, hb1, hyb⟩ := exists_cut hπ hy (half_pos hε)
  refine ⟨LinearMap.lTensor A (LinearMap.mulLeft ℂ b) x, lTensor_mulLeft_eq_zero hb x, ?_⟩
  rw [sub_lTensor_mulLeft, ← minNorm_rTensor j hj, ← lTensor_rTensor]
  set x' := LinearMap.rTensor B (j : A →ₗ[ℂ] A') x with hx'
  calc minNorm (LinearMap.lTensor A' (cut b) x')
      = minNorm (LinearMap.lTensor A' (cut b) (x' - y) + LinearMap.lTensor A' (cut b) y) := by
        rw [← map_add, sub_add_cancel]
    _ ≤ minNorm (LinearMap.lTensor A' (cut b) (x' - y)) + minNorm (LinearMap.lTensor A' (cut b) y) :=
        minNorm_add_le _ _
    _ ≤ (minNorm (LinearMap.lTensor A (π : B →ₗ[ℂ] Q) x) + ε / 2) + ε / 2 :=
        add_le_add ((minNorm_cut_le hb1 _).trans hxy) hyb
    _ = _ := by ring

end SoftSphere
