-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Defs
import Mathlib

@[expose] public section

/-!
# The minimal norm: first properties, and the representation of `M₂(B)` induced by one of `B`
-/

namespace SoftSphere.MatrixSwap

open scoped TensorProduct InnerProductSpace Topology
open Filter TensorProduct

universe u

/-! ### The minimal norm -/

section MinNorm

variable {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem tensorRep_tmul (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (a : A) (b : B) :
    tensorRep π ρ (a ⊗ₜ[ℂ] b) = TensorProduct.mapL (π a) (ρ b) := rfl

theorem norm_rep_le (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a : A) : ‖π a‖ ≤ ‖a‖ :=
  NonUnitalStarAlgHom.norm_apply_le π a

/-- The norms of the operators `(π ⊗ ρ)(x)` are bounded independently of `π` and `ρ`. -/
theorem exists_norm_tensorRep_le (x : A ⊗[ℂ] B) :
    ∃ C : ℝ, ∀ (H K : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)), ‖tensorRep π ρ x‖ ≤ C := by
  induction x with
  | add x y hx hy =>
    obtain ⟨C, hC⟩ := hx
    obtain ⟨D, hD⟩ := hy
    refine ⟨C + D, fun H K _ _ _ _ _ _ π ρ => ?_⟩
    have h₁ := hC H K π ρ
    have h₂ := hD H K π ρ
    have h₃ := norm_add_le (tensorRep π ρ x) (tensorRep π ρ y)
    rw [map_add]
    linarith
  | tmul a b =>
    refine ⟨‖a‖ * ‖b‖, fun H K _ _ _ _ _ _ π ρ => ?_⟩
    rw [tensorRep_tmul]
    exact (TensorProduct.norm_mapL_le _ _).trans
      (mul_le_mul (norm_rep_le π a) (norm_rep_le ρ b) (norm_nonneg _) (norm_nonneg _))

theorem norm_tensorRep_le_minNorm (x : A ⊗[ℂ] B) (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) :
    ‖tensorRep π ρ x‖ ≤ minNorm x := by
  refine le_csSup ?_ ⟨H, K, _, _, _, _, _, _, π, ρ, rfl⟩
  obtain ⟨C, hC⟩ := exists_norm_tensorRep_le x
  refine ⟨C, ?_⟩
  rintro r ⟨H', K', i₁, i₂, i₃, i₄, i₅, i₆, π', ρ', rfl⟩
  exact hC H' K' π' ρ'

theorem minNorm_nonneg (x : A ⊗[ℂ] B) : 0 ≤ minNorm x := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨H', K', i₁, i₂, i₃, i₄, i₅, i₆, π', ρ', rfl⟩
  exact norm_nonneg (tensorRep π' ρ' x)

/-- To bound the minimal norm it suffices to bound the operators `(π ⊗ ρ)(x)`. -/
theorem minNorm_le {x : A ⊗[ℂ] B} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (H K : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)), ‖tensorRep π ρ x‖ ≤ C) : minNorm x ≤ C := by
  refine Real.sSup_le ?_ hC
  rintro r ⟨H', K', i₁, i₂, i₃, i₄, i₅, i₆, π', ρ', rfl⟩
  exact h H' K' π' ρ'

theorem tensorRep_comm (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (x : A ⊗[ℂ] B) (v : H ⊗[ℂ] K) :
    tensorRep ρ π (TensorProduct.comm ℂ A B x) (TensorProduct.comm ℂ H K v) =
      TensorProduct.comm ℂ H K (tensorRep π ρ x v) := by
  induction x with
  | add x y hx hy => simp only [map_add, add_apply, hx, hy]
  | tmul a b =>
    induction v with
    | add v w hv hw => simp only [map_add, hv, hw]
    | tmul h k => simp [tensorRep_tmul]

theorem minNorm_comm_le (x : A ⊗[ℂ] B) : minNorm x ≤ minNorm (TensorProduct.comm ℂ A B x) := by
  refine minNorm_le (minNorm_nonneg _) fun H K _ _ _ _ _ _ π ρ => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (minNorm_nonneg _) fun v => ?_
  rw [← TensorProduct.norm_comm (𝕜 := ℂ) (E := H) (F := K) (tensorRep π ρ x v), ← tensorRep_comm,
    ← TensorProduct.norm_comm (𝕜 := ℂ) (E := H) (F := K) v]
  exact ContinuousLinearMap.le_of_opNorm_le _ (norm_tensorRep_le_minNorm _ ρ π) _

/-- The minimal norm is symmetric in the two factors. -/
theorem minNorm_comm (x : A ⊗[ℂ] B) : minNorm (TensorProduct.comm ℂ A B x) = minNorm x := by
  refine le_antisymm ?_ (minNorm_comm_le x)
  have h := minNorm_comm_le (TensorProduct.comm ℂ A B x)
  rwa [show TensorProduct.comm ℂ B A (TensorProduct.comm ℂ A B x) = x from
    (TensorProduct.comm ℂ A B).symm_apply_apply x] at h

end MinNorm

/-! ### The induced representation of `M₂(B)` -/

section Amplify

variable {B : Type u} [NonUnitalCStarAlgebra B]
  {K K₂ : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]

/-- Two isometries of `K` into `K₂` with orthogonal ranges. -/
def IsPair (ι : Fin 2 → K →L[ℂ] K₂) : Prop := ∀ s t k k', ⟪ι s k, ι t k'⟫_ℂ = if s = t then ⟪k, k'⟫_ℂ else 0

/-- Pairs exist: the two coordinate embeddings of `K` into `K²`. -/
theorem exists_isPair (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :
    ∃ (K₂ : Type u) (_ : NormedAddCommGroup K₂) (_ : InnerProductSpace ℂ K₂) (_ : CompleteSpace K₂)
      (ι : Fin 2 → K →L[ℂ] K₂), IsPair ι := by
  let j (s : Fin 2) : K →ₗ[ℂ] PiLp 2 (fun _ : Fin 2 => K) :=
    { toFun := fun k => PiLp.single 2 s k
      map_add' := fun k k' => PiLp.single_add 2 s
      map_smul' := fun c k => by
        ext i
        by_cases h : i = s
        · subst h; simp
        · simp [h] }
  refine ⟨PiLp 2 (fun _ : Fin 2 => K), inferInstance, inferInstance, inferInstance,
    fun s => (j s).mkContinuous 1 fun k => ?_, ?_⟩
  · rw [one_mul]
    exact (PiLp.norm_single 2 (fun _ : Fin 2 => K) s k).le
  · intro s t k k'
    change ⟪(PiLp.single 2 s k : PiLp 2 (fun _ : Fin 2 => K)), (PiLp.single 2 t k' : PiLp 2 (fun _ : Fin 2 => K))⟫_ℂ = _
    rw [PiLp.inner_apply]
    fin_cases s <;> fin_cases t <;> simp [Fin.sum_univ_two]

variable {ι : Fin 2 → K →L[ℂ] K₂}

theorem IsPair.adjoint_apply (hι : IsPair ι) (s t : Fin 2) (k : K) :
    (ι s).adjoint (ι t k) = if s = t then k else 0 := by
  refine ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, hι]
  split_ifs <;> simp

/-- The representation `(bᵣₛ) ↦ ∑ ιᵣ ρ(bᵣₛ) ιₛ*` of `M₂(B)`. -/
noncomputable def amplify (hι : IsPair ι) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) :
    CStarMatrix (Fin 2) (Fin 2) B →⋆ₙₐ[ℂ] (K₂ →L[ℂ] K₂) where
  toFun M := ∑ r, ∑ s, ι r ∘L ρ (M r s) ∘L (ι s).adjoint
  map_smul' c M := by
    ext k
    simp [Fin.sum_univ_two, smul_add]
  map_zero' := by
    ext k
    simp
  map_add' M N := by
    ext k
    simp only [Fin.sum_univ_two, CStarMatrix.add_apply, map_add, add_apply,
      ContinuousLinearMap.comp_apply]
    abel
  map_mul' M N := by
    ext k
    simp only [Fin.sum_univ_two, CStarMatrix.mul_apply, map_add, map_mul, add_apply,
      ContinuousLinearMap.comp_apply, mul_apply_eq_comp,hι.adjoint_apply]
    simp
    abel
  map_star' M := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.ext fun k => ext_inner_left ℂ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [Fin.sum_univ_two, CStarMatrix.star_apply, map_star, add_apply,
      ContinuousLinearMap.comp_apply, inner_add_left, inner_add_right, ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_adjoint]
    ring

theorem amplify_apply (hι : IsPair ι) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (M : CStarMatrix (Fin 2) (Fin 2) B) (k : K₂) :
    amplify hι ρ M k = ∑ r, ∑ s, ι r (ρ (M r s) ((ι s).adjoint k)) := by
  change (∑ r, ∑ s, ι r ∘L ρ (M r s) ∘L (ι s).adjoint) k = _
  simp

end Amplify

end SoftSphere.MatrixSwap
