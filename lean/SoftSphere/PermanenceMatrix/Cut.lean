-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.PermanenceMatrix.Corner
import Mathlib

@[expose] public section

/-!
# The swap `M₂(A) ⊗ B ≃ A ⊗ M₂(B)` preserves the minimal norm

No structure theory for representations `Φ` of `M₂(A)` is needed. Let `π(a) = Φ(diag(a, a))` on `H`, let `ρ` be a
representation of `B` on `K` and `ρ₂` the induced representation of `M₂(B)` on `K²`. For `u` in an approximate unit of `A` the
contraction `cut u (h ⊗ k) = ∑ₜ Φ(E₀ₜ u) h ⊗ ιₜ k` from `H ⊗ K` to `H ⊗ K²` intertwines `(Φ ⊗ ρ)(z)` and
`(π ⊗ ρ₂)(swapMat z)` in the limit, and it is isometric in the limit on the range of `(Φ ⊗ ρ)(z)`.
-/

namespace SoftSphere.MatrixSwap

open scoped TensorProduct InnerProductSpace Topology
open Filter TensorProduct

universe u

variable {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {H K K₂ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
  (Φ : CStarMatrix (Fin 2) (Fin 2) A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ι : Fin 2 → K →L[ℂ] K₂)

/-- `cut u (h ⊗ k) = ∑ₜ Φ(E₀ₜ u) h ⊗ ιₜ k`. -/
noncomputable def cut (u : A) : H ⊗[ℂ] K →L[ℂ] H ⊗[ℂ] K₂ :=
  ∑ t, TensorProduct.mapL (Φ (matUnit 0 t u)) (ι t)

theorem cut_tmul (u : A) (h : H) (k : K) : cut Φ ι u (h ⊗ₜ[ℂ] k) = ∑ t, Φ (matUnit 0 t u) h ⊗ₜ[ℂ] ι t k := by
  simp [cut]

variable {ι}

theorem inner_cut (hι : IsPair ι) (u : A) (v w : H ⊗[ℂ] K) :
    ⟪cut Φ ι u v, cut Φ ι u w⟫_ℂ =
      ⟪v, TensorProduct.mapL (Φ (matDiag (star u * u))) (ContinuousLinearMap.id ℂ K) w⟫_ℂ := by
  induction v with
  | add v v' hv hv' => rw [map_add, inner_add_left, inner_add_left, hv, hv']
  | tmul h k =>
    induction w with
    | add w w' hw hw' => rw [map_add, map_add, inner_add_right, inner_add_right, hw, hw']
    | tmul h' k' =>
      simp only [cut_tmul, sum_inner, inner_sum, TensorProduct.inner_tmul, hι _ _ _ _, inner_rep_rep, star_matUnit]
      simp [Fin.sum_univ_two, matUnit_mul_matUnit, matDiag_apply, inner_add_right, add_mul]

theorem norm_cut_sq (hι : IsPair ι) (u : A) (v : H ⊗[ℂ] K) :
    ‖cut Φ ι u v‖ ^ 2 =
      RCLike.re ⟪v, TensorProduct.mapL (Φ (matDiag (star u * u))) (ContinuousLinearMap.id ℂ K) v⟫_ℂ := by
  rw [← inner_cut Φ hι]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (cut Φ ι u v)).symm

theorem norm_cut_le (hι : IsPair ι) {u : A} (hu : ‖u‖ ≤ 1) (v : H ⊗[ℂ] K) : ‖cut Φ ι u v‖ ≤ ‖v‖ := by
  have h₁ : ‖TensorProduct.mapL (Φ (matDiag (star u * u))) (ContinuousLinearMap.id ℂ K)‖ ≤ 1 := by
    refine (TensorProduct.norm_mapL_le _ _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) ((norm_rep_matDiag_le Φ _).trans ?_)).trans
      ContinuousLinearMap.norm_id_le
    rw [CStarRing.norm_star_mul_self]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans hu
  have h₂ : ‖cut Φ ι u v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_cut_sq Φ hι]
    refine (re_inner_le_norm (𝕜 := ℂ) (E := H ⊗[ℂ] K) _ _).trans ?_
    rw [pow_two]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa using ContinuousLinearMap.le_of_opNorm_le _ h₁ v
  exact le_of_sq_le_sq h₂ (norm_nonneg _)

variable [CompleteSpace K] [CompleteSpace K₂] [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
  (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K))

/-- The defect of the intertwining relation. -/
theorem cut_defect_tmul (hι : IsPair ι) (u : A) (M : CStarMatrix (Fin 2) (Fin 2) A) (b : B) :
    cut Φ ι u ∘L tensorRep Φ ρ (M ⊗ₜ[ℂ] b) -
        tensorRep (Φ.comp matDiag) (amplify hι ρ) (swapMat (M ⊗ₜ[ℂ] b)) ∘L cut Φ ι u =
      ∑ t, ∑ s, TensorProduct.mapL (Φ (matUnit 0 s (u * M t s - M t s * u))) (ι t ∘L ρ b) := by
  have key (r s t : Fin 2) (k : K) : amplify hι ρ (matUnit r s b) (ι t k) = if s = t then ι r (ρ b k) else 0 := by
    simp only [amplify_apply, hι.adjoint_apply, matUnit_apply]
    fin_cases r <;> fin_cases s <;> fin_cases t <;> simp [Fin.sum_univ_two]
  have h₁ (h : H) (k : K) : cut Φ ι u (tensorRep Φ ρ (M ⊗ₜ[ℂ] b) (h ⊗ₜ[ℂ] k)) =
      ∑ t, ∑ s, Φ (matUnit 0 s (u * M t s)) h ⊗ₜ[ℂ] ι t (ρ b k) := by
    rw [tensorRep_tmul, TensorProduct.mapL_tmul, cut_tmul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [rep_mul_apply, matUnit_mul, map_sum, sum_apply, TensorProduct.sum_tmul]
  have h₂ (h : H) (k : K) :
      tensorRep (Φ.comp matDiag) (amplify hι ρ) (swapMat (M ⊗ₜ[ℂ] b)) (cut Φ ι u (h ⊗ₜ[ℂ] k)) =
      ∑ t, ∑ s, Φ (matUnit 0 s (M t s * u)) h ⊗ₜ[ℂ] ι t (ρ b k) := by
    have h₃ (r s t : Fin 2) : tensorRep (Φ.comp matDiag) (amplify hι ρ) (M r s ⊗ₜ[ℂ] matUnit r s b)
        (Φ (matUnit 0 t u) h ⊗ₜ[ℂ] ι t k) =
        if s = t then Φ (matUnit 0 t (M r s * u)) h ⊗ₜ[ℂ] ι r (ρ b k) else 0 := by
      rw [tensorRep_tmul, TensorProduct.mapL_tmul, key]
      change Φ (matDiag (M r s)) (Φ (matUnit 0 t u) h) ⊗ₜ[ℂ] _ = _
      rw [rep_mul_apply, matDiag_mul_matUnit]
      split_ifs <;> simp
    rw [swapMat_tmul, cut_tmul]
    simp only [map_sum, sum_apply, h₃]
    simp [Fin.sum_univ_two]
    abel
  refine ContinuousLinearMap.ext fun v => ?_
  induction v with
  | add v w hv hw => rw [map_add, map_add, hv, hw]
  | tmul h k =>
    rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h₁, h₂]
    simp [Fin.sum_univ_two, sub_tmul]
    abel

/-- The intertwining relation holds in the limit. -/
theorem tendsto_cut_defect (hι : IsPair ι) {l : Filter A} (hl : l.IsApproximateUnit)
    (z : CStarMatrix (Fin 2) (Fin 2) A ⊗[ℂ] B) :
    Tendsto (fun u => cut Φ ι u ∘L tensorRep Φ ρ z -
      tensorRep (Φ.comp matDiag) (amplify hι ρ) (swapMat z) ∘L cut Φ ι u) l (𝓝 0) := by
  induction z with
  | add x y hx hy =>
    refine (tendsto_add_zero hx hy).congr fun u => ?_
    simp only [map_add, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
    abel
  | tmul M b =>
    simp only [cut_defect_tmul]
    exact tendsto_sum_zero fun t s => tendsto_mapL_matUnit Φ (tendsto_commutator hl _) 0 s _

end SoftSphere.MatrixSwap
