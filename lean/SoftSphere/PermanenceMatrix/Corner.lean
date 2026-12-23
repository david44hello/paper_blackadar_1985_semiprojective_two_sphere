-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.PermanenceMatrix.Swap
public import SoftSphere.PermanenceMatrix.Rep
import Mathlib

@[expose] public section

/-!
# Representations of `M₂(A)` on matrix units
-/

namespace SoftSphere.MatrixSwap

open scoped TensorProduct InnerProductSpace Topology
open Filter TensorProduct

universe u

section Limits

variable {X V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {l : Filter X}

theorem tendsto_add_zero {f g : X → V →L[ℂ] W} (hf : Tendsto f l (𝓝 0)) (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun u => f u + g u) l (𝓝 0) := by
  simpa using hf.add hg

theorem tendsto_sum_zero {f : Fin 2 → Fin 2 → X → V →L[ℂ] W} (hf : ∀ r s, Tendsto (f r s) l (𝓝 0)) :
    Tendsto (fun u => ∑ r, ∑ s, f r s u) l (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ fun r _ => tendsto_finsetSum Finset.univ fun s _ => hf r s

theorem tendsto_zero_of_norm_le {f : X → V →L[ℂ] W} {c : X → ℝ} (h : ∀ u, ‖f u‖ ≤ c u) (hc : Tendsto c l (𝓝 0)) :
    Tendsto f l (𝓝 0) :=
  squeeze_zero_norm h hc

theorem tendsto_norm_of_tendsto_zero {f : X → V →L[ℂ] W} (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun u => ‖f u‖) l (𝓝 0) := by
  simpa using hf.norm

theorem tendsto_apply_of_tendsto_sub {f : X → V →L[ℂ] W} {g : V →L[ℂ] W} (hf : Tendsto (fun u => f u - g) l (𝓝 0))
    (v : V) : Tendsto (fun u => f u v) l (𝓝 (g v)) := by
  have h := ((ContinuousLinearMap.apply ℂ W v).continuous.tendsto 0).comp hf
  rw [map_zero] at h
  exact tendsto_sub_nhds_zero_iff.mp h

theorem tendsto_re_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {w : X → E} {w₀ : E}
    (hw : Tendsto w l (𝓝 w₀)) : Tendsto (fun u => RCLike.re ⟪w₀, w u⟫_ℂ) l (𝓝 (‖w₀‖ ^ 2)) := by
  have h := (RCLike.continuous_re.tendsto _).comp ((tendsto_const_nhds (x := w₀)).inner (𝕜 := ℂ) hw)
  rwa [inner_self_eq_norm_sq (𝕜 := ℂ)] at h

end Limits

variable {A : Type u} [NonUnitalCStarAlgebra A]
  {H K K₂ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
  (Φ : CStarMatrix (Fin 2) (Fin 2) A →⋆ₙₐ[ℂ] (H →L[ℂ] H))

theorem rep_mul_apply (x y : CStarMatrix (Fin 2) (Fin 2) A) (h : H) : Φ x (Φ y h) = Φ (x * y) h := by
  rw [map_mul]; rfl

theorem inner_rep_rep (x y : CStarMatrix (Fin 2) (Fin 2) A) (h h' : H) :
    ⟪Φ x h, Φ y h'⟫_ℂ = ⟪h, Φ (star x * y) h'⟫_ℂ := by
  rw [← rep_mul_apply, map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem norm_rep_matDiag_le (a : A) : ‖Φ (matDiag a)‖ ≤ ‖a‖ := norm_rep_le (Φ.comp matDiag) a

theorem norm_rep_matUnit_le (r s : Fin 2) (a : A) : ‖Φ (matUnit r s a)‖ ≤ ‖a‖ := by
  have h₁ : star (Φ (matUnit r s a)) * Φ (matUnit r s a) = Φ (matCorner s (star a * a)) := by
    rw [← map_star, ← map_mul, star_matUnit, matUnit_mul_matUnit]; rfl
  have h₂ : ‖Φ (matCorner s (star a * a))‖ ≤ ‖star a * a‖ := norm_rep_le (Φ.comp (matCorner s)) _
  rw [← h₁, CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self] at h₂
  exact le_of_sq_le_sq (by simpa only [pow_two] using h₂) (norm_nonneg _)

theorem tendsto_mapL_matUnit {l : Filter A} {f : A → A} (hf : Tendsto f l (𝓝 0)) (r s : Fin 2) (g : K →L[ℂ] K₂) :
    Tendsto (fun u => TensorProduct.mapL (Φ (matUnit r s (f u))) g) l (𝓝 0) := by
  have h : Tendsto (fun u => ‖f u‖ * ‖g‖) l (𝓝 0) := by
    simpa using hf.norm.mul_const ‖g‖
  refine tendsto_zero_of_norm_le (fun u => ?_) h
  have h₁ := TensorProduct.norm_mapL_le (Φ (matUnit r s (f u))) g
  have h₂ := norm_rep_matUnit_le Φ r s (f u)
  have h₃ : 0 ≤ ‖g‖ := norm_nonneg g
  exact h₁.trans (mul_le_mul_of_nonneg_right h₂ h₃)

theorem tendsto_commutator {l : Filter A} (hl : l.IsApproximateUnit) (a : A) :
    Tendsto (fun u => u * a - a * u) l (𝓝 0) := by
  simpa using (hl.tendsto_mul_right a).sub (hl.tendsto_mul_left a)

theorem tendsto_star_mul_self_mul [PartialOrder A] [StarOrderedRing A] {l : Filter A}
    (hl : l.IsIncreasingApproximateUnit) (a : A) : Tendsto (fun u => star u * u * a - a) l (𝓝 0) := by
  have h : Tendsto (fun u => 2 * ‖u * a - a‖) l (𝓝 0) := by
    have h₁ := ((hl.tendsto_mul_right a).sub_const a).norm.const_mul 2
    simpa using h₁
  refine squeeze_zero_norm' ?_ h
  filter_upwards [hl.eventually_star_eq, hl.eventually_norm] with u hu hu'
  have h₂ : star u * u * a - a = u * (u * a - a) + (u * a - a) := by rw [hu, mul_sub, mul_assoc]; abel
  rw [h₂, two_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_) le_rfl)
  exact mul_le_of_le_one_left (norm_nonneg _) hu'

end SoftSphere.MatrixSwap
