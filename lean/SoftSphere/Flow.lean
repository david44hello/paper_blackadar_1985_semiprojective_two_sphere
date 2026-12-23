-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Defs
import Mathlib

@[expose] public section

/-!
# The flow on projections: existence, uniqueness, naturality

The matrices `M₂(D)` carry the norm `max_i ∑_j ‖q i j‖` as a local instance. With it `M₂(D)` is a Banach algebra whose
topology is the topology of entrywise convergence, and `field τ` is bounded and Lipschitz on balls.
-/

namespace SoftSphere

universe u v

open Set Metric
open scoped NNReal

/-! ### The polynomial `-(a q + q a - 2 q a q)` in a normed ring -/

section Quad

variable {B : Type*} [NormedRing B]

/-- `-(a q + q a - 2 q a q)`. -/
def quad (a q : B) : B := -(a * q + q * a - 2 • (q * a * q))

private theorem norm_two_nsmul_le (x : B) : ‖2 • x‖ ≤ 2 * ‖x‖ := by
  simpa using norm_nsmul_le (n := 2) (a := x)

private theorem norm_mul_le_of_le' {x y : B} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) : ‖x * y‖ ≤ a * b :=
  (norm_mul_le x y).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

theorem norm_quad_le {a q : B} {α R : ℝ} (ha : ‖a‖ ≤ α) (hq : ‖q‖ ≤ R) :
    ‖quad a q‖ ≤ 2 * α * R + 2 * (R * α * R) := by
  have h₁ := norm_mul_le_of_le' ha hq
  have h₂ := norm_mul_le_of_le' hq ha
  have h₃ := norm_mul_le_of_le' h₂ hq
  have h₄ := norm_two_nsmul_le (q * a * q)
  have h₅ := norm_sub_le (a * q + q * a) (2 • (q * a * q))
  have h₆ := norm_add_le (a * q) (q * a)
  rw [quad, norm_neg]
  linarith

theorem norm_quad_sub_le {a b q r : B} {α R d e : ℝ} (ha : ‖a‖ ≤ α) (hb : ‖b‖ ≤ α) (hq : ‖q‖ ≤ R) (hr : ‖r‖ ≤ R)
    (hd : ‖a - b‖ ≤ d) (he : ‖q - r‖ ≤ e) :
    ‖quad a q - quad b r‖ ≤ (2 * R + 2 * (R * R)) * d + (2 * α + 4 * (α * R)) * e := by
  have key : quad a q - quad b r = -(((a - b) * q + b * (q - r)) + ((q - r) * a + r * (a - b))
      - 2 • (((q - r) * a * q + r * (a - b) * q) + r * b * (q - r))) := by
    simp only [quad]
    noncomm_ring
  have h₁ := norm_mul_le_of_le' hd hq
  have h₂ := norm_mul_le_of_le' hb he
  have h₃ := norm_mul_le_of_le' he ha
  have h₄ := norm_mul_le_of_le' hr hd
  have h₅ := norm_mul_le_of_le' h₃ hq
  have h₆ := norm_mul_le_of_le' h₄ hq
  have h₇ := norm_mul_le_of_le' (norm_mul_le_of_le' hr hb) he
  have t₁ := norm_add_le ((a - b) * q) (b * (q - r))
  have t₂ := norm_add_le ((q - r) * a) (r * (a - b))
  have t₃ := norm_add_le ((a - b) * q + b * (q - r)) ((q - r) * a + r * (a - b))
  have t₄ := norm_add_le ((q - r) * a * q) (r * (a - b) * q)
  have t₅ := norm_add_le ((q - r) * a * q + r * (a - b) * q) (r * b * (q - r))
  have t₆ := norm_two_nsmul_le (((q - r) * a * q + r * (a - b) * q) + r * b * (q - r))
  have t₇ := norm_sub_le (((a - b) * q + b * (q - r)) + ((q - r) * a + r * (a - b)))
    (2 • (((q - r) * a * q + r * (a - b) * q) + r * b * (q - r)))
  rw [key, norm_neg]
  linarith

/-- The defect `q² - q` satisfies a linear equation along `q' = quad a q`. -/
theorem quad_defect (a q : B) : quad a q * q + q * quad a q - quad a q =
    -(a * (q * q - q)) - (q * q - q) * a + 2 • (q * a * (q * q - q)) + 2 • ((q * q - q) * a * q) := by
  simp only [quad]
  noncomm_ring

/-- The linear equation of the defect has a Lipschitz right-hand side. -/
theorem norm_defect_sub_le {a q x y : B} {α R : ℝ} (ha : ‖a‖ ≤ α) (hq : ‖q‖ ≤ R) :
    ‖(-(a * x) - x * a + 2 • (q * a * x) + 2 • (x * a * q)) - (-(a * y) - y * a + 2 • (q * a * y) + 2 • (y * a * q))‖
      ≤ (2 * α + 4 * (α * R)) * ‖x - y‖ := by
  have key : (-(a * x) - x * a + 2 • (q * a * x) + 2 • (x * a * q))
      - (-(a * y) - y * a + 2 • (q * a * y) + 2 • (y * a * q))
      = (-(a * (x - y)) - (x - y) * a) + (2 • (q * a * (x - y)) + 2 • ((x - y) * a * q)) := by
    noncomm_ring
  have h₁ := norm_mul_le_of_le' ha (le_refl ‖x - y‖)
  have h₂ := norm_mul_le_of_le' (le_refl ‖x - y‖) ha
  have h₃ := norm_mul_le_of_le' (norm_mul_le_of_le' hq ha) (le_refl ‖x - y‖)
  have h₄ := norm_mul_le_of_le' h₂ hq
  have t₁ := norm_sub_le (-(a * (x - y))) ((x - y) * a)
  have t₂ := norm_two_nsmul_le (q * a * (x - y))
  have t₃ := norm_two_nsmul_le ((x - y) * a * q)
  have t₄ := norm_add_le (2 • (q * a * (x - y))) (2 • ((x - y) * a * q))
  have t₅ := norm_add_le (-(a * (x - y)) - (x - y) * a) (2 • (q * a * (x - y)) + 2 • ((x - y) * a * q))
  rw [norm_neg] at t₁
  rw [key]
  linarith

end Quad

/-! ### Matrices over a `C*`-algebra as a Banach algebra -/

section Matrices

variable {D : Type u} [CStarAlgebra D]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem norm_one_le_one : ‖(1 : D)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial D with h | h
  · simp [Subsingleton.elim (1 : D) 0]
  · simp

theorem norm_entry_le (q : Matrix (Fin 2) (Fin 2) D) (i j : Fin 2) : ‖q i j‖ ≤ ‖q‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h₁ : ‖q i j‖₊ ≤ ∑ k, ‖q i k‖₊ :=
    Finset.single_le_sum (f := fun k => ‖q i k‖₊) (fun _ _ => zero_le) (Finset.mem_univ j)
  have h₂ : ∑ k, ‖q i k‖₊ ≤ Finset.univ.sup fun i : Fin 2 => ∑ k, ‖q i k‖₊ :=
    Finset.le_sup (f := fun i : Fin 2 => ∑ k, ‖q i k‖₊) (Finset.mem_univ i)
  exact_mod_cast h₁.trans h₂

theorem norm_le_of_entry_le {q : Matrix (Fin 2) (Fin 2) D} {C : ℝ≥0} (h : ∀ i j, ‖q i j‖ ≤ C) : ‖q‖ ≤ 2 * C := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i : Fin 2 => ∑ k, ‖q i k‖₊) ≤ 2 * C := by
    refine Finset.sup_le fun i _ => ?_
    have h₀ : ‖q i 0‖₊ ≤ C := h i 0
    have h₁ : ‖q i 1‖₊ ≤ C := h i 1
    rw [Fin.sum_univ_two, two_mul]
    exact add_le_add h₀ h₁
  exact_mod_cast this

theorem norm_scalar_le (a : D) : ‖Matrix.scalar (Fin 2) a‖ ≤ ‖a‖ := by
  rw [Matrix.scalar_apply, Matrix.linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2 fun _ => le_rfl

theorem norm_mu_le_of_entry {q : Matrix (Fin 2) (Fin 2) D} {R : ℝ} (h : ∀ i j, ‖q i j‖ ≤ R) :
    ‖mu q‖ ≤ 2 * R + 1 := by
  have h₁ := norm_sub_le (q 0 0 + q 1 1) 1
  have h₂ := norm_add_le (q 0 0) (q 1 1)
  have h₃ := norm_one_le_one (D := D)
  have h₄ := h 0 0
  have h₅ := h 1 1
  rw [mu]
  linarith

theorem norm_half_anticomm_le {τ x : D} {t m : ℝ} (hτ : ‖τ‖ ≤ t) (hx : ‖x‖ ≤ m) :
    ‖(2⁻¹ : ℂ) • (τ * x + x * τ)‖ ≤ t * m := by
  have h₁ := norm_mul_le_of_le' hτ hx
  have h₂ := norm_mul_le_of_le' hx hτ
  have h₃ := norm_add_le (τ * x) (x * τ)
  rw [norm_smul]
  have : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by simp
  rw [this]
  linarith

theorem norm_drift_le {τ : D} {q : Matrix (Fin 2) (Fin 2) D} {t R : ℝ} (hτ : ‖τ‖ ≤ t) (h : ∀ i j, ‖q i j‖ ≤ R) :
    ‖drift τ q‖ ≤ t * (2 * R + 1) :=
  norm_half_anticomm_le hτ (norm_mu_le_of_entry h)

theorem drift_sub (τ : D) (q r : Matrix (Fin 2) (Fin 2) D) :
    drift τ q - drift τ r = (2⁻¹ : ℂ) • (τ * (mu q - mu r) + (mu q - mu r) * τ) := by
  rw [drift, drift, ← smul_sub]
  congr 1
  noncomm_ring

theorem norm_drift_sub_le {τ : D} (q r : Matrix (Fin 2) (Fin 2) D) {t : ℝ} (hτ : ‖τ‖ ≤ t) :
    ‖drift τ q - drift τ r‖ ≤ t * (2 * ‖q - r‖) := by
  rw [drift_sub]
  refine norm_half_anticomm_le hτ ?_
  have h₀ : mu q - mu r = (q - r) 0 0 + (q - r) 1 1 := by
    simp only [mu, Matrix.sub_apply]
    abel
  have h₁ := norm_add_le ((q - r) 0 0) ((q - r) 1 1)
  have h₂ := norm_entry_le (q - r) 0 0
  have h₃ := norm_entry_le (q - r) 1 1
  rw [h₀]
  linarith

theorem field_eq_quad (τ : D) (q : Matrix (Fin 2) (Fin 2) D) :
    field τ q = quad (Matrix.scalar (Fin 2) (drift τ q)) q := rfl

theorem norm_field_le {τ : D} {q : Matrix (Fin 2) (Fin 2) D} {t R : ℝ} (hτ : ‖τ‖ ≤ t) (hq : ‖q‖ ≤ R) :
    ‖field τ q‖ ≤ 2 * (t * (2 * R + 1)) * R + 2 * (R * (t * (2 * R + 1)) * R) :=
  norm_quad_le ((norm_scalar_le _).trans (norm_drift_le hτ fun i j => (norm_entry_le q i j).trans hq)) hq

theorem norm_field_sub_le {τ : D} {q r : Matrix (Fin 2) (Fin 2) D} {t R : ℝ} (hτ : ‖τ‖ ≤ t) (hq : ‖q‖ ≤ R)
    (hr : ‖r‖ ≤ R) : ‖field τ q - field τ r‖ ≤
      ((2 * R + 2 * (R * R)) * (t * 2) + (2 * (t * (2 * R + 1)) + 4 * (t * (2 * R + 1) * R))) * ‖q - r‖ := by
  have hd : ‖Matrix.scalar (Fin 2) (drift τ q) - Matrix.scalar (Fin 2) (drift τ r)‖ ≤ t * (2 * ‖q - r‖) := by
    rw [← map_sub]
    exact (norm_scalar_le _).trans (norm_drift_sub_le q r hτ)
  have := norm_quad_sub_le ((norm_scalar_le _).trans (norm_drift_le hτ fun i j => (norm_entry_le q i j).trans hq))
    ((norm_scalar_le _).trans (norm_drift_le hτ fun i j => (norm_entry_le r i j).trans hr)) hq hr hd le_rfl
  rw [field_eq_quad, field_eq_quad]
  refine this.trans (le_of_eq ?_)
  ring

/-- `field τ` is Lipschitz on every ball. -/
theorem exists_lipschitz_field (τ : D) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (field τ) (closedBall (0 : Matrix (Fin 2) (Fin 2) D) R) := by
  refine ⟨Real.toNNReal ((2 * R + 2 * (R * R)) * (‖τ‖ * 2)
    + (2 * (‖τ‖ * (2 * R + 1)) + 4 * (‖τ‖ * (2 * R + 1) * R))), LipschitzOnWith.of_dist_le_mul fun q hq r hr => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact (norm_field_sub_le le_rfl (mem_closedBall_zero_iff.1 hq) (mem_closedBall_zero_iff.1 hr)).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))

/-- `M₂(D)` is complete. -/
theorem completeSpace_matrix :
    @CompleteSpace (Matrix (Fin 2) (Fin 2) D) (Matrix.linftyOpNormedRing.toPseudoMetricSpace.toUniformSpace) := by
  have h : CompleteSpace (Fin 2 → Fin 2 → D) := inferInstance
  exact h

/-- Derivatives in `M₂(D)` are entrywise derivatives. -/
theorem hasDerivWithinAt_matrix {q : ℝ → Matrix (Fin 2) (Fin 2) D} {q' : Matrix (Fin 2) (Fin 2) D} {s : Set ℝ} {x : ℝ} :
    HasDerivWithinAt q q' s x ↔ ∀ i j, HasDerivWithinAt (fun r => q r i j) (q' i j) s x := by
  refine (hasDerivWithinAt_pi (φ := q) (φ' := q')).trans (forall_congr' fun i => ?_)
  exact hasDerivWithinAt_pi (φ := fun r => q r i) (φ' := q' i)

theorem IsFlow.hasDerivWithinAt {τ : D} {p : Matrix (Fin 2) (Fin 2) D} {q : ℝ → Matrix (Fin 2) (Fin 2) D}
    (hq : IsFlow τ p q) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt q (field τ (q s)) (Icc 0 1) s :=
  hasDerivWithinAt_matrix.2 (hq.deriv s hs)

theorem IsFlow.continuousOn {τ : D} {p : Matrix (Fin 2) (Fin 2) D} {q : ℝ → Matrix (Fin 2) (Fin 2) D}
    (hq : IsFlow τ p q) : ContinuousOn q (Icc 0 1) :=
  fun _ hs => (hq.hasDerivWithinAt hs).continuousWithinAt

theorem IsFlow.exists_bound {τ : D} {p : Matrix (Fin 2) (Fin 2) D} {q : ℝ → Matrix (Fin 2) (Fin 2) D}
    (hq : IsFlow τ p q) : ∃ R : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ‖q s‖ ≤ R :=
  isCompact_Icc.exists_bound_of_continuousOn hq.continuousOn

/-- A derivative within `[0, 1]` is a right derivative at every point of `[0, 1)`. -/
theorem hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {f' : E} {s : ℝ}
    (h : HasDerivWithinAt f f' (Icc 0 1) s) (hs : s ∈ Ico (0 : ℝ) 1) : HasDerivWithinAt f f' (Ici s) s :=
  h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)

end Matrices

/-! ### The theorems -/

section Main

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Every entry of a projection in `M₂(D)` has norm at most one. -/
theorem norm_entry_le_one {D : Type u} [CStarAlgebra D] {p : Matrix (Fin 2) (Fin 2) D} (hp : IsStarProjection p)
    (i j : Fin 2) : ‖p i j‖ ≤ 1 := by
  let _ := CStarAlgebra.spectralOrder D
  have _ := CStarAlgebra.spectralOrderedRing D
  have hstar : ∀ i j, star (p i j) = p j i := fun i j => by
    have := congrFun (congrFun hp.isSelfAdjoint.star_eq j) i
    simpa [Matrix.star_apply] using this
  have hsum : ∀ j, ∑ k, star (p k j) * p k j = p j j := fun j => by
    have := congrFun (congrFun hp.isIdempotentElem.eq j) j
    rw [Matrix.mul_apply] at this
    simpa only [hstar] using this
  have hle : ∀ i j, ‖p i j‖ * ‖p i j‖ ≤ ‖p j j‖ := fun i j => by
    rw [← CStarRing.norm_star_mul_self]
    refine CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_ (star_mul_self_nonneg _)
    conv_rhs => rw [← hsum j]
    exact Finset.single_le_sum (f := fun k => star (p k j) * p k j) (fun k _ => star_mul_self_nonneg _)
      (Finset.mem_univ i)
  have hdiag : ‖p j j‖ ≤ 1 := by nlinarith [hle j j, norm_nonneg (p j j)]
  nlinarith [hle i j, norm_nonneg (p i j)]

/-- The flow exists on `[0, 1]` when `τ` is small, with a bound that is the same for all algebras. -/
theorem exists_isFlow : ∃ c : ℝ, 0 < c ∧ ∀ (D : Type u) [CStarAlgebra D] (τ : D) (p : Matrix (Fin 2) (Fin 2) D),
    IsSelfAdjoint τ → ‖τ‖ ≤ c → IsStarProjection p → ∃ q : ℝ → Matrix (Fin 2) (Fin 2) D, IsFlow τ p q := by
  refine ⟨1 / 1000, by norm_num, fun D _ τ p _ hτ hp => ?_⟩
  have hp2 : ‖p‖ ≤ 2 := by
    simpa using norm_le_of_entry_le (C := 1) (fun i j => by simpa using norm_entry_le_one hp i j)
  have hball : closedBall p (1 : ℝ≥0) ⊆ closedBall (0 : Matrix (Fin 2) (Fin 2) D) 3 := by
    refine closedBall_subset_closedBall' ?_
    rw [dist_zero_right]
    norm_num
    linarith
  obtain ⟨K, hK⟩ := exists_lipschitz_field τ 3
  have hPL : IsPicardLindelof (fun _ : ℝ => field τ) (tmin := 0) (tmax := 1) ⟨0, by simp⟩ p 1 0 1 K := by
    refine IsPicardLindelof.of_time_independent (fun x hx => ?_) (hK.mono hball) (by simp)
    refine (norm_field_le hτ (mem_closedBall_zero_iff.1 (hball hx))).trans ?_
    norm_num
  have _ := completeSpace_matrix (D := D)
  obtain ⟨q, hq0, hq⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨q, hq0, fun s hs => hasDerivWithinAt_matrix.1 (hq s hs)⟩

theorem IsFlow.unique {D : Type u} [CStarAlgebra D] {τ : D} {p : Matrix (Fin 2) (Fin 2) D}
    {q q' : ℝ → Matrix (Fin 2) (Fin 2) D} (hq : IsFlow τ p q) (hq' : IsFlow τ p q') {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : q s = q' s := by
  obtain ⟨R, hR⟩ := hq.exists_bound
  obtain ⟨R', hR'⟩ := hq'.exists_bound
  obtain ⟨K, hK⟩ := exists_lipschitz_field τ (max R R')
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => field τ) (s := fun _ => closedBall 0 (max R R'))
    (fun _ _ => hK) hq.continuousOn
    (fun t ht => hasDerivWithinAt_Ici_of_Icc (hq.hasDerivWithinAt (Ico_subset_Icc_self ht)) ht)
    (fun t ht => ?_) hq'.continuousOn
    (fun t ht => hasDerivWithinAt_Ici_of_Icc (hq'.hasDerivWithinAt (Ico_subset_Icc_self ht)) ht)
    (fun t ht => ?_) (hq.init.trans hq'.init.symm) hs
  · exact mem_closedBall_zero_iff.2 ((hR t (Ico_subset_Icc_self ht)).trans (le_max_left _ _))
  · exact mem_closedBall_zero_iff.2 ((hR' t (Ico_subset_Icc_self ht)).trans (le_max_right _ _))

theorem star_drift {D : Type u} [CStarAlgebra D] {τ : D} (hτ : IsSelfAdjoint τ) (q : Matrix (Fin 2) (Fin 2) D) :
    drift τ (star q) = star (drift τ q) := by
  simp only [drift, mu, star_smul, star_add, star_mul, star_sub, star_one, Matrix.star_apply, hτ.star_eq]
  congr 1
  · simp
  · abel

theorem star_field {D : Type u} [CStarAlgebra D] {τ : D} (hτ : IsSelfAdjoint τ) (q : Matrix (Fin 2) (Fin 2) D) :
    field τ (star q) = star (field τ q) := by
  have hs : Matrix.scalar (Fin 2) (drift τ (star q)) = star (Matrix.scalar (Fin 2) (drift τ q)) := by
    rw [star_drift hτ, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose]
    rfl
  simp only [field, hs, star_neg, star_sub, star_add, star_mul, star_nsmul, mul_assoc]
  abel

/-- The adjoint of a flow line is a flow line. -/
protected theorem IsFlow.star {D : Type u} [CStarAlgebra D] {τ : D} {p : Matrix (Fin 2) (Fin 2) D}
    {q : ℝ → Matrix (Fin 2) (Fin 2) D} (hq : IsFlow τ p q) (hτ : IsSelfAdjoint τ) :
    IsFlow τ (star p) (fun s => star (q s)) where
  init := by rw [hq.init]
  deriv s hs i j := by
    rw [star_field hτ]
    exact (hq.deriv s hs j i).star

theorem IsFlow.isSelfAdjoint {D : Type u} [CStarAlgebra D] {τ : D} {p : Matrix (Fin 2) (Fin 2) D}
    {q : ℝ → Matrix (Fin 2) (Fin 2) D} (hq : IsFlow τ p q) (hτ : IsSelfAdjoint τ) (hp : IsSelfAdjoint p) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : IsSelfAdjoint (q s) := by
  have h := hq.star hτ
  rw [hp.star_eq] at h
  exact h.unique hq hs

theorem IsFlow.isIdempotentElem {D : Type u} [CStarAlgebra D] {τ : D} {p : Matrix (Fin 2) (Fin 2) D}
    {q : ℝ → Matrix (Fin 2) (Fin 2) D} (hq : IsFlow τ p q) (hp : IsIdempotentElem p) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : IsIdempotentElem (q s) := by
  obtain ⟨R, hR⟩ := hq.exists_bound
  let a : ℝ → Matrix (Fin 2) (Fin 2) D := fun t => Matrix.scalar (Fin 2) (drift τ (q t))
  let w : ℝ → Matrix (Fin 2) (Fin 2) D → Matrix (Fin 2) (Fin 2) D := fun t x =>
    -(a t * x) - x * a t + 2 • (q t * a t * x) + 2 • (x * a t * q t)
  have ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ ‖τ‖ * (2 * R + 1) := fun t ht =>
    (norm_scalar_le _).trans (norm_drift_le le_rfl fun i j => (norm_entry_le (q t) i j).trans (hR t ht))
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => q t * q t - q t) (w t (q t * q t - q t)) (Icc 0 1) t := fun t ht => by
    have h := hq.hasDerivWithinAt ht
    have h' := (h.mul h).sub h
    rw [field_eq_quad, quad_defect] at h'
    exact h'
  have hw : ∀ t ∈ Ico (0 : ℝ) 1, LipschitzOnWith
      (Real.toNNReal (2 * (‖τ‖ * (2 * R + 1)) + 4 * (‖τ‖ * (2 * R + 1) * R))) (w t) univ := fun t ht => by
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact (norm_defect_sub_le (ha t (Ico_subset_Icc_self ht)) (hR t (Ico_subset_Icc_self ht))).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
  have h0 : ∀ t, w t 0 = 0 := fun t => by simp [w]
  have key : EqOn (fun t => q t * q t - q t) (fun _ => 0) (Icc 0 1) :=
    ODE_solution_unique_of_mem_Icc_right (v := w) (s := fun _ => univ) hw
      (fun t ht => (hderiv t ht).continuousWithinAt)
      (fun t ht => hasDerivWithinAt_Ici_of_Icc (hderiv t (Ico_subset_Icc_self ht)) ht)
      (fun _ _ => mem_univ _) continuousOn_const
      (fun t _ => by rw [h0]; exact hasDerivWithinAt_const _ _ _) (fun _ _ => mem_univ _)
      (by simp only [hq.init]; exact sub_eq_zero.2 hp.eq)
  exact sub_eq_zero.1 (key hs)

/-- The flow stays among the projections. -/
theorem IsFlow.isStarProjection {D : Type u} [CStarAlgebra D] {τ : D} {p : Matrix (Fin 2) (Fin 2) D}
    {q : ℝ → Matrix (Fin 2) (Fin 2) D} (hq : IsFlow τ p q) (hτ : IsSelfAdjoint τ) (hp : IsStarProjection p) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : IsStarProjection (q s) :=
  ⟨hq.isIdempotentElem hp.isIdempotentElem hs, hq.isSelfAdjoint hτ hp.isSelfAdjoint hs⟩

theorem map_drift {D : Type u} [CStarAlgebra D] {E : Type v} [CStarAlgebra E] (π : D →⋆ₐ[ℂ] E) (τ : D)
    (q : Matrix (Fin 2) (Fin 2) D) : drift (π τ) (q.map π) = π (drift τ q) := by
  simp [drift, mu]

theorem map_field {D : Type u} [CStarAlgebra D] {E : Type v} [CStarAlgebra E] (π : D →⋆ₐ[ℂ] E) (τ : D)
    (q : Matrix (Fin 2) (Fin 2) D) (i j : Fin 2) : field (π τ) (q.map π) i j = π (field τ q i j) := by
  rw [field, field, two_nsmul, two_nsmul]
  simp [map_drift, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply]

/-- Naturality. -/
theorem IsFlow.map {D : Type u} [CStarAlgebra D] {E : Type v} [CStarAlgebra E] (π : D →⋆ₐ[ℂ] E) {τ : D}
    {p : Matrix (Fin 2) (Fin 2) D} {q : ℝ → Matrix (Fin 2) (Fin 2) D} (hq : IsFlow τ p q) :
    IsFlow (π τ) (p.map π) (fun s => (q s).map π) where
  init := by rw [hq.init]
  deriv s hs i j := by
    rw [map_field]
    have hπ : Continuous π :=
      (NonUnitalStarAlgHom.instContinuousLinearMapClassComplex (F := D →⋆ₐ[ℂ] E)).map_continuous π
    let L : D →L[ℂ] E := ⟨π.toAlgHom.toLinearMap, hπ⟩
    exact (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hq.deriv s hs i j)

theorem isFlow_zero {D : Type u} [CStarAlgebra D] (p : Matrix (Fin 2) (Fin 2) D) : IsFlow 0 p (fun _ => p) where
  init := rfl
  deriv s _ i j := by
    have : field 0 p = 0 := by simp [field, drift]
    rw [this]
    exact hasDerivWithinAt_const _ _ _

/-- The entries of the field at a projection. -/
theorem norm_field_entry_le {D : Type u} [CStarAlgebra D] (τ : D) {q : Matrix (Fin 2) (Fin 2) D}
    (hq : IsStarProjection q) (i j : Fin 2) : ‖field τ q i j‖ ≤ 100 * ‖τ‖ := by
  have hq2 : ‖q‖ ≤ 2 := by
    simpa using norm_le_of_entry_le (C := 1) (fun i j => by simpa using norm_entry_le_one hq i j)
  have h₁ := norm_quad_le ((norm_scalar_le _).trans (norm_drift_le (le_refl ‖τ‖) (norm_entry_le_one hq))) hq2
  have h₂ := norm_entry_le (field τ q) i j
  rw [← field_eq_quad] at h₁
  linarith [norm_nonneg τ]

/-- The flow moves by at most a multiple of `‖τ‖`. -/
theorem IsFlow.norm_sub_le {D : Type u} [CStarAlgebra D] {τ : D} {p : Matrix (Fin 2) (Fin 2) D}
    {q : ℝ → Matrix (Fin 2) (Fin 2) D} (hq : IsFlow τ p q) (hτ : IsSelfAdjoint τ) (hp : IsStarProjection p) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (i j : Fin 2) : ‖q s i j - p i j‖ ≤ 100 * ‖τ‖ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t ht => hq.deriv t ht i j)
    (fun t ht => norm_field_entry_le τ (hq.isStarProjection hτ hp ht) i j) (convex_Icc 0 1)
    (left_mem_Icc.2 zero_le_one) hs
  rw [hq.init, sub_zero, Real.norm_of_nonneg hs.1] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) hs.2)

end Main

end SoftSphere
