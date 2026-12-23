-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Critical
public import SoftSphere.Flow
import Mathlib

@[expose] public section

/-!
# The flow decreases the norm of `μ`

Along the flow with scalar speed `r`, `μ' = r (2 Ψ(μ) - G μ - μ G)` with `G = 1 + μ` and `Ψ(b) = ∑ q_{ki}* b q_{ki}`.
Up to terms of order `h²`, `μ + h μ'` is the image of `μ` under a positive map that is almost unital. So the norm of
`μ` has no positive right derivative.
-/

namespace SoftSphere

open scoped InnerProductSpace
open Set Filter Topology

universe u

namespace MuFlow

open Critical

/-! ### A function whose norm has no positive right derivative -/

section Dini

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `‖f s + h f'(s)‖ ≤ ‖f s‖ + C h²` for all `h ≥ 0`, then `‖f‖` is largest at the left end. -/
lemma norm_le_of_step {f f' : ℝ → E} (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Icc 0 1) s) {C : ℝ}
    (hC : 0 ≤ C) (hstep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ h : ℝ, 0 ≤ h → ‖f s + h • f' s‖ ≤ ‖f s‖ + C * h ^ 2) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ‖f s‖ ≤ ‖f 0‖ := by
  have hcont : ContinuousOn (fun s => ‖f s‖) (Icc 0 1) := fun t ht => (hf t ht).continuousWithinAt.norm
  refine image_le_of_liminf_slope_right_le_deriv_boundary (B := fun _ => ‖f 0‖) (B' := fun _ => 0) hcont le_rfl
    continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _) (fun x hx ρ hρ => ?_) hs
  have hd : HasDerivWithinAt f (f' x) (Ioi x) x :=
    ((hf x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)).mono Ioi_subset_Ici_self
  have h1 := hd.isLittleO.def (half_pos hρ)
  have hδ : 0 < ρ / (2 * (C + 1)) := by positivity
  have h2 : ∀ᶠ z in 𝓝[>] x, z < x + ρ / (2 * (C + 1)) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
  refine Eventually.frequently ?_
  filter_upwards [h1, h2, self_mem_nhdsWithin] with z hz1 hz2 hz3
  have hz : 0 < z - x := sub_pos.2 hz3
  rw [Real.norm_of_nonneg hz.le] at hz1
  have h3 := hstep x (Ico_subset_Icc_self hx) (z - x) hz.le
  have h4 : ‖f z‖ ≤ ‖f z - f x - (z - x) • f' x‖ + ‖f x + (z - x) • f' x‖ := by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    congr 1; abel
  have h5 : (z - x) * (2 * (C + 1)) < ρ := by
    rw [← lt_div_iff₀ (by positivity)]; linarith
  rw [slope_def_field, div_lt_iff₀ hz]
  nlinarith

end Dini

/-! ### Positive maps `b ↦ ∑ v* b v` -/

section Positive

variable {D : Type*} [CStarAlgebra D]

lemma norm_sum_conj_le {ι : Type*} [Fintype ι] (v : ι → D) {b : D} (hb : IsSelfAdjoint b) :
    ‖∑ i, star (v i) * b * v i‖ ≤ ‖b‖ * ‖∑ i, star (v i) * v i‖ := by
  rcases subsingleton_or_nontrivial D with hD | hD
  · simp [Subsingleton.elim b 0]
  let _ := CStarAlgebra.spectralOrder D
  have _ := CStarAlgebra.spectralOrderedRing D
  have hsum : ∀ c : ℝ, ∑ i, star (v i) * algebraMap ℝ D c * v i = c • ∑ i, star (v i) * v i := fun c => by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
  have hsa : IsSelfAdjoint (∑ i, star (v i) * v i) :=
    isSelfAdjoint_sum _ fun i _ => IsSelfAdjoint.star_mul_self (v i)
  have hsa' : IsSelfAdjoint (∑ i, star (v i) * b * v i) :=
    isSelfAdjoint_sum _ fun i _ => hb.conjugate' (v i)
  have hN : ‖b‖ • ∑ i, star (v i) * v i ≤ algebraMap ℝ D (‖b‖ * ‖∑ i, star (v i) * v i‖) := by
    rw [map_mul, ← Algebra.smul_def]
    exact smul_le_smul_of_nonneg_left hsa.le_algebraMap_norm_self (norm_nonneg b)
  have hup : ∑ i, star (v i) * b * v i ≤ algebraMap ℝ D (‖b‖ * ‖∑ i, star (v i) * v i‖) := by
    refine le_trans ?_ hN
    rw [← hsum]
    exact Finset.sum_le_sum fun i _ => star_left_conjugate_le_conjugate hb.le_algebraMap_norm_self _
  have hlow : algebraMap ℝ D (-(‖b‖ * ‖∑ i, star (v i) * v i‖)) ≤ ∑ i, star (v i) * b * v i := by
    rw [map_neg]
    refine le_trans (neg_le_neg hN) ?_
    rw [← neg_smul, ← hsum, map_neg]
    exact Finset.sum_le_sum fun i _ => star_left_conjugate_le_conjugate hb.neg_algebraMap_norm_le_self _
  rw [le_algebraMap_iff_spectrum_le (ha := hsa')] at hup
  rw [algebraMap_le_iff_le_spectrum (ha := hsa')] at hlow
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum _ hsa' with h | h
  · exact hup _ h
  · linarith [hlow _ h]

end Positive

/-! ### The derivative of `μ` -/

section Derivative

variable {D : Type*} [CStarAlgebra D]

/-- `r (2 Ψ(m) - G m - m G)` with `m = μ(q)`, `G = 1 + m`, `Ψ(b) = ∑ q_{ik} b q_{ki}`. -/
noncomputable def muField (r : ℝ) (q : Matrix (Fin 2) (Fin 2) D) : D :=
  r • ((2 : ℝ) • ∑ x : Fin 2 × Fin 2, q x.2 x.1 * mu q * q x.1 x.2 - ((1 + mu q) * mu q + mu q * (1 + mu q)))

lemma one_add_mu (q : Matrix (Fin 2) (Fin 2) D) : 1 + mu q = q 0 0 + q 1 1 := by
  rw [mu]; abel

/-- `Ψ(1) = G`. -/
lemma sum_entries {q : Matrix (Fin 2) (Fin 2) D} (hq : IsStarProjection q) :
    ∑ x : Fin 2 × Fin 2, q x.2 x.1 * q x.1 x.2 = 1 + mu q := by
  rw [one_add_mu, Fintype.sum_prod_type_right, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  exact congrArg₂ _ (entry_eq hq 0 0) (entry_eq hq 1 1)

lemma star_mu {q : Matrix (Fin 2) (Fin 2) D} (hq : IsStarProjection q) : IsSelfAdjoint (mu q) := by
  rw [IsSelfAdjoint, mu, star_sub, star_add, star_entry hq, star_entry hq, star_one]

lemma drift_scalar (r : ℝ) (q : Matrix (Fin 2) (Fin 2) D) : drift (algebraMap ℂ D r) q = r • mu q := by
  rw [drift, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← two_smul ℂ, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul, Complex.coe_smul]

lemma field_trace (r : ℝ) (q : Matrix (Fin 2) (Fin 2) D) :
    field (algebraMap ℂ D r) q 0 0 + field (algebraMap ℂ D r) q 1 1 = muField r q := by
  have h : ∀ i, field (algebraMap ℂ D r) q i i =
      -((r • mu q) * q i i + q i i * (r • mu q) - (2 : ℕ) • ∑ k, q i k * (r • mu q) * q k i) := fun i => by
    simp only [field, drift_scalar, Matrix.scalar_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.mul_apply (M := q * _)]
  rw [h, h, muField, one_add_mu, Fintype.sum_prod_type_right]
  simp only [Fin.sum_univ_two, mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
  module

lemma hasDerivWithinAt_mu {r : ℝ} {p : Matrix (Fin 2) (Fin 2) D} {q : ℝ → Matrix (Fin 2) (Fin 2) D}
    (hq : IsFlow (algebraMap ℂ D r) p q) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t => mu (q t)) (muField r (q s)) (Icc 0 1) s := by
  rw [← field_trace]
  exact ((hq.deriv s hs 0 0).add (hq.deriv s hs 1 1)).sub_const 1

/-- The step `m + h m'` is the image of `m` under a positive map, up to a term of order `h²`. -/
lemma step_eq (t : ℝ) (r h : ℝ) (ht : t = h * r) (q : Matrix (Fin 2) (Fin 2) D) :
    mu q + h • muField r q = ((1 - t • (1 + mu q)) * mu q * (1 - t • (1 + mu q))
      + (2 * t) • ∑ x : Fin 2 × Fin 2, q x.2 x.1 * mu q * q x.1 x.2)
      - (t * t) • ((1 + mu q) * mu q * (1 + mu q)) := by
  subst ht
  rw [muField]
  generalize ∑ x : Fin 2 × Fin 2, q x.2 x.1 * mu q * q x.1 x.2 = P
  generalize 1 + mu q = G
  generalize mu q = m
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc]
  module

lemma norm_mu_le_three {q : Matrix (Fin 2) (Fin 2) D} (hq : IsStarProjection q) : ‖mu q‖ ≤ 3 := by
  linarith [norm_mu_le_of_entry (norm_entry_le_one hq)]

lemma norm_one_add_mu_le {q : Matrix (Fin 2) (Fin 2) D} (hq : IsStarProjection q) : ‖1 + mu q‖ ≤ 2 := by
  rw [one_add_mu]
  linarith [norm_add_le (q 0 0) (q 1 1), norm_entry_le_one hq 0 0, norm_entry_le_one hq 1 1]

/-- The positive map `b ↦ (1 - t G) b (1 - t G) + 2 t Ψ(b)` sends `1` to `1 + t² G²`. -/
lemma norm_positive_le {q : Matrix (Fin 2) (Fin 2) D} (hq : IsStarProjection q) {t : ℝ} (ht : 0 ≤ t) :
    ‖(1 - t • (1 + mu q)) * mu q * (1 - t • (1 + mu q)) + (2 * t) • ∑ x : Fin 2 × Fin 2, q x.2 x.1 * mu q * q x.1 x.2‖
      ≤ ‖mu q‖ * (1 + 4 * t ^ 2) := by
  have hG : IsSelfAdjoint (1 + mu q) := (IsSelfAdjoint.one D).add (star_mu hq)
  let v : Option (Fin 2 × Fin 2) → D := fun o => o.elim (1 - t • (1 + mu q)) fun x => √(2 * t) • q x.1 x.2
  have hs : √(2 * t) * √(2 * t) = 2 * t := Real.mul_self_sqrt (by positivity)
  have hv0 : star (1 - t • (1 + mu q)) = 1 - t • (1 + mu q) := by
    rw [star_sub, star_smul, hG.star_eq, star_one, star_trivial]
  have hv : ∀ b : D, ∑ o, star (v o) * b * v o = (1 - t • (1 + mu q)) * b * (1 - t • (1 + mu q))
      + (2 * t) • ∑ x : Fin 2 × Fin 2, q x.2 x.1 * b * q x.1 x.2 := fun b => by
    rw [Fintype.sum_option, Finset.smul_sum]
    refine congrArg₂ _ (by simp only [v, Option.elim, hv0]) (Finset.sum_congr rfl fun x _ => ?_)
    simp only [v, Option.elim, star_smul, star_trivial, star_entry hq, smul_mul_assoc, mul_smul_comm, smul_smul, hs]
  have h1 : ∑ o, star (v o) * v o = 1 + (t * t) • ((1 + mu q) * (1 + mu q)) := by
    have h := hv 1
    simp only [mul_one, sum_entries hq] at h
    rw [h]
    generalize 1 + mu q = G
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    module
  have h2 : ‖(1 : D) + (t * t) • ((1 + mu q) * (1 + mu q))‖ ≤ 1 + 4 * t ^ 2 := by
    have ha := norm_add_le (1 : D) ((t * t) • ((1 + mu q) * (1 + mu q)))
    have hb := norm_one_le_one (D := D)
    have hc := norm_mul_le (1 + mu q) (1 + mu q)
    have hd := norm_one_add_mu_le hq
    have he : ‖1 + mu q‖ * ‖1 + mu q‖ ≤ 2 * 2 := mul_le_mul hd hd (norm_nonneg _) zero_le_two
    rw [norm_smul, Real.norm_of_nonneg (mul_self_nonneg t)] at ha
    have hf := mul_le_mul_of_nonneg_left (hc.trans he) (mul_self_nonneg t)
    linarith
  have h := norm_sum_conj_le v (star_mu hq)
  rw [hv, h1] at h
  exact h.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

lemma norm_step_le {q : Matrix (Fin 2) (Fin 2) D} (hq : IsStarProjection q) {r h : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h) :
    ‖mu q + h • muField r q‖ ≤ ‖mu q‖ + 24 * r ^ 2 * h ^ 2 := by
  have h1 := norm_positive_le hq (mul_nonneg hh hr)
  have h2 : ‖(h * r * (h * r)) • ((1 + mu q) * mu q * (1 + mu q))‖ ≤ h * r * (h * r) * (2 * 3 * 2) := by
    rw [norm_smul, Real.norm_of_nonneg (mul_self_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_self_nonneg _)
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans ?_) (norm_one_add_mu_le hq) (norm_nonneg _)
      (by norm_num))
    exact mul_le_mul (norm_one_add_mu_le hq) (norm_mu_le_three hq) (norm_nonneg _) zero_le_two
  have h3 := mul_le_mul_of_nonneg_right (norm_mu_le_three hq) (sq_nonneg (h * r))
  rw [step_eq (h * r) r h rfl]
  refine (norm_sub_le _ _).trans ?_
  linarith

end Derivative

/-! ### The vectors on which `μ` attains its norm -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma re_inner_le {T : H →L[ℂ] H} {δ : ℝ} (hT : ‖T‖ ≤ δ) (η : H) : (⟪η, T η⟫_ℂ).re ≤ δ * ‖η‖ ^ 2 := by
  have h1 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) η (T η))
  have h2 := mul_le_mul_of_nonneg_left (T.le_of_opNorm_le hT η) (norm_nonneg η)
  linarith

/-- Equality in `re ⟨η, T η⟩ ≤ δ ‖η‖²` forces `T η = δ η`. -/
lemma eq_smul_of_attained {T : H →L[ℂ] H} {δ : ℝ} (hT : ‖T‖ ≤ δ) {η : H}
    (h : δ * ‖η‖ ^ 2 ≤ (⟪η, T η⟫_ℂ).re) : T η = (δ : ℂ) • η := by
  have h0 : 0 ≤ δ := (norm_nonneg T).trans hT
  have h1 := norm_sub_sq (𝕜 := ℂ) ((δ : ℂ) • η) (T η)
  have h2 : RCLike.re ⟪(δ : ℂ) • η, T η⟫_ℂ = δ * (⟪η, T η⟫_ℂ).re := by
    rw [inner_smul_left, Complex.conj_ofReal]
    exact Complex.re_ofReal_mul _ _
  have h3 : ‖(δ : ℂ) • η‖ = δ * ‖η‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h0]
  have h4 : ‖T η‖ ^ 2 ≤ (δ * ‖η‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (T.le_of_opNorm_le hT η) 2
  have h5 := mul_le_mul_of_nonneg_left h h0
  rw [h2, h3] at h1
  have h6 : ‖(δ : ℂ) • η - T η‖ ^ 2 ≤ 0 := by nlinarith
  have h7 : ‖(δ : ℂ) • η - T η‖ = 0 := by
    have := le_antisymm h6 (sq_nonneg _)
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  exact (sub_eq_zero.1 (norm_eq_zero.1 h7)).symm

variable [CompleteSpace H]

lemma inner_entry {q : Matrix (Fin 2) (Fin 2) (H →L[ℂ] H)} (hq : IsStarProjection q) (i j : Fin 2) (η ζ : H) :
    ⟪η, q i j ζ⟫_ℂ = ⟪q j i η, ζ⟫_ℂ := by
  rw [← star_entry hq j i, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

lemma inner_mu {q : Matrix (Fin 2) (Fin 2) (H →L[ℂ] H)} (hq : IsStarProjection q) (η ζ : H) :
    ⟪η, mu q ζ⟫_ℂ = ⟪mu q η, ζ⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, (star_mu hq).star_eq]

/-- `⟨η, G η⟩ = ∑ ‖q_{ki} η‖²`. -/
lemma inner_one_add_mu {q : Matrix (Fin 2) (Fin 2) (H →L[ℂ] H)} (hq : IsStarProjection q) (η : H) :
    (⟪η, (1 + mu q) η⟫_ℂ).re = ∑ x : Fin 2 × Fin 2, ‖q x.1 x.2 η‖ ^ 2 := by
  rw [← sum_entries hq, sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_apply_eq_comp, inner_entry hq]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- On a vector with `σ μ(q) η = δ η` the derivative of `⟨η, σ μ η⟩` is `-2 r ∑ ⟨q_{ki} η, (δ - σ μ(q)) q_{ki} η⟩`. -/
lemma inner_muField {q : Matrix (Fin 2) (Fin 2) (H →L[ℂ] H)} (hq : IsStarProjection q) (r σ δ : ℝ) {η : H}
    (hη : ((σ : ℂ) • mu q) η = (δ : ℂ) • η) :
    σ * (⟪η, muField r q η⟫_ℂ).re = -(2 * r * ∑ x : Fin 2 × Fin 2,
      (δ * ‖q x.1 x.2 η‖ ^ 2 - (⟪q x.1 x.2 η, ((σ : ℂ) • mu q) (q x.1 x.2 η)⟫_ℂ).re)) := by
  have hσ : ∀ ζ ω : H, (⟪ζ, ((σ : ℂ) • mu q) ω⟫_ℂ).re = σ * (⟪ζ, mu q ω⟫_ℂ).re := fun ζ ω => by
    rw [smul_apply, inner_smul_right]
    exact Complex.re_ofReal_mul _ _
  have h1 : σ * (⟪η, (1 + mu q) (mu q η)⟫_ℂ).re = δ * (⟪η, (1 + mu q) η⟫_ℂ).re := by
    have : (σ : ℂ) * ⟪η, (1 + mu q) (mu q η)⟫_ℂ = (δ : ℂ) * ⟪η, (1 + mu q) η⟫_ℂ := by
      rw [← inner_smul_right, ← inner_smul_right, ← map_smul, ← map_smul (1 + mu q) (δ : ℂ), ← hη,
        smul_apply]
    have h := congrArg Complex.re this
    rwa [Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h
  have h2 : σ * (⟪η, mu q ((1 + mu q) η)⟫_ℂ).re = δ * (⟪η, (1 + mu q) η⟫_ℂ).re := by
    have : (σ : ℂ) * ⟪η, mu q ((1 + mu q) η)⟫_ℂ = (δ : ℂ) * ⟪η, (1 + mu q) η⟫_ℂ := by
      rw [inner_mu hq, ← Complex.conj_ofReal σ, ← Complex.conj_ofReal δ, ← inner_smul_left, ← inner_smul_left, ← hη,
        smul_apply]
    have h := congrArg Complex.re this
    rwa [Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h
  have h3 : (⟪η, muField r q η⟫_ℂ).re = r * (2 * ∑ x : Fin 2 × Fin 2, (⟪q x.1 x.2 η, mu q (q x.1 x.2 η)⟫_ℂ).re
      - ((⟪η, (1 + mu q) (mu q η)⟫_ℂ).re + (⟪η, mu q ((1 + mu q) η)⟫_ℂ).re)) := by
    have hs : (⟪η, (∑ x : Fin 2 × Fin 2, q x.2 x.1 * mu q * q x.1 x.2) η⟫_ℂ).re =
        ∑ x : Fin 2 × Fin 2, (⟪q x.1 x.2 η, mu q (q x.1 x.2 η)⟫_ℂ).re := by
      rw [sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_apply_eq_comp, mul_apply_eq_comp, inner_entry hq]
    rw [← hs, muField, ← Complex.coe_smul, ← Complex.coe_smul, smul_apply, inner_smul_right,
      Complex.re_ofReal_mul, sub_apply, inner_sub_right, Complex.sub_re,
      smul_apply, inner_smul_right, Complex.re_ofReal_mul, add_apply,
      inner_add_right, Complex.add_re, mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [hσ]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← inner_one_add_mu hq, h3]
  linear_combination -r * h1 - r * h2

/-- A function on `[0, 1]` that is largest at `1` has a nonnegative derivative there. -/
lemma deriv_nonneg_of_max {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivWithinAt g g' (Icc 0 1) 1)
    (hmax : ∀ s ∈ Icc (0 : ℝ) 1, g s ≤ g 1) : 0 ≤ g' := by
  have hm : IsLocalMaxOn g (Icc 0 1) 1 := by
    filter_upwards [self_mem_nhdsWithin] with s hs using hmax s hs
  have hy : (0 : ℝ) - 1 ∈ posTangentConeAt (Icc (0 : ℝ) 1) 1 :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm, segment_eq_Icc zero_le_one])
  have := hm.hasFDerivWithinAt_nonpos hg.hasFDerivWithinAt hy
  simpa using this

/-- If `‖μ(q_s)‖ ≤ δ` along the flow, the entries of `q_1` leave the space `{σ μ(q_1) = δ}` invariant. -/
lemma entries_invariant {r : ℝ} (hr : 0 < r) {p : Matrix (Fin 2) (Fin 2) (H →L[ℂ] H)}
    {q : ℝ → Matrix (Fin 2) (Fin 2) (H →L[ℂ] H)} (hq : IsFlow (algebraMap ℂ (H →L[ℂ] H) r) p q)
    (hq1 : IsStarProjection (q 1)) {δ σ : ℝ} (hle : ∀ s ∈ Icc (0 : ℝ) 1, ‖(σ : ℂ) • mu (q s)‖ ≤ δ) {η : H}
    (hη : ((σ : ℂ) • mu (q 1)) η = (δ : ℂ) • η) (i j : Fin 2) :
    ((σ : ℂ) • mu (q 1)) (q 1 i j η) = (δ : ℂ) • q 1 i j η := by
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let L : (H →L[ℂ] H) →L[ℝ] ℝ := Complex.reCLM.comp
    (((innerSL ℂ η).comp (ContinuousLinearMap.apply ℂ H η)).restrictScalars ℝ)
  have hL : ∀ T : H →L[ℂ] H, L T = (⟪η, T η⟫_ℂ).re := fun T => rfl
  have hσ : ∀ T : H →L[ℂ] H, (⟪η, ((σ : ℂ) • T) η⟫_ℂ).re = σ * L T := fun T => by
    rw [hL, smul_apply, inner_smul_right]
    exact Complex.re_ofReal_mul _ _
  have hd : HasDerivWithinAt (fun s => σ * L (mu (q s))) (σ * L (muField r (q 1))) (Icc 0 1) 1 :=
    (L.hasFDerivAt.comp_hasDerivWithinAt 1 (hasDerivWithinAt_mu hq h1mem)).const_mul σ
  have hend : σ * L (mu (q 1)) = δ * ‖η‖ ^ 2 := by
    rw [← hσ, hη, inner_smul_right, Complex.re_ofReal_mul]
    exact congrArg _ (inner_self_eq_norm_sq (𝕜 := ℂ) η)
  have hnonneg := deriv_nonneg_of_max hd fun s hs => by
    rw [hend, ← hσ]
    exact re_inner_le (hle s hs) η
  rw [hL, inner_muField hq1 r σ δ hη] at hnonneg
  have hterm : ∀ x : Fin 2 × Fin 2, 0 ≤ δ * ‖q 1 x.1 x.2 η‖ ^ 2
      - (⟪q 1 x.1 x.2 η, ((σ : ℂ) • mu (q 1)) (q 1 x.1 x.2 η)⟫_ℂ).re := fun x =>
    sub_nonneg.2 (re_inner_le (hle 1 h1mem) _)
  have hsum := Finset.single_le_sum (fun x _ => hterm x) (Finset.mem_univ (i, j))
  refine eq_smul_of_attained (hle 1 h1mem) ?_
  dsimp only at hsum
  nlinarith

/-- The conclusion for either sign: the case `σ = -1` is the case `σ = 1` for the projection `1 - q`. -/
lemma exists_of_invariant {q : Matrix (Fin 2) (Fin 2) (H →L[ℂ] H)} (hq : IsStarProjection q) {δ σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (h0 : 0 < δ) (h1 : δ < 1) {ξ : H} (hξ : ξ ≠ 0)
    (hatt : ((σ : ℂ) • mu q) ξ = (δ : ℂ) • ξ)
    (hinv : ∀ η : H, ((σ : ℂ) • mu q) η = (δ : ℂ) • η → ∀ i j, ((σ : ℂ) • mu q) (q i j η) = (δ : ℂ) • q i j η) :
    ∃ n : ℕ, (n : ℝ) * δ = 1 := by
  let T : H →L[ℂ] H := (σ : ℂ) • mu q - (δ : ℂ) • 1
  let K : Submodule ℂ H := LinearMap.ker (T : H →ₗ[ℂ] H)
  have hmem : ∀ η : H, η ∈ K ↔ ((σ : ℂ) • mu q) η = (δ : ℂ) • η := fun η => sub_eq_zero
  have hclosed : IsClosed (K : Set H) := T.isClosed_ker
  have hne : K ≠ ⊥ := fun h => hξ ((Submodule.eq_bot_iff K).1 h ξ ((hmem ξ).2 hatt))
  have hK : ∀ i j, ∀ η ∈ K, q i j η ∈ K := fun i j η hη => (hmem _).2 (hinv η ((hmem η).1 hη) i j)
  rcases hσ with rfl | rfl
  · refine critical_level_of_invariant hq h0 h1 K hclosed hne hK fun η hη => ?_
    simpa using (hmem η).1 hη
  · refine critical_level_of_invariant hq.one_sub h0 h1 K hclosed hne (fun i j η hη => ?_) fun η hη => ?_
    · rw [Matrix.sub_apply, sub_apply]
      refine K.sub_mem ?_ (hK i j η hη)
      by_cases hij : i = j
      · subst hij
        rwa [Matrix.one_apply_eq]
      · simp [Matrix.one_apply_ne hij]
    · have hmu : mu (1 - q) = -mu q := by
        simp only [mu, Matrix.sub_apply, Matrix.one_apply_eq]; abel
      rw [hmu, ← (hmem η).1 hη]
      simp

end Hilbert

end MuFlow

open MuFlow Critical

/-- Along the flow with scalar speed the norm of `μ` does not increase. -/
theorem IsFlow.norm_mu_le {D : Type u} [CStarAlgebra D] {r : ℝ} (hr : 0 ≤ r) {p : Matrix (Fin 2) (Fin 2) D}
    (hp : IsStarProjection p) {q : ℝ → Matrix (Fin 2) (Fin 2) D} (hq : IsFlow (algebraMap ℂ D r) p q) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : ‖mu (q s)‖ ≤ ‖mu p‖ := by
  have hτ : IsSelfAdjoint (algebraMap ℂ D r) := IsSelfAdjoint.algebraMap D (Complex.conj_ofReal r)
  have h := norm_le_of_step (fun t ht => hasDerivWithinAt_mu hq ht) (C := 24 * r ^ 2) (by positivity)
    (fun t ht h hh => norm_step_le (hq.isStarProjection hτ hp ht) hr hh) hs
  rwa [hq.init] at h

/-- If the norm of `μ` has not dropped below `δ` at the end of the flow, and the level is attained by a vector, then
`δ` is a critical level. -/
theorem IsFlow.critical_of_attained {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {r : ℝ} (hr : 0 < r) {p : Matrix (Fin 2) (Fin 2) (H →L[ℂ] H)} (hp : IsStarProjection p)
    {q : ℝ → Matrix (Fin 2) (Fin 2) (H →L[ℂ] H)} (hq : IsFlow (algebraMap ℂ (H →L[ℂ] H) r) p q)
    {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (hμ : ‖mu p‖ ≤ δ) {ξ : H} (hξ : ‖ξ‖ = 1)
    (hatt : ⟪ξ, mu (q 1) ξ⟫_ℂ = δ ∨ ⟪ξ, mu (q 1) ξ⟫_ℂ = -δ) : ∃ n : ℕ, (n : ℝ) * δ = 1 := by
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hτ : IsSelfAdjoint (algebraMap ℂ (H →L[ℂ] H) r) := IsSelfAdjoint.algebraMap _ (Complex.conj_ofReal r)
  have hq1 : IsStarProjection (q 1) := hq.isStarProjection hτ hp h1mem
  obtain ⟨σ, hσ, hval⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ⟪ξ, ((σ : ℂ) • mu (q 1)) ξ⟫_ℂ = δ := by
    rcases hatt with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simp [h]⟩
  have hle : ∀ s ∈ Icc (0 : ℝ) 1, ‖(σ : ℂ) • mu (q s)‖ ≤ δ := fun s hs => by
    have hn : ‖(σ : ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [norm_smul, hn, one_mul]
    exact (hq.norm_mu_le hr.le hp hs).trans hμ
  refine exists_of_invariant hq1 hσ h0 h1 (norm_ne_zero_iff.1 (by rw [hξ]; exact one_ne_zero)) ?_
    fun η hη i j => entries_invariant hr hq hq1 hle hη i j
  refine eq_smul_of_attained (hle 1 h1mem) (le_of_eq ?_)
  rw [hval, hξ, Complex.ofReal_re, one_pow, mul_one]

end SoftSphere
