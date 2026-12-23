-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Defs
import Mathlib

@[expose] public section

/-!
# Critical levels
-/

namespace SoftSphere

open scoped InnerProductSpace

universe u

namespace Critical

/-! ### The relations between the entries of a projection -/

section Relations

variable {A : Type*} [CStarAlgebra A] {p : Matrix (Fin 2) (Fin 2) A}

lemma star_entry (hp : IsStarProjection p) (i j : Fin 2) : star (p i j) = p j i := by
  have h := congrFun (congrFun hp.isSelfAdjoint.star_eq j) i
  rwa [Matrix.star_apply] at h

lemma entry_eq (hp : IsStarProjection p) (i j : Fin 2) : p i 0 * p 0 j + p i 1 * p 1 j = p i j := by
  have h := congrFun (congrFun hp.isIdempotentElem.eq i) j
  rwa [Matrix.mul_apply, Fin.sum_univ_two] at h

lemma corner_eq {c : ℝ} (hμ : mu p = algebraMap ℝ A c) : p 1 1 = 1 + algebraMap ℝ A c - p 0 0 := by
  rw [← hμ, mu]; abel

/-- `y* a = (a - c) y*` for `a = p₁₁` and `y = p₁₂`. -/
lemma intertwine_up (hp : IsStarProjection p) {c : ℝ} (hμ : mu p = algebraMap ℝ A c) :
    p 1 0 * p 0 0 = (p 0 0 - algebraMap ℝ A c) * p 1 0 := by
  have h := entry_eq hp 1 0
  rw [corner_eq hμ] at h
  have h' : p 1 0 * p 0 0 + (p 1 0 + algebraMap ℝ A c * p 1 0 - p 0 0 * p 1 0) = p 1 0 := by
    simpa only [add_mul, sub_mul, one_mul] using h
  rw [sub_mul]
  have := sub_eq_zero.mpr h'
  rw [← sub_eq_zero, ← this]
  abel

/-- `y a = (a + c) y` for `a = p₁₁` and `y = p₁₂`. -/
lemma intertwine_down (hp : IsStarProjection p) {c : ℝ} (hμ : mu p = algebraMap ℝ A c) :
    p 0 1 * p 0 0 = (p 0 0 + algebraMap ℝ A c) * p 0 1 := by
  have h := entry_eq hp 0 1
  have hc := Algebra.commutes c (p 0 1)
  rw [corner_eq hμ] at h
  have h' : p 0 0 * p 0 1 + (p 0 1 + p 0 1 * algebraMap ℝ A c - p 0 1 * p 0 0) = p 0 1 := by
    simpa only [mul_add, mul_sub, mul_one] using h
  rw [← hc] at h'
  rw [add_mul]
  have := sub_eq_zero.mpr h'
  rw [← sub_eq_zero, ← neg_eq_zero, ← this]
  abel

lemma mul_up (hp : IsStarProjection p) : p 0 1 * p 1 0 = p 0 0 - p 0 0 * p 0 0 := by
  rw [eq_sub_iff_add_eq, add_comm]; exact entry_eq hp 0 0

lemma mul_down (hp : IsStarProjection p) : p 1 0 * p 0 1 = p 1 1 - p 1 1 * p 1 1 := by
  rw [eq_sub_iff_add_eq]; exact entry_eq hp 1 1

end Relations

/-! ### Steps in the spectrum -/

section Spectrum

variable {A : Type*} [CStarAlgebra A]

/-- A real spectral value `t` of a self-adjoint `a` cannot satisfy `r = l (a - t)` with a scalar `r ≠ 0`. -/
lemma eq_zero_of_mem_spectrum {a l : A} (ha : IsSelfAdjoint a) {t r : ℝ} (ht : t ∈ spectrum ℝ a)
    (h : l * (a - algebraMap ℝ A t) = algebraMap ℝ A r) : r = 0 := by
  by_contra hr
  refine spectrum.mem_iff.mp ht ?_
  rw [← neg_sub, IsUnit.neg_iff]
  have hsa : star (a - algebraMap ℝ A t) = a - algebraMap ℝ A t := by
    rw [star_sub, ha.star_eq, (IsSelfAdjoint.algebraMap A (IsSelfAdjoint.all t)).star_eq]
  have hl : (r⁻¹ • l) * (a - algebraMap ℝ A t) = 1 := by
    rw [smul_mul_assoc, h, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hr, one_smul]
  have hright : (a - algebraMap ℝ A t) * star (r⁻¹ • l) = 1 := by
    have := congrArg star hl
    rwa [star_mul, hsa, star_one] at this
  exact isUnit_iff_exists_and_exists.mpr ⟨⟨_, hright⟩, ⟨_, hl⟩⟩

/-- If `s a = (a + d) s`, `t` is a spectral value of `a` and `t - d` is not, then `a - t` is a right factor of `s`,
hence of `w s` for every `w`. -/
lemma exists_factor {a s w : A} {d t : ℝ} (hs : s * a = (a + algebraMap ℝ A d) * s)
    (ht : t - d ∉ spectrum ℝ a) : ∃ l, w * s = l * (a - algebraMap ℝ A t) := by
  obtain ⟨u, hu⟩ := spectrum.notMem_iff.mp ht
  refine ⟨-(w * ↑u⁻¹ * s), ?_⟩
  have h1 : s * (a - algebraMap ℝ A t) = -(↑u * s) := by
    rw [hu, mul_sub, hs, ← Algebra.commutes t s, map_sub]; noncomm_ring
  have h2 : (↑u⁻¹ : A) * (↑u * s) = s := by rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [neg_mul, mul_assoc, h1, mul_neg, neg_neg, mul_assoc, h2]

variable {p : Matrix (Fin 2) (Fin 2) A}

/-- Going up: `t + c` is a spectral value of `p₁₁`, or `t (1 - t) = 0`. -/
lemma step_up (hp : IsStarProjection p) {c : ℝ} (hμ : mu p = algebraMap ℝ A c) {t : ℝ}
    (ht : t ∈ spectrum ℝ (p 0 0)) (hn : t + c ∉ spectrum ℝ (p 0 0)) : t * (1 - t) = 0 := by
  have hs : p 1 0 * p 0 0 = (p 0 0 + algebraMap ℝ A (-c)) * p 1 0 := by
    rw [intertwine_up hp hμ, map_neg, sub_eq_add_neg]
  obtain ⟨l, hl⟩ := exists_factor (w := p 0 1) hs (t := t) (by rwa [sub_neg_eq_add])
  rw [mul_up hp] at hl
  refine eq_zero_of_mem_spectrum (l := l + (p 0 0 - 1 + algebraMap ℝ A t)) (star_entry hp 0 0) ht ?_
  rw [add_mul, ← hl]
  have hc := Algebra.commutes t (p 0 0)
  simp only [map_mul, map_sub, mul_sub, sub_mul, add_mul, mul_one, one_mul, hc]
  abel

/-- Going down: `t - c` is a spectral value of `p₁₁`, or `(t - c) (1 + c - t) = 0`. -/
lemma step_down (hp : IsStarProjection p) {c : ℝ} (hμ : mu p = algebraMap ℝ A c) {t : ℝ}
    (ht : t ∈ spectrum ℝ (p 0 0)) (hn : t - c ∉ spectrum ℝ (p 0 0)) : (t - c) * (1 + c - t) = 0 := by
  obtain ⟨l, hl⟩ := exists_factor (w := p 1 0) (intertwine_down hp hμ) hn
  rw [mul_down hp, corner_eq hμ] at hl
  refine eq_zero_of_mem_spectrum
    (l := l + (p 0 0 + algebraMap ℝ A t - 1 - 2 * algebraMap ℝ A c)) (star_entry hp 0 0) ht ?_
  rw [add_mul, ← hl]
  have hc := Algebra.commutes t (p 0 0)
  have hd := Algebra.commutes c (p 0 0)
  have he := Algebra.commutes c (algebraMap ℝ A t)
  simp only [map_mul, map_sub, map_add, mul_sub, sub_mul, add_mul, mul_add, mul_one, one_mul, two_mul,
    hc, hd, he]
  abel

/-- The spectrum of `p₁₁` lies in `[c, 1]`. -/
lemma spectrum_bounds (hp : IsStarProjection p) {c : ℝ} (hμ : mu p = algebraMap ℝ A c) {t : ℝ}
    (ht : t ∈ spectrum ℝ (p 0 0)) : c ≤ t ∧ t ≤ 1 := by
  have hsa : IsSelfAdjoint (p 0 0) := star_entry hp 0 0
  have h1 : 0 ≤ t - t * t := by
    have hcfc : cfc (fun r : ℝ => r - r * r) (p 0 0) = star (p 1 0) * p 1 0 := by
      rw [star_entry hp, mul_up hp, cfc_sub (fun r : ℝ => r) (fun r : ℝ => r * r) (p 0 0),
        cfc_mul (fun r : ℝ => r) (fun r : ℝ => r) (p 0 0), cfc_id' ℝ (p 0 0)]
    have hmem : t - t * t ∈ spectrum ℝ (star (p 1 0) * p 1 0) := by
      rw [← hcfc, cfc_map_spectrum (fun r : ℝ => r - r * r) (p 0 0)]
      exact ⟨t, ht, rfl⟩
    exact spectrum_star_mul_self_nonneg _ hmem
  have h2 : 0 ≤ (1 + c - t) - (1 + c - t) * (1 + c - t) := by
    have hb : cfc (fun r : ℝ => 1 + c - r) (p 0 0) = p 1 1 := by
      rw [cfc_sub (fun _ : ℝ => 1 + c) (fun r : ℝ => r) (p 0 0), cfc_const (1 + c) (p 0 0), cfc_id' ℝ (p 0 0),
        corner_eq hμ, map_add, map_one]
    have hcfc : cfc (fun r : ℝ => (1 + c - r) - (1 + c - r) * (1 + c - r)) (p 0 0) =
        star (p 0 1) * p 0 1 := by
      rw [star_entry hp, mul_down hp,
        cfc_sub (fun r : ℝ => 1 + c - r) (fun r : ℝ => (1 + c - r) * (1 + c - r)) (p 0 0),
        cfc_mul (fun r : ℝ => 1 + c - r) (fun r : ℝ => 1 + c - r) (p 0 0), hb]
    have hmem : (1 + c - t) - (1 + c - t) * (1 + c - t) ∈ spectrum ℝ (star (p 0 1) * p 0 1) := by
      rw [← hcfc, cfc_map_spectrum (fun r : ℝ => (1 + c - r) - (1 + c - r) * (1 + c - r)) (p 0 0)]
      exact ⟨t, ht, rfl⟩
    exact spectrum_star_mul_self_nonneg _ hmem
  constructor <;> nlinarith

/-- `1` is a spectral value of `p₁₁`. -/
lemma one_mem_spectrum [Nontrivial A] (hp : IsStarProjection p) {c : ℝ} (h0 : 0 < c)
    (hμ : mu p = algebraMap ℝ A c) : (1 : ℝ) ∈ spectrum ℝ (p 0 0) := by
  by_contra h1
  have hsa : IsSelfAdjoint (p 0 0) := star_entry hp 0 0
  obtain ⟨t, ht⟩ : (spectrum ℝ (p 0 0)).Nonempty :=
    ContinuousFunctionalCalculus.spectrum_nonempty (p 0 0) hsa
  have key : ∀ m : ℕ, t + m * c ∈ spectrum ℝ (p 0 0) := by
    intro m
    induction m with
    | zero => simpa using ht
    | succ m ih =>
      by_contra hn
      have hn' : t + m * c + c ∉ spectrum ℝ (p 0 0) := by
        rwa [show t + m * c + c = t + (m + 1 : ℕ) * c by push_cast; ring]
      have hb := spectrum_bounds hp hμ ih
      rcases mul_eq_zero.mp (step_up hp hμ ih hn') with h | h
      · linarith [hb.1]
      · exact h1 (by rwa [show t + m * c = 1 by linarith] at ih)
  obtain ⟨m, hm⟩ := exists_nat_gt ((1 - t) / c)
  rw [div_lt_iff₀ h0] at hm
  linarith [(spectrum_bounds hp hμ (key m)).2]

lemma critical_level_real [Nontrivial A] (hp : IsStarProjection p) {c : ℝ} (h0 : 0 < c)
    (hμ : mu p = algebraMap ℝ A c) : ∃ n : ℕ, (n : ℝ) * c = 1 := by
  by_contra! hne
  have key : ∀ m : ℕ, 1 - m * c ∈ spectrum ℝ (p 0 0) := by
    intro m
    induction m with
    | zero => simpa using one_mem_spectrum hp h0 hμ
    | succ m ih =>
      by_contra hn
      have hn' : 1 - m * c - c ∉ spectrum ℝ (p 0 0) := by
        rwa [show 1 - m * c - c = 1 - (m + 1 : ℕ) * c by push_cast; ring]
      have hb := spectrum_bounds hp hμ ih
      rcases mul_eq_zero.mp (step_down hp hμ ih hn') with h | h
      · exact hne (m + 1) (by push_cast; linarith)
      · linarith [hb.2]
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
  rw [div_lt_iff₀ h0] at hm
  linarith [(spectrum_bounds hp hμ (key m)).1]

end Spectrum

end Critical

open Critical

set_option linter.unusedVariables false in
/-- If `μ(p)` is a scalar `c` with `0 < c < 1`, then `1/c` is an integer. -/
theorem critical_level {A : Type u} [CStarAlgebra A] [Nontrivial A] {p : Matrix (Fin 2) (Fin 2) A}
    (hp : IsStarProjection p) {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (hμ : mu p = algebraMap ℂ A c) :
    ∃ n : ℕ, (n : ℝ) * c = 1 := by
  refine critical_level_real hp h0 (hμ.trans ?_)
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]

namespace Critical

/-! ### Restriction to an invariant subspace -/

section Restrict

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {K : Submodule ℂ H}

/-- The entries of `p`, restricted to an invariant subspace. -/
def restrictEntries (p : Matrix (Fin 2) (Fin 2) (H →L[ℂ] H)) (hinv : ∀ i j, ∀ η ∈ K, p i j η ∈ K) :
    Matrix (Fin 2) (Fin 2) (K →L[ℂ] K) :=
  fun i j => ((p i j).comp K.subtypeL).codRestrict K fun η => hinv i j η η.2

lemma coe_restrictEntries (p : Matrix (Fin 2) (Fin 2) (H →L[ℂ] H)) (hinv : ∀ i j, ∀ η ∈ K, p i j η ∈ K)
    (i j : Fin 2) (η : K) : (restrictEntries p hinv i j η : H) = p i j η := rfl

lemma restrictEntries_isStarProjection [CompleteSpace H] [CompleteSpace K]
    {p : Matrix (Fin 2) (Fin 2) (H →L[ℂ] H)} (hp : IsStarProjection p)
    (hinv : ∀ i j, ∀ η ∈ K, p i j η ∈ K) : IsStarProjection (restrictEntries p hinv) := by
  constructor
  · refine Matrix.ext fun i j => ContinuousLinearMap.ext fun η => Subtype.ext ?_
    have h := congrArg (fun T : H →L[ℂ] H => T η) (entry_eq hp i j)
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact h
  · refine Matrix.ext fun i j => ?_
    rw [Matrix.star_apply, ContinuousLinearMap.star_eq_adjoint]
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro η ζ
    rw [Submodule.coe_inner, Submodule.coe_inner, coe_restrictEntries, coe_restrictEntries, ← star_entry hp j i,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

end Restrict

end Critical

/-- The same for a projection over `B(H)` and a nonzero closed subspace that the entries of `p` leave invariant and on
which `μ(p) = c`. -/
theorem critical_level_of_invariant {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : Matrix (Fin 2) (Fin 2) (H →L[ℂ] H)} (hp : IsStarProjection p) {c : ℝ} (h0 : 0 < c) (h1 : c < 1)
    (K : Submodule ℂ H) (hK : IsClosed (K : Set H)) (hne : K ≠ ⊥) (hinv : ∀ i j, ∀ η ∈ K, p i j η ∈ K)
    (hμ : ∀ η ∈ K, mu p η = (c : ℂ) • η) : ∃ n : ℕ, (n : ℝ) * c = 1 := by
  have : CompleteSpace K := hK.completeSpace_coe
  have : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hne
  refine critical_level (A := K →L[ℂ] K) (restrictEntries_isStarProjection hp hinv) h0 h1 ?_
  refine ContinuousLinearMap.ext fun η => Subtype.ext ?_
  rw [Algebra.algebraMap_eq_smul_one]
  exact hμ η η.2

namespace Critical

/-! ### The matrices that realise the critical levels -/

section Example

/-- The weight `√((j/n)(1 - j/n))`. -/
noncomputable def weight (n j : ℕ) : ℂ := (Real.sqrt ((j / n : ℝ) * (1 - j / n)) : ℝ)

lemma weight_mul_self {n j : ℕ} (hj : j ≤ n) : weight n j * weight n j = (j / n : ℂ) * (1 - j / n) := by
  have h1 : (j / n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity)
  have h2 : (0 : ℝ) ≤ (j / n : ℝ) * (1 - j / n) := mul_nonneg (by positivity) (by linarith)
  rw [weight, ← Complex.ofReal_mul, Real.mul_self_sqrt h2]
  push_cast
  rfl

lemma star_weight (n j : ℕ) : star (weight n j) = weight n j := Complex.conj_ofReal _

/-- The weighted shift `y e_j = √((j/n)(1 - j/n)) e_{j-1}`. -/
noncomputable def shift (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if (j : ℕ) = i + 1 then weight n j else 0

/-- The diagonal matrix with entries `(i + 1)/n`. -/
noncomputable def diagUp (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i => ((i : ℂ) + 1) / n

/-- The diagonal matrix with entries `1 - i/n`. -/
noncomputable def diagDown (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i => 1 - (i : ℂ) / n

lemma shift_apply (n : ℕ) (i j : Fin n) :
    shift n i j = if (j : ℕ) = i + 1 then weight n j else 0 := rfl

lemma star_shift_apply (n : ℕ) (i j : Fin n) :
    star (shift n) i j = if (i : ℕ) = j + 1 then weight n i else 0 := by
  rw [Matrix.star_apply, shift_apply, apply_ite star, star_weight, star_zero]

lemma shift_mul_star (n : ℕ) (hn : n ≠ 0) :
    shift n * star (shift n) = diagUp n - diagUp n * diagUp n := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  ext i k
  rw [Matrix.mul_apply, diagUp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub]
  simp only [star_shift_apply, shift_apply]
  by_cases hik : i = k
  · subst hik
    rw [Matrix.diagonal_apply_eq]
    by_cases hi : (i : ℕ) + 1 < n
    · rw [Finset.sum_eq_single (⟨i + 1, hi⟩ : Fin n)]
      · simp only [ite_true]
        rw [weight_mul_self hi.le]; push_cast; ring
      · intro b _ hb
        rw [ite_eq_right (fun h => hb (Fin.ext h)), zero_mul]
      · simp
    · have hi' : (i : ℕ) + 1 = n := by omega
      rw [Finset.sum_eq_zero]
      · have : (i : ℂ) + 1 = n := by exact_mod_cast hi'
        rw [this, div_self hn']; ring
      · intro b _
        rw [ite_eq_right (by omega), zero_mul]
  · rw [Matrix.diagonal_apply_ne _ hik]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : (b : ℕ) = i + 1
    · rw [ite_eq_right (c := (b : ℕ) = k + 1) (fun h => hik (Fin.ext (by omega))), mul_zero]
    · rw [ite_eq_right hb, zero_mul]

lemma star_mul_shift (n : ℕ) :
    star (shift n) * shift n = diagDown n - diagDown n * diagDown n := by
  ext i k
  rw [Matrix.mul_apply, diagDown, Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub]
  simp only [star_shift_apply, shift_apply]
  by_cases hik : i = k
  · subst hik
    rw [Matrix.diagonal_apply_eq]
    by_cases hi : (i : ℕ) = 0
    · rw [Finset.sum_eq_zero]
      · simp [hi]
      · intro b _
        rw [ite_eq_right (by omega), zero_mul]
    · rw [Finset.sum_eq_single (⟨i - 1, by omega⟩ : Fin n)]
      · have : (i : ℕ) = (i : ℕ) - 1 + 1 := by omega
        rw [ite_eq_left this, weight_mul_self i.2.le]; ring
      · intro b _ hb
        rw [ite_eq_right (fun h => hb (Fin.ext (by simp; omega))), zero_mul]
      · simp
  · rw [Matrix.diagonal_apply_ne _ hik]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : (i : ℕ) = b + 1
    · rw [ite_eq_right (c := (k : ℕ) = b + 1) (fun h => hik (Fin.ext (by omega))), mul_zero]
    · rw [ite_eq_right hb, zero_mul]

lemma diag_mul_shift (n : ℕ) : diagUp n * shift n + shift n * diagDown n = shift n := by
  ext i j
  rw [Matrix.add_apply, diagUp, diagDown, Matrix.diagonal_mul, Matrix.mul_diagonal, shift_apply]
  by_cases h : (j : ℕ) = i + 1
  · have h' : (j : ℂ) = i + 1 := by exact_mod_cast h
    rw [ite_eq_left h, h']; ring
  · rw [ite_eq_right h]; ring

lemma star_diagUp (n : ℕ) : star (diagUp n) = diagUp n := by
  rw [diagUp, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1; ext i; simp

lemma star_diagDown (n : ℕ) : star (diagDown n) = diagDown n := by
  rw [diagDown, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1; ext i; simp

end Example

end Critical

/-- For `n ≥ 2` there is a projection over the `n × n` matrices with `μ(p) = 1/n`. -/
theorem exists_critical (n : ℕ) (hn : 2 ≤ n) :
    ∃ p : Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) ℂ),
      IsStarProjection p ∧ mu p = algebraMap ℂ _ ((n : ℂ)⁻¹) := by
  refine ⟨!![diagUp n, shift n; star (shift n), diagDown n], ⟨?_, ?_⟩, ?_⟩
  · have h1 := shift_mul_star n (by omega)
    have h2 := star_mul_shift n
    have h3 := diag_mul_shift n
    have h4 := congrArg star h3
    rw [star_add, star_mul, star_mul, star_diagUp, star_diagDown] at h4
    rw [IsIdempotentElem, Matrix.mul_fin_two, h1, h2, h3, h4]
    congr 1
    simp
  · refine Matrix.ext fun i j => ?_
    rw [Matrix.star_apply]
    fin_cases i <;> fin_cases j <;> simp [star_diagUp, star_diagDown]
  · ext i j
    simp only [mu, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, diagUp, diagDown,
      Matrix.sub_apply, Matrix.add_apply, Matrix.algebraMap_matrix_apply, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · simp [h]; ring
    · simp [h]

end SoftSphere
