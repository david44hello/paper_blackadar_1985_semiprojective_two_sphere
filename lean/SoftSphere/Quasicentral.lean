-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Defs
import Mathlib

@[expose] public section

/-!
# Quasicentral elements of an ideal

The kernel of a `*`-homomorphism has local units, given by the continuous functional calculus. An average of `n` local
units, each chosen after the previous ones, almost commutes with finitely many given elements: the commutators
of the partial sums are almost orthogonal, so their norms grow like `√n`.
-/

namespace SoftSphere

universe u

/-- The cut-off function of the local units. -/
lemma exists_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, Continuous g ∧ g 0 = 0 ∧ (∀ t, 0 ≤ g t) ∧ (∀ t, g t ≤ 1) ∧
      ∀ t, 0 ≤ t → (1 - g t) * t * (1 - g t) ≤ ε := by
  refine ⟨fun t => min 1 (max t 0 / ε), by fun_prop, by simp, fun t => by positivity,
    fun t => min_le_left _ _, fun t ht => ?_⟩
  simp only [max_eq_left ht]
  rcases le_total ε t with h | h
  · rw [min_eq_left ((one_le_div hε).2 h)]
    simpa using hε.le
  · have h1 : t / ε ≤ 1 := (div_le_one hε).2 h
    have h0 : 0 ≤ t / ε := by positivity
    rw [min_eq_right h1]
    have h2 : (1 - t / ε) * (1 - t / ε) ≤ 1 := by nlinarith
    calc (1 - t / ε) * t * (1 - t / ε) = ((1 - t / ε) * (1 - t / ε)) * t := by ring
      _ ≤ 1 * t := by gcongr
      _ ≤ ε := by simpa using h

section LocalUnit

variable {C Q : Type u} [CStarAlgebra C] [CStarAlgebra Q]

/-- One positive element `b` of the kernel has a positive contraction `e` of the kernel with `(1 - e) b (1 - e)`
small. -/
lemma exists_unit_of_nonneg [PartialOrder C] [StarOrderedRing C] (π : C →⋆ₐ[ℂ] Q) {b : C} (hb : 0 ≤ b)
    (hπ : π b = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : C, IsSelfAdjoint e ∧ ‖2 • e - 1‖ ≤ 1 ∧ π e = 0 ∧ ‖(1 - e) * b * (1 - e)‖ ≤ ε := by
  obtain ⟨g, hg, hg0, hgn, hg1, hgb⟩ := exists_cutoff hε
  have hbs : IsSelfAdjoint b := .of_nonneg hb
  have hsub : 1 - cfc g b = cfc (fun t => 1 - g t) b := by
    rw [cfc_sub (fun _ => (1 : ℝ)) g b, cfc_const_one ℝ b]
  refine ⟨cfc g b, cfc_predicate g b, ?_, ?_, ?_⟩
  · have h : 2 • cfc g b - 1 = cfc (fun t => 2 * g t - 1) b := by
      rw [cfc_sub (fun t => 2 * g t) (fun _ => (1 : ℝ)) b, cfc_const_one ℝ b, cfc_const_mul (2 : ℝ) g b,
        two_smul, two_smul]
    rw [h]
    refine norm_cfc_le zero_le_one fun t _ => ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hgn t, hg1 t]
  · have hc : Continuous π := AddMonoidHomClass.continuous_of_bound π 1 fun x => by
      simpa using NonUnitalStarAlgHom.norm_apply_le π x
    rw [StarAlgHomClass.map_cfc (S := ℂ) π g b hg.continuousOn hc hbs (hbs.map π), hπ, cfc_apply_zero, hg0,
      map_zero]
  · have h : (1 - cfc g b) * b * (1 - cfc g b) = cfc (fun t => (1 - g t) * t * (1 - g t)) b := by
      rw [hsub, cfc_mul (fun t => (1 - g t) * t) (fun t => 1 - g t) b, cfc_mul (fun t => 1 - g t) (fun t => t) b,
        cfc_id' ℝ b]
    rw [h]
    refine norm_cfc_le hε.le fun t ht => ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hb ht
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact hgb t ht0
    · have := hg1 t
      have h1 : 0 ≤ 1 - g t := by linarith
      positivity

/-- Local units: finitely many elements of the kernel of a `*`-homomorphism have a common almost unit, which is a
positive contraction of the kernel. -/
lemma exists_local_unit (π : C →⋆ₐ[ℂ] Q) {κ : Type*} [Fintype κ] (x : κ → C) (hx : ∀ j, π (x j) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : C, IsSelfAdjoint e ∧ ‖2 • e - 1‖ ≤ 1 ∧ π e = 0 ∧ ∀ j, ‖(1 - e) * x j‖ ≤ ε := by
  let := CStarAlgebra.spectralOrder C
  have := CStarAlgebra.spectralOrderedRing C
  obtain ⟨e, hes, he1, hπe, he⟩ := exists_unit_of_nonneg π (b := ∑ j, x j * star (x j))
    (Finset.sum_nonneg fun j _ => mul_star_self_nonneg (x j)) (by simp [hx]) (pow_pos hε 2)
  refine ⟨e, hes, he1, hπe, fun j => ?_⟩
  have h1 : IsSelfAdjoint (1 - e) := (IsSelfAdjoint.one C).sub hes
  have hle : x j * star (x j) ≤ ∑ j, x j * star (x j) :=
    Finset.single_le_sum (f := fun j => x j * star (x j)) (fun j _ => mul_star_self_nonneg (x j))
      (Finset.mem_univ j)
  have h2 : ((1 - e) * x j) * star ((1 - e) * x j) = (1 - e) * (x j * star (x j)) * (1 - e) := by
    rw [star_mul, h1.star_eq]; noncomm_ring
  have h3 : ‖(1 - e) * x j‖ ^ 2 ≤ ε ^ 2 := by
    rw [pow_two, ← CStarRing.norm_self_mul_star, h2]
    refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg (h1.conjugate_le_conjugate hle) ?_).trans he
    rw [← h2]
    exact mul_star_self_nonneg _
  exact le_of_sq_le_sq h3 hε.le

end LocalUnit

section Step

variable {C : Type u} [CStarAlgebra C]

lemma norm_le_one_of_two_smul_sub_one {e : C} (he : ‖2 • e - 1‖ ≤ 1) : ‖e‖ ≤ 1 := by
  have h1 : ‖(1 : C)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial C with h | h
    · simp [Subsingleton.elim (1 : C) 0]
    · exact CStarRing.norm_one.le
  have h2 : ‖(2 : ℝ) • e‖ ≤ 1 + 1 := by
    have : (2 : ℝ) • e = (2 • e - 1) + 1 := by rw [two_smul, two_smul]; abel
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add he h1)
  rw [norm_smul, Real.norm_two] at h2
  linarith

/-- Two almost orthogonal elements: the square of the norm is almost additive. -/
lemma norm_add_sq_le (y d : C) : ‖y + d‖ ^ 2 ≤ ‖y‖ ^ 2 + ‖d‖ ^ 2 + 2 * ‖star d * y‖ := by
  have h : star (y + d) * (y + d) = star y * y + star d * d + (star d * y + star (star d * y)) := by
    simp only [star_add, star_mul, star_star]; noncomm_ring
  calc ‖y + d‖ ^ 2 = ‖star (y + d) * (y + d)‖ := by rw [CStarRing.norm_star_mul_self, pow_two]
    _ ≤ ‖star y * y‖ + ‖star d * d‖ + (‖star d * y‖ + ‖star (star d * y)‖) := by
        rw [h]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ = _ := by rw [CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self, norm_star]; ring

/-- The commutator with a contraction. -/
lemma norm_commutator_sq_le {e : C} (he : ‖e‖ ≤ 1) (c : C) : ‖e * c - c * e‖ ^ 2 ≤ 4 * ‖c‖ ^ 2 := by
  have h : ‖e * c - c * e‖ ≤ 2 * ‖c‖ := by
    calc ‖e * c - c * e‖ ≤ ‖e‖ * ‖c‖ + ‖c‖ * ‖e‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ 1 * ‖c‖ + ‖c‖ * 1 := by gcongr
      _ = 2 * ‖c‖ := by ring
  calc ‖e * c - c * e‖ ^ 2 ≤ (2 * ‖c‖) ^ 2 := by gcongr
    _ = 4 * ‖c‖ ^ 2 := by ring

/-- If `e` is almost a unit for `y` and `c* y`, then `[e, c]* y` is small. -/
lemma norm_star_commutator_mul_le {e : C} (hes : IsSelfAdjoint e) (c y : C) :
    ‖star (e * c - c * e) * y‖ ≤ ‖c‖ * ‖(1 - e) * y‖ + ‖(1 - e) * (star c * y)‖ := by
  have h : star (e * c - c * e) * y = (1 - e) * (star c * y) - star c * ((1 - e) * y) := by
    simp only [star_sub, star_mul, hes.star_eq]; noncomm_ring
  rw [h, add_comm]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  simpa using norm_mul_le (star c) ((1 - e) * y)

end Step

section Sum

variable {C Q : Type u} [CStarAlgebra C] [CStarAlgebra Q]

/-- The partial sums of the local units. -/
lemma exists_sum (π : C →⋆ₐ[ℂ] Q) {ι : Type*} [Fintype ι] (c : ι → C) {z : C} (hz : π z = 0) {η : ℝ}
    (hη : 0 < η) (n : ℕ) :
    ∃ s : C, IsSelfAdjoint s ∧ ‖2 • s - n • (1 : C)‖ ≤ n ∧ π s = 0 ∧
      (∀ i, ‖s * c i - c i * s‖ ^ 2 ≤ n * (4 * ‖c i‖ ^ 2 + 1)) ∧ ‖(n • (1 : C) - s) * z‖ ≤ n * η := by
  induction n with
  | zero => exact ⟨0, .zero C, by simp, map_zero π, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, hs1, hπs, hsc, hsz⟩ := ih
    set y : ι → C := fun i => s * c i - c i * s with hy
    have hπy : ∀ i, π (y i) = 0 := fun i => by simp [hy, hπs]
    set K : ℝ := ∑ i, ‖c i‖ with hK
    have hK0 : 0 ≤ K := by positivity
    have hcK : ∀ i, ‖c i‖ ≤ K := fun i =>
      Finset.single_le_sum (f := fun i => ‖c i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
    set ε : ℝ := min η (1 / (2 * (K + 1))) with hεd
    have hε : 0 < ε := by positivity
    have hε2 : 2 * ((K + 1) * ε) ≤ 1 := by
      have : ε ≤ 1 / (2 * (K + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    obtain ⟨e, hes, he1, hπe, he⟩ := exists_local_unit π
      (fun o : Option (ι ⊕ ι) => o.elim z (Sum.elim y fun i => star (c i) * y i))
      (by rintro (_ | i | i) <;> simp [hz, hπy]) hε
    have hez : ‖(1 - e) * z‖ ≤ ε := he none
    have hey : ∀ i, ‖(1 - e) * y i‖ ≤ ε := fun i => he (some (.inl i))
    have hecy : ∀ i, ‖(1 - e) * (star (c i) * y i)‖ ≤ ε := fun i => he (some (.inr i))
    refine ⟨s + e, hs.add hes, ?_, by simp [hπs, hπe], fun i => ?_, ?_⟩
    · have h : 2 • (s + e) - (n + 1) • (1 : C) = (2 • s - n • (1 : C)) + (2 • e - 1) := by
        rw [smul_add, add_smul, one_smul]; abel
      rw [h]
      push_cast
      exact (norm_add_le _ _).trans (add_le_add hs1 he1)
    · have h : (s + e) * c i - c i * (s + e) = y i + (e * c i - c i * e) := by
        simp only [hy]; noncomm_ring
      have h1 := norm_commutator_sq_le (norm_le_one_of_two_smul_sub_one he1) (c i)
      have h2 : ‖star (e * c i - c i * e) * y i‖ ≤ (K + 1) * ε := by
        refine (norm_star_commutator_mul_le hes (c i) (y i)).trans ?_
        have := mul_le_mul (hcK i) (hey i) (norm_nonneg _) hK0
        linarith [hecy i]
      have h3 := norm_add_sq_le (y i) (e * c i - c i * e)
      rw [h]
      push_cast
      linarith [hsc i]
    · have h : ((n + 1) • (1 : C) - (s + e)) * z = (n • (1 : C) - s) * z + (1 - e) * z := by
        rw [add_smul, one_smul]; noncomm_ring
      rw [h]
      push_cast
      have : ε ≤ η := min_le_left _ _
      linarith [norm_add_le ((n • (1 : C) - s) * z) ((1 - e) * z)]

end Sum

/-- The kernel of a `*`-homomorphism contains a positive contraction `e` that almost commutes with finitely many given
elements and is almost a unit for a given element of the kernel. The bound `‖2e - 1‖ ≤ 1` says `0 ≤ e ≤ 1`. -/
theorem exists_quasicentral {C Q : Type u} [CStarAlgebra C] [CStarAlgebra Q] (π : C →⋆ₐ[ℂ] Q) {ι : Type}
    [Finite ι] (c : ι → C) {z : C} (hz : π z = 0) {η : ℝ} (hη : 0 < η) :
    ∃ e : C, IsSelfAdjoint e ∧ ‖2 • e - 1‖ ≤ 1 ∧ π e = 0 ∧ (∀ i, ‖e * c i - c i * e‖ ≤ η) ∧ ‖(1 - e) * z‖ ≤ η := by
  have := Fintype.ofFinite ι
  set M : ℝ := ∑ i, (4 * ‖c i‖ ^ 2 + 1) with hM
  have hcM : ∀ i, 4 * ‖c i‖ ^ 2 + 1 ≤ M := fun i =>
    Finset.single_le_sum (f := fun i => 4 * ‖c i‖ ^ 2 + 1) (fun i _ => by positivity) (Finset.mem_univ i)
  obtain ⟨m, hm⟩ := exists_nat_ge (M / η ^ 2)
  obtain ⟨n, hn, hnM⟩ : ∃ n : ℕ, 0 < (n : ℝ) ∧ M ≤ n * η ^ 2 := by
    refine ⟨m + 1, by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)] at hm
    push_cast
    nlinarith [sq_nonneg η]
  obtain ⟨s, hs, hs1, hπs, hsc, hsz⟩ := exists_sum π c hz hη n
  have hn' : (n : ℝ) ≠ 0 := hn.ne'
  have hone : (n : ℝ)⁻¹ • (n • (1 : C)) = 1 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ n (1 : C), smul_smul, inv_mul_cancel₀ hn', one_smul]
  have hnorm : ∀ x : C, ∀ b : ℝ, ‖x‖ ≤ n * b → ‖(n : ℝ)⁻¹ • x‖ ≤ b := fun x b hx => by
    rw [norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ hn]
    exact hx
  refine ⟨(n : ℝ)⁻¹ • s, IsSelfAdjoint.smul (.all _) hs, ?_, ?_, fun i => ?_, ?_⟩
  · have h : 2 • ((n : ℝ)⁻¹ • s) - 1 = (n : ℝ)⁻¹ • (2 • s - n • (1 : C)) := by
      rw [smul_sub, hone, smul_comm]
    rw [h]
    exact hnorm _ _ (by simpa using hs1)
  · have h : (n : ℝ)⁻¹ • s = ((n : ℂ)⁻¹) • s := by
      rw [← Complex.coe_smul]; push_cast; rfl
    rw [h, map_smul, hπs, smul_zero]
  · have h : ((n : ℝ)⁻¹ • s) * c i - c i * ((n : ℝ)⁻¹ • s) = (n : ℝ)⁻¹ • (s * c i - c i * s) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_sub]
    rw [h]
    refine hnorm _ _ (le_of_sq_le_sq ?_ (by positivity))
    calc ‖s * c i - c i * s‖ ^ 2 ≤ n * (4 * ‖c i‖ ^ 2 + 1) := hsc i
      _ ≤ n * (n * η ^ 2) := by gcongr; exact (hcM i).trans hnM
      _ = (n * η) ^ 2 := by ring
  · have h : (1 - (n : ℝ)⁻¹ • s) * z = (n : ℝ)⁻¹ • ((n • (1 : C) - s) * z) := by
      rw [← smul_mul_assoc, smul_sub, hone]
    rw [h]
    exact hnorm _ _ hsz

end SoftSphere
