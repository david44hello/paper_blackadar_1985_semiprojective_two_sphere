-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Defs
import Mathlib

@[expose] public section

/-!
# Lifts without increase of norm, and ranges of `*`-homomorphisms
-/

namespace SoftSphere

universe u v

/-- The real spectrum of a self-adjoint element lies in the interval of radius its norm. -/
lemma abs_le_norm_of_mem_spectrum {A : Type u} [CStarAlgebra A] {a : A} (ha : IsSelfAdjoint a) {t : ℝ}
    (ht : t ∈ spectrum ℝ a) : |t| ≤ ‖a‖ := by
  have key := norm_apply_le_norm_cfc (fun s : ℝ => s) a ht
  rwa [cfc_id' ℝ a, Real.norm_eq_abs] at key

/-- The spectrum of `b* b` is contained in `[0, ‖b‖²]`, in terms of square roots. -/
lemma sqrt_le_norm_of_mem_spectrum {B : Type v} [CStarAlgebra B] {b : B} {t : ℝ}
    (ht : t ∈ spectrum ℝ (star b * b)) : √t ≤ ‖b‖ := by
  have hle := abs_le_norm_of_mem_spectrum (IsSelfAdjoint.star_mul_self b) ht
  rw [CStarRing.norm_star_mul_self, ← sq] at hle
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg b, (le_abs_self t).trans hle⟩

/-- The function `t ↦ r / max r √t`, which cuts `a* a` down to norm at most `r²`. -/
noncomputable def cutoff (r t : ℝ) : ℝ := r / max r √t

lemma cutoff_continuous {r : ℝ} (hr : 0 < r) : Continuous (cutoff r) := by
  unfold cutoff
  exact continuous_const.div (continuous_const.max Real.continuous_sqrt)
    fun t => (hr.trans_le (le_max_left _ _)).ne'

lemma cutoff_eq_one {r t : ℝ} (hr : 0 < r) (ht : √t ≤ r) : cutoff r t = 1 := by
  rw [cutoff, max_eq_left ht, div_self hr.ne']

lemma cutoff_mul_sq_le {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) : ‖cutoff r t * t * cutoff r t‖ ≤ r * r := by
  have hmax : 0 < max r √t := hr.trans_le (le_max_left _ _)
  have hcut : 0 ≤ cutoff r t := by unfold cutoff; positivity
  have hroot : cutoff r t * √t ≤ r := by
    rw [cutoff, div_mul_eq_mul_div, div_le_iff₀ hmax]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
  have heq : cutoff r t * t * cutoff r t = (cutoff r t * √t) * (cutoff r t * √t) := by
    nth_rewrite 2 [← Real.mul_self_sqrt ht]
    ring
  rw [heq, Real.norm_of_nonneg (by positivity)]
  exact mul_self_le_mul_self (by positivity) hroot

/-- `‖a g(a* a)‖ ≤ r` for the cut-off function `g` at level `r`. -/
lemma norm_mul_cutoff_le {A : Type u} [CStarAlgebra A] {r : ℝ} (hr : 0 < r) (a : A) :
    ‖a * cfc (cutoff r) (star a * a)‖ ≤ r := by
  have hcont := cutoff_continuous hr
  have hsa : IsSelfAdjoint (star a * a) := IsSelfAdjoint.star_mul_self a
  have hstar : star (cfc (cutoff r) (star a * a)) = cfc (cutoff r) (star a * a) :=
    (cfc_predicate (cutoff r) (star a * a) : IsSelfAdjoint _)
  have hprod : star (a * cfc (cutoff r) (star a * a)) * (a * cfc (cutoff r) (star a * a))
      = cfc (fun t => cutoff r t * t * cutoff r t) (star a * a) := by
    rw [cfc_mul (fun t => cutoff r t * t) (cutoff r) (star a * a) (by fun_prop) (by fun_prop),
      cfc_mul (cutoff r) (fun t => t) (star a * a) (by fun_prop) (by fun_prop), cfc_id' ℝ (star a * a),
      star_mul, hstar]
    simp only [mul_assoc]
  refine (mul_self_le_mul_self_iff (norm_nonneg _) hr.le).mpr ?_
  rw [← CStarRing.norm_star_mul_self, hprod]
  refine norm_cfc_le (by positivity) fun t ht => cutoff_mul_sq_le hr ?_
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  exact spectrum_nonneg_of_nonneg (star_mul_self_nonneg a) ht

/-- An element of the range of a `*`-homomorphism has a preimage of norm at most its own norm. -/
theorem exists_preimage_norm_le {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B] (φ : A →⋆ₐ[ℂ] B) (a : A) :
    ∃ a' : A, φ a' = φ a ∧ ‖a'‖ ≤ ‖φ a‖ := by
  rcases (norm_nonneg (φ a)).eq_or_lt with hzero | hr
  · exact ⟨0, by rw [map_zero, norm_eq_zero.mp hzero.symm], by simp⟩
  refine ⟨a * cfc (cutoff ‖φ a‖) (star a * a), ?_, norm_mul_cutoff_le hr a⟩
  have hφ : Continuous φ :=
    AddMonoidHomClass.continuous_of_bound φ 1 fun b => by simpa using NonUnitalStarAlgHom.norm_apply_le φ b
  have hcont := cutoff_continuous hr
  have hsa : IsSelfAdjoint (star a * a) := IsSelfAdjoint.star_mul_self a
  have himage : φ (star a * a) = star (φ a) * φ a := by rw [map_mul, map_star]
  have hone : cfc (cutoff ‖φ a‖) (star (φ a) * φ a) = 1 := by
    rw [cfc_congr (g := fun _ => (1 : ℝ)) fun t ht => cutoff_eq_one hr (sqrt_le_norm_of_mem_spectrum ht)]
    exact cfc_const_one ℝ _ (IsSelfAdjoint.star_mul_self _)
  rw [map_mul, φ.map_cfc (cutoff ‖φ a‖) (star a * a) hcont.continuousOn hφ hsa (hsa.map φ), himage, hone, mul_one]

/-- The same for self-adjoint elements. -/
theorem exists_selfAdjoint_preimage_norm_le {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) {a : A} (ha : IsSelfAdjoint (φ a)) :
    ∃ a' : A, IsSelfAdjoint a' ∧ φ a' = φ a ∧ ‖a'‖ ≤ ‖φ a‖ := by
  obtain ⟨b, hb, hnorm⟩ := exists_preimage_norm_le φ a
  refine ⟨(2⁻¹ : ℂ) • (b + star b), ?_, ?_, ?_⟩
  · rw [isSelfAdjoint_iff, star_smul, star_add, star_star, add_comm]
    simp
  · rw [map_smul, map_add, map_star, hb, ha.star_eq, ← two_smul ℂ (φ a), smul_smul]
    simp
  · refine le_trans ?_ hnorm
    calc ‖(2⁻¹ : ℂ) • (b + star b)‖ ≤ 2⁻¹ * (‖b‖ + ‖star b‖) := by
          rw [norm_smul]
          simpa using norm_add_le b (star b)
      _ = ‖b‖ := by rw [norm_star]; ring

/-- A `*`-homomorphism with dense range is surjective. -/
theorem surjective_of_denseRange {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B] (φ : A →⋆ₐ[ℂ] B)
    (hφ : DenseRange φ) : Function.Surjective φ := by
  let ψ : NormedAddGroupHom A B :=
    (φ : A →+ B).mkNormedAddGroupHom 1 fun a => by simpa using NonUnitalStarAlgHom.norm_apply_le φ a
  have hlift : ψ.SurjectiveOnWith ψ.range 1 := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨b, hb, hnorm⟩ := exists_preimage_norm_le φ a
    exact ⟨b, hb, hnorm.trans_eq (one_mul _).symm⟩
  intro b
  have hmem : b ∈ ψ.range.topologicalClosure := by
    have hset : (ψ.range : Set B) = Set.range φ := rfl
    rw [← SetLike.mem_coe, AddSubgroup.topologicalClosure_coe, hset]
    exact hφ b
  obtain ⟨a, ha, -⟩ := controlled_closure_of_complete one_pos one_pos hlift b hmem
  exact ⟨a, ha⟩

end SoftSphere
