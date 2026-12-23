-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Defs
import Mathlib

@[expose] public section

/-!
# `C(S²)` is the soft sphere at level zero
-/

namespace SoftSphere

/-! ### The relations -/

theorem twoSphere_sq_sum (x : TwoSphere) : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
  have hx := EuclideanSpace.real_norm_sq_eq x.1
  rw [norm_eq_of_mem_sphere x, Fin.sum_univ_three] at hx
  linarith

theorem twoSphere_sq_sum_complex (x : TwoSphere) :
    (x.1 0 : ℂ) ^ 2 + (x.1 1 : ℂ) ^ 2 + (x.1 2 : ℂ) ^ 2 = 1 := by
  have hx := congrArg Complex.ofReal (twoSphere_sq_sum x)
  simpa only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] using hx

theorem bott_zero_zero_apply (x : TwoSphere) : bott 0 0 x = (1 + (x.1 0 : ℂ)) / 2 := rfl

theorem bott_zero_one_apply (x : TwoSphere) :
    bott 0 1 x = ((x.1 1 : ℂ) + (x.1 2 : ℂ) * Complex.I) / 2 := rfl

theorem bott_one_zero_apply (x : TwoSphere) :
    bott 1 0 x = ((x.1 1 : ℂ) - (x.1 2 : ℂ) * Complex.I) / 2 := rfl

theorem bott_one_one_apply (x : TwoSphere) : bott 1 1 x = (1 - (x.1 0 : ℂ)) / 2 := rfl

theorem star_bott_zero_one : star (bott 0 1) = bott 1 0 := by
  ext x
  simp [bott_zero_one_apply, bott_one_zero_apply, sub_eq_add_neg]

theorem star_bott_zero_zero : star (bott 0 0) = bott 0 0 := by
  ext x
  simp [bott_zero_zero_apply]

theorem bott_one_one : bott 1 1 = 1 - bott 0 0 := by
  ext x
  simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, bott_zero_zero_apply,
    bott_one_one_apply]
  ring

theorem mu_bott : mu bott = 0 := by
  rw [mu, bott_one_one]
  abel

theorem isStarProjection_bott : IsStarProjection bott := by
  refine ⟨?_, ?_⟩
  · ext i j x
    have hx := twoSphere_sq_sum_complex x
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        ContinuousMap.add_apply, ContinuousMap.mul_apply, bott_zero_zero_apply,
        bott_zero_one_apply, bott_one_zero_apply, bott_one_one_apply]
    · linear_combination hx / 4 - (x.1 2 : ℂ) ^ 2 / 4 * Complex.I_sq
    · ring
    · ring
    · linear_combination hx / 4 - (x.1 2 : ℂ) ^ 2 / 4 * Complex.I_sq
  · ext1 i j
    fin_cases i <;> fin_cases j
    · exact star_bott_zero_zero
    · change star (bott 1 0) = bott 0 1
      rw [← star_bott_zero_one, star_star]
    · exact star_bott_zero_one
    · change star (bott 1 1) = bott 1 1
      rw [bott_one_one, star_sub, star_one, star_bott_zero_zero]

/-! ### The entries generate `C(S²)` -/

theorem twoSphere_ext_of_bott {x y : TwoSphere} (h₀ : bott 0 0 x = bott 0 0 y)
    (h₁ : bott 0 1 x = bott 0 1 y) : x = y := by
  rw [bott_zero_zero_apply, bott_zero_zero_apply] at h₀
  rw [bott_zero_one_apply, bott_zero_one_apply] at h₁
  have hre₀ := congrArg Complex.re h₀
  have hre₁ := congrArg Complex.re h₁
  have him₁ := congrArg Complex.im h₁
  simp at hre₀ hre₁ him₁
  ext i
  fin_cases i <;> assumption

theorem dense_adjoin_bott :
    Dense (StarAlgebra.adjoin ℂ (Set.range fun ij : Fin 2 × Fin 2 => bott ij.1 ij.2) :
      Set C(TwoSphere, ℂ)) := by
  have hmem : ∀ i j, bott i j ∈
      StarAlgebra.adjoin ℂ (Set.range fun ij : Fin 2 × Fin 2 => bott ij.1 ij.2) :=
    fun i j => StarAlgebra.subset_adjoin ℂ _ ⟨(i, j), rfl⟩
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (StarAlgebra.adjoin ℂ (Set.range fun ij : Fin 2 × Fin 2 => bott ij.1 ij.2)) (by
      intro x y hxy
      by_contra! hne
      exact hxy (twoSphere_ext_of_bott (hne _ ⟨bott 0 0, hmem 0 0, rfl⟩)
        (hne _ ⟨bott 0 1, hmem 0 1, rfl⟩)))
  rw [dense_iff_closure_eq, ← StarSubalgebra.topologicalClosure_coe, htop]
  rfl

/-! ### The universal property -/

/-- The point `x` with `(1 + x₀)/2 = re s` and `(x₁ + i x₂)/2 = w`. It lies on the sphere under the conditions of `spherePoint_mem`. -/
noncomputable def spherePoint (s w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * s.re - 1, 2 * w.re, 2 * w.im]

theorem continuous_spherePoint {X : Type*} [TopologicalSpace X] {s w : X → ℂ}
    (hs : Continuous s) (hw : Continuous w) : Continuous fun x => spherePoint (s x) (w x) := by
  unfold spherePoint
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (continuous_const.mul (Complex.continuous_re.comp hs)).sub continuous_const
  · exact continuous_const.mul (Complex.continuous_re.comp hw)
  · exact continuous_const.mul (Complex.continuous_im.comp hw)

theorem spherePoint_mem {s w : ℂ} (hs : star s = s) (hw : star w * w = s - s * s) :
    spherePoint s w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have him : s.im = 0 := Complex.conj_eq_iff_im.mp hs
  have hre := congrArg Complex.re hw
  simp [him] at hre
  have hsq : ‖spherePoint s w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [spherePoint]
    linarith
  rw [mem_sphere_zero_iff_norm]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq

/-- The universal property over a commutative algebra, by Gelfand duality. -/
theorem exists_starAlgHom_of_comm {E : Type*} [CommCStarAlgebra E] {a b : E}
    (ha : star a = a) (hb : star b * b = a - a * a) :
    ∃ φ : C(TwoSphere, ℂ) →⋆ₐ[ℂ] E, φ (bott 0 0) = a ∧ φ (bott 0 1) = b := by
  let G := gelfandStarTransform E
  have hmem : ∀ χ, spherePoint (G a χ) (G b χ) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun χ => by
    refine spherePoint_mem ?_ ?_
    · rw [← ContinuousMap.star_apply, ← map_star, ha]
    · rw [← ContinuousMap.star_apply, ← map_star, ← ContinuousMap.mul_apply, ← map_mul, hb,
        map_sub, map_mul]
      rfl
  let pt : C(WeakDual.characterSpace ℂ E, TwoSphere) :=
    ⟨fun χ => ⟨spherePoint (G a χ) (G b χ), hmem χ⟩,
      (continuous_spherePoint (G a).continuous (G b).continuous).subtype_mk _⟩
  have him : ∀ χ, ((G a χ).re : ℂ) = G a χ := fun χ => by
    refine Complex.conj_eq_iff_re.mp ?_
    change star (G a χ) = G a χ
    rw [← ContinuousMap.star_apply, ← map_star, ha]
  refine ⟨G.symm.toStarAlgHom.comp (pt.compStarAlgHom' ℂ ℂ), ?_, ?_⟩
  · change G.symm ((bott 0 0).comp pt) = a
    rw [StarAlgEquiv.symm_apply_eq]
    ext χ
    rw [ContinuousMap.comp_apply, bott_zero_zero_apply]
    change (1 + ((2 * (G a χ).re - 1 : ℝ) : ℂ)) / 2 = G a χ
    push_cast
    rw [him]
    ring
  · change G.symm ((bott 0 1).comp pt) = b
    rw [StarAlgEquiv.symm_apply_eq]
    ext χ
    rw [ContinuousMap.comp_apply, bott_zero_one_apply]
    change (((2 * (G b χ).re : ℝ) : ℂ) + ((2 * (G b χ).im : ℝ) : ℂ) * Complex.I) / 2 = G b χ
    push_cast
    linear_combination Complex.re_add_im (G b χ)

open scoped IsMulCommutative in
/-- The universal property for a pair `a, b` that generates a commutative star subalgebra. -/
theorem exists_starAlgHom_of_commute {D : Type*} [CStarAlgebra D] {a b : D}
    (ha : star a = a) (hab : Commute a b) (hb : star b * b = a - a * a)
    (hb' : b * star b = a - a * a) :
    ∃ φ : C(TwoSphere, ℂ) →⋆ₐ[ℂ] D, φ (bott 0 0) = a ∧ φ (bott 0 1) = b := by
  have hab' : Commute a (star b) := by simpa [ha] using hab.star_star
  have hcomm : IsMulCommutative (StarAlgebra.adjoin ℂ ({a, b} : Set D)) := by
    refine StarAlgebra.isMulCommutative_adjoin ℂ ?_ ?_ ?_
    · rintro x (rfl | rfl)
      · exact ⟨by rw [ha]⟩
      · exact ⟨hb.trans hb'.symm⟩
    · rintro x (rfl | rfl) y (rfl | rfl) hxy
      · exact Commute.refl _
      · exact hab
      · exact hab.symm
      · exact Commute.refl _
    · rintro x (rfl | rfl) y (rfl | rfl) hxy
      · exact (hxy rfl).elim
      · exact hab'
      · rw [ha]
        exact hab.symm
      · exact (hxy rfl).elim
  let E := (StarAlgebra.adjoin ℂ ({a, b} : Set D)).topologicalClosure
  have : IsClosed (E : Set D) := StarSubalgebra.isClosed_topologicalClosure _
  have haE : a ∈ E := StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ (Set.mem_insert _ _))
  have hbE : b ∈ E := StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ rfl))
  obtain ⟨φ, hφa, hφb⟩ := exists_starAlgHom_of_comm (E := E) (a := ⟨a, haE⟩) (b := ⟨b, hbE⟩)
    (Subtype.ext ha) (Subtype.ext hb)
  exact ⟨E.subtype.comp φ, congrArg Subtype.val hφa, congrArg Subtype.val hφb⟩

theorem exists_starAlgHom_of_isStarProjection {D : Type*} [CStarAlgebra D]
    {q : Matrix (Fin 2) (Fin 2) D} (hq : IsStarProjection q) (hmu : mu q = 0) :
    ∃ φ : C(TwoSphere, ℂ) →⋆ₐ[ℂ] D, ∀ i j, φ (bott i j) = q i j := by
  have hstar : ∀ i j, star (q j i) = q i j := fun i j =>
    congrFun (congrFun hq.isSelfAdjoint i) j
  have hmul : ∀ i j, q i 0 * q 0 j + q i 1 * q 1 j = q i j := fun i j => by
    rw [← Fin.sum_univ_two fun k => q i k * q k j, ← Matrix.mul_apply, hq.isIdempotentElem.eq]
  have hd : q 1 1 = 1 - q 0 0 := by
    rw [mu] at hmu
    exact eq_sub_of_add_eq' (sub_eq_zero.mp hmu)
  have h00 := hmul 0 0
  have h01 := hmul 0 1
  have h11 := hmul 1 1
  rw [hd] at h01 h11
  obtain ⟨φ, hφa, hφb⟩ := exists_starAlgHom_of_commute (a := q 0 0) (b := q 0 1) (hstar 0 0)
    (by
      rw [mul_sub, mul_one] at h01
      have hzero : q 0 0 * q 0 1 - q 0 1 * q 0 0 = 0 := by
        rw [← sub_eq_zero] at h01
        rw [← h01]
        abel
      exact sub_eq_zero.mp hzero)
    (by
      rw [hstar 1 0]
      have : q 1 0 * q 0 1 = (1 - q 0 0) - (1 - q 0 0) * (1 - q 0 0) := eq_sub_of_add_eq h11
      rw [this]
      noncomm_ring)
    (by
      rw [hstar 1 0]
      exact eq_sub_of_add_eq' h00)
  have h10 : φ (bott 1 0) = q 1 0 := by rw [← star_bott_zero_one, map_star, hφb, hstar 1 0]
  have h11' : φ (bott 1 1) = q 1 1 := by rw [bott_one_one, map_sub, map_one, hφa, hd]
  refine ⟨φ, fun i j => ?_⟩
  fin_cases i <;> fin_cases j
  · exact hφa
  · exact hφb
  · exact h10
  · exact h11'

/-- `S₀ = C(S²)`. -/
theorem isSoftSphere_bott : IsSoftSphere 0 C(TwoSphere, ℂ) bott where
  proj := isStarProjection_bott
  norm_le := by rw [mu_bott, norm_zero]
  dense := dense_adjoin_bott
  lift D _ q hq hmu :=
    exists_starAlgHom_of_isStarProjection hq (norm_eq_zero.mp (le_antisymm hmu (norm_nonneg _)))

end SoftSphere
