-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.System
import Mathlib

@[expose] public section

/-!
# `C(𝕋)` is semiprojective

A nonunital star homomorphism on `C(𝕋)` is a projection `e` together with a unitary of the corner of `e`. Both lift
from `C/I` to `C/I_m` for large `m`: the projection by the functional calculus, the unitary by the polar decomposition
of an almost unitary element of the corner.
-/

namespace SoftSphere

open scoped CStarAlgebra

universe u v

/-! ### Star homomorphisms on `C(𝕋)` -/

/-- The inclusion `z : 𝕋 → ℂ` as an element of `C(𝕋)`. -/
def circleCoord : C(Circle, ℂ) := ⟨fun z => (z : ℂ), continuous_subtype_val⟩

@[simp]
theorem circleCoord_apply (z : Circle) : circleCoord z = (z : ℂ) := rfl

theorem star_circleCoord_mul_self : star circleCoord * circleCoord = 1 := by
  ext z
  simp [Complex.conj_mul']

theorem circleCoord_mul_star_self : circleCoord * star circleCoord = 1 := by
  rw [mul_comm, star_circleCoord_mul_self]

/-- The coordinate generates `C(𝕋)`. -/
theorem dense_adjoin_circleCoord :
    Dense (StarAlgebra.adjoin ℂ {circleCoord} : Set C(Circle, ℂ)) := by
  have h : (StarAlgebra.adjoin ℂ {circleCoord}).topologicalClosure = ⊤ := by
    refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ fun x y hxy => ?_
    exact ⟨circleCoord, ⟨circleCoord, StarAlgebra.self_mem_adjoin_singleton ℂ _, rfl⟩,
      fun h => hxy (Circle.coe_injective h)⟩
  rw [dense_iff_closure_eq, ← StarSubalgebra.topologicalClosure_coe, h, StarSubalgebra.coe_top]

/-- Two star homomorphisms on `C(𝕋)` that agree at `1` and at the coordinate are equal. -/
theorem circle_nonUnitalHom_ext {Q : Type v} [NonUnitalCStarAlgebra Q] {φ ψ : C(Circle, ℂ) →⋆ₙₐ[ℂ] Q}
    (h1 : φ 1 = ψ 1) (hz : φ circleCoord = ψ circleCoord) (a : C(Circle, ℂ)) : φ a = ψ a := by
  have hφ : Continuous φ := map_continuous φ
  have hψ : Continuous ψ := map_continuous ψ
  refine congrFun (hφ.ext_on dense_adjoin_circleCoord hψ fun x hx => ?_) a
  induction hx using StarAlgebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx, hz]
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  | star x _ hx => rw [map_star, map_star, hx]

/-- Every unitary of a unital `C*`-algebra is the image of the coordinate under a star homomorphism on `C(𝕋)`. -/
theorem exists_circle_hom {R : Type v} [CStarAlgebra R] {v : R} (hv : v ∈ unitary R) :
    ∃ φ : C(Circle, ℂ) →⋆ₐ[ℂ] R, φ circleCoord = v := by
  have hn : IsStarNormal v := ⟨by
    rw [commute_iff_eq, Unitary.star_mul_self_of_mem hv, Unitary.mul_star_self_of_mem hv]⟩
  have hs : ∀ t : spectrum ℂ v, (t : ℂ) ∈ Submonoid.unitSphere ℂ := fun t =>
    spectrum.subset_circle_of_unitary hv t.2
  let j : C(spectrum ℂ v, Circle) := ⟨fun t => ⟨t, hs t⟩, continuous_subtype_val.subtype_mk hs⟩
  refine ⟨(cfcHom hn).comp (ContinuousMap.compStarAlgHom' ℂ ℂ j), ?_⟩
  exact cfcHom_id hn

/-! ### Unitary lifts of almost unitary elements -/

theorem abs_sub_one_le_of_mem_spectrum {R : Type v} [CStarAlgebra R] {a : R} (ha : IsSelfAdjoint a) {t : ℝ}
    (ht : t ∈ spectrum ℝ a) : |t - 1| ≤ ‖a - 1‖ := by
  have h : cfc (fun t : ℝ => t - 1) a = a - 1 := by
    rw [cfc_sub (fun t : ℝ => t) (fun _ => 1) a, cfc_id' ℝ a, cfc_const_one ℝ a]
  rw [← h, ← Real.norm_eq_abs]
  exact norm_apply_le_norm_cfc (fun t : ℝ => t - 1) a ht

theorem isUnit_of_norm_sub_one_le {R : Type v} [CStarAlgebra R] {a : R} (h : ‖a - 1‖ ≤ 1 / 2) : IsUnit a := by
  have h1 : ‖1 - a‖ < 1 := by
    rw [norm_sub_rev]
    linarith
  simpa using isUnit_one_sub_of_norm_lt_one h1

/-- The function `t ↦ t^(-1/2)`, cut off below `1/2`. -/
noncomputable def invSqrt (t : ℝ) : ℝ := (√(max t (1 / 2)))⁻¹

@[fun_prop]
theorem continuous_invSqrt : Continuous invSqrt := by
  unfold invSqrt
  refine Continuous.inv₀ (by fun_prop) fun t => ?_
  have : 0 < max t (1 / 2) := lt_max_of_lt_right (by norm_num)
  positivity

theorem invSqrt_one : invSqrt 1 = 1 := by
  norm_num [invSqrt]

theorem invSqrt_mul_mul {t : ℝ} (ht : 1 / 2 ≤ t) : invSqrt t * t * invSqrt t = 1 := by
  have h0 : 0 < t := by linarith
  have h1 : √t ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  rw [invSqrt, max_eq_left ht]
  field_simp
  exact (Real.sq_sqrt h0.le).symm

/-- The function `invSqrt` inverts the square root of an element near `1`. -/
theorem cfc_invSqrt_mul_mul {R : Type v} [CStarAlgebra R] {a : R} (ha : IsSelfAdjoint a) (h : ‖a - 1‖ ≤ 1 / 2) :
    cfc invSqrt a * a * cfc invSqrt a = 1 := by
  have hc : ContinuousOn invSqrt (spectrum ℝ a) := continuous_invSqrt.continuousOn
  have h1 : cfc (fun t : ℝ => invSqrt t * t * invSqrt t) a = cfc invSqrt a * a * cfc invSqrt a := by
    rw [cfc_mul (fun t : ℝ => invSqrt t * t) invSqrt a (hc.mul continuousOn_id) hc,
      cfc_mul invSqrt (fun t : ℝ => t) a hc continuousOn_id, cfc_id' ℝ a]
  rw [← h1, ← cfc_const_one ℝ a]
  refine cfc_congr fun t ht => invSqrt_mul_mul ?_
  have := (abs_le.1 ((abs_sub_one_le_of_mem_spectrum ha ht).trans h)).1
  linarith

/-- An almost unitary element whose image is unitary can be replaced by a unitary with the same image. -/
theorem exists_unitary_lift {R R' : Type v} [CStarAlgebra R] [CStarAlgebra R'] (τ : R →⋆ₐ[ℂ] R') {y : R}
    (h1 : ‖star y * y - 1‖ ≤ 1 / 2) (h2 : ‖y * star y - 1‖ ≤ 1 / 2) (h : star (τ y) * τ y = 1) :
    ∃ v ∈ unitary R, τ v = τ y := by
  have ha : IsSelfAdjoint (star y * y) := IsSelfAdjoint.star_mul_self y
  set k := cfc invSqrt (star y * y) with hk
  have hks : star k = k := cfc_predicate (p := IsSelfAdjoint) invSqrt (star y * y)
  have hkk : k * (star y * y) * k = 1 := cfc_invSqrt_mul_mul ha h1
  have hku : IsUnit k := isUnit_iff_exists_and_exists.2 ⟨⟨_, by rw [← mul_assoc]; exact hkk⟩, ⟨_, hkk⟩⟩
  have hyu : IsUnit y := by
    obtain ⟨b, hb, -⟩ := isUnit_iff_exists.1 (isUnit_of_norm_sub_one_le h2)
    obtain ⟨c, -, hc⟩ := isUnit_iff_exists.1 (isUnit_of_norm_sub_one_le h1)
    exact isUnit_iff_exists_and_exists.2 ⟨⟨star y * b, by rw [← mul_assoc]; exact hb⟩,
      ⟨c * star y, by rw [mul_assoc]; exact hc⟩⟩
  refine ⟨y * k, (hyu.mul hku).mem_unitary_of_star_mul_self ?_, ?_⟩
  · rw [star_mul, hks, mul_assoc, ← mul_assoc (star y), ← mul_assoc]
    exact hkk
  · have hcont : Continuous τ := map_continuous τ.toNonUnitalStarAlgHom
    have hτk : τ k = 1 := by
      have h3 : τ k = cfc invSqrt (τ (star y * y)) :=
        (τ.restrictScalars ℝ).map_cfc invSqrt (star y * y) continuous_invSqrt.continuousOn hcont ha (ha.map τ)
      rw [h3, map_mul, map_star, h, cfc_apply_one, invSqrt_one, map_one]
    rw [map_mul, hτk, mul_one]

/-! ### Semiprojectivity -/

/-- The quotient `Q_m`, where the lift `x` of the coordinate is almost unitary in the corner of `f`. -/
theorem exists_circle_index {C Q : Type u} [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra Q]
    {Qn : ℕ → Type u} [∀ n, NonUnitalCStarAlgebra (Qn n)] {π : C →⋆ₙₐ[ℂ] Q} {πn : ∀ n, C →⋆ₙₐ[ℂ] Qn n}
    (h : IsSystem π πn) {f x : C} (hfm : ∀ᶠ m in Filter.atTop, IsStarProjection (πn m f))
    (h1 : star (π x) * π x = π f) (h2 : π x * star (π x) = π f) :
    ∃ m, IsStarProjection (πn m f) ∧ ‖πn m (star x * x - f)‖ < 1 / 2 ∧ ‖πn m (x * star x - f)‖ < 1 / 2 := by
  have e1 : ‖π (star x * x - f)‖ < 1 / 2 := by
    rw [map_sub, map_mul, map_star, h1, sub_self, norm_zero]
    norm_num
  have e2 : ‖π (x * star x - f)‖ < 1 / 2 := by
    rw [map_sub, map_mul, map_star, h2, sub_self, norm_zero]
    norm_num
  exact (hfm.and ((h.eventually_norm_lt _ e1).and (h.eventually_norm_lt _ e2))).exists

/-- The algebra of continuous functions on the circle is semiprojective. -/
theorem isSemiprojective_circle : IsSemiprojective C(Circle, ℂ) := by
  intro C Q _ _ Qn _ π πn hπ hπn hmono hcl σ
  have hsys : IsSystem π πn := ⟨hπ, hπn, hmono, hcl⟩
  obtain ⟨f, hf, hfm⟩ := hsys.exists_projection (e := σ 1) ((IsStarProjection.one C(Circle, ℂ)).map σ)
  obtain ⟨w, hw⟩ := hπ (σ circleCoord)
  have hx : π (f * w * f) = σ circleCoord := by
    rw [map_mul, map_mul, hf, hw, ← map_mul, ← map_mul, one_mul, mul_one]
  obtain ⟨m, hm, hm1, hm2⟩ := exists_circle_index hsys (x := f * w * f) hfm
    (by rw [hx, hf, ← map_star, ← map_mul, star_circleCoord_mul_self])
    (by rw [hx, hf, ← map_star, ← map_mul, circleCoord_mul_star_self])
  obtain ⟨τ, hτ⟩ := hsys.exists_factor m
  obtain ⟨R, _, R', _, ι, ι', τ', hι, hι', hι1, hι'1, hr, -, hcomm⟩ := exists_corner τ hm
  have hff : πn m f * πn m f = πn m f := hm.isIdempotentElem.eq
  have hτ1 : τ (πn m f) = σ 1 := by rw [hτ, hf]
  obtain ⟨y, hy⟩ : πn m (f * w * f) ∈ Set.range ι := by
    rw [hr, Set.mem_ofPred_eq, map_mul, map_mul]
    simp only [mul_assoc, hff]
    rw [← mul_assoc, hff]
  have hτy : ι' (τ' y) = σ circleCoord := by rw [hcomm, hy, hτ, hx]
  have hy1 : ‖star y * y - 1‖ ≤ 1 / 2 := by
    rw [← NonUnitalStarAlgHom.norm_map ι hι, map_sub, map_mul, map_star, hy, hι1, ← map_star, ← map_mul, ← map_sub]
    exact hm1.le
  have hy2 : ‖y * star y - 1‖ ≤ 1 / 2 := by
    rw [← NonUnitalStarAlgHom.norm_map ι hι, map_sub, map_mul, map_star, hy, hι1, ← map_star, ← map_mul, ← map_sub]
    exact hm2.le
  have hτu : star (τ' y) * τ' y = 1 := hι' (by
    rw [map_mul, map_star, hτy, hι'1, hτ1, ← map_star, ← map_mul, star_circleCoord_mul_self])
  obtain ⟨v, hv, hvy⟩ := exists_unitary_lift τ' hy1 hy2 hτu
  obtain ⟨φ, hφ⟩ := exists_circle_hom hv
  refine ⟨m, ι.comp φ.toNonUnitalStarAlgHom, fun a c hac => ?_⟩
  have key : ∀ a, (ι'.comp (τ'.comp φ).toNonUnitalStarAlgHom) a = σ a := by
    refine circle_nonUnitalHom_ext ?_ ?_
    · change ι' (τ' (φ 1)) = σ 1
      rw [map_one, map_one, hι'1, hτ1]
    · change ι' (τ' (φ circleCoord)) = σ circleCoord
      rw [hφ, hvy, hτy]
  have hac' : πn m c = ι (φ a) := hac
  rw [← hτ, hac', ← hcomm]
  exact key a

end SoftSphere
