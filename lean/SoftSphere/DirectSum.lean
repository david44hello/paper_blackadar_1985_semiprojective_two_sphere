-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.System
import Mathlib

@[expose] public section

/-!
# Direct sums of two algebras

Let `σ : A × B → C/I` be given. Strictly positive elements `h` of `A` and `k` of `B` give a self-adjoint element
`σ (h, 0) - σ (0, k)`. The positive part `y` and the negative part `z` of a self-adjoint lift are orthogonal lifts of
`σ (h, 0)` and `σ (0, k)`. The annihilator `S` of `z` and the annihilator `T` of `S` are orthogonal hereditary subalgebras of
`C`, and their images contain the images of `A` and `B`. The definition of semiprojectivity, used in `S` and in `T`, gives
lifts of the two summands with orthogonal ranges. Their sum lifts `σ`.
-/

namespace SoftSphere

open scoped CStarAlgebra

universe u

namespace DirectSumAux

/-! ### Ranges of `*`-homomorphisms -/

section Range

variable {D E : Type u} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E]

/-- A self-adjoint element in the range has a self-adjoint preimage of the same or smaller norm. -/
theorem exists_preimage_of_isSelfAdjoint (φ : D →⋆ₙₐ[ℂ] E) {x : D} (hx : IsSelfAdjoint x) :
    ∃ x' : D, φ x' = φ x ∧ ‖x'‖ ≤ ‖φ x‖ :=
  ⟨cfcₙ (SystemAux.trunc ‖φ x‖) x, by
    rw [SystemAux.map_trunc φ (norm_nonneg _) hx, SystemAux.trunc_of_norm_le (hx.map φ) le_rfl],
    SystemAux.norm_trunc_le (norm_nonneg _) x⟩

theorem exists_preimage (φ : D →⋆ₙₐ[ℂ] E) (x : D) : ∃ x' : D, φ x' = φ x ∧ ‖x'‖ ≤ 2 * ‖φ x‖ := by
  have hre : φ (realPart x : D) = (realPart (φ x) : E) := by
    simp only [realPart_apply_coe, ← Complex.coe_smul, map_smul, map_add, map_star]
  have him : φ (imaginaryPart x : D) = (imaginaryPart (φ x) : E) := by
    simp only [imaginaryPart_apply_coe, ← Complex.coe_smul, map_smul, map_sub, map_star]
  obtain ⟨y, hy, hyn⟩ := exists_preimage_of_isSelfAdjoint φ (realPart x).2
  obtain ⟨z, hz, hzn⟩ := exists_preimage_of_isSelfAdjoint φ (imaginaryPart x).2
  refine ⟨y + Complex.I • z, ?_, ?_⟩
  · rw [map_add, map_smul, hy, hz, ← map_smul, ← map_add, realPart_add_I_smul_imaginaryPart]
  · rw [hre] at hyn
    rw [him] at hzn
    have h1 : ‖(realPart (φ x) : E)‖ ≤ ‖φ x‖ := realPart.norm_le (φ x)
    have h2 : ‖(imaginaryPart (φ x) : E)‖ ≤ ‖φ x‖ := imaginaryPart.norm_le (φ x)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    linarith

/-- The range of a `*`-homomorphism is closed. -/
theorem isClosed_range (φ : D →⋆ₙₐ[ℂ] E) : IsClosed (Set.range φ) := by
  let ψ : NormedAddGroupHom D E :=
    (φ : D →+ E).mkNormedAddGroupHom 1 fun a => by simpa using NonUnitalStarAlgHom.norm_apply_le φ a
  have hset : (ψ.range : Set E) = Set.range φ := rfl
  have hlift : ψ.SurjectiveOnWith ψ.range 2 := by
    rintro _ ⟨a, rfl⟩
    exact exists_preimage φ a
  refine isClosed_of_closure_subset fun b hb => ?_
  have hmem : b ∈ ψ.range.topologicalClosure := by
    rwa [← SetLike.mem_coe, AddSubgroup.topologicalClosure_coe, hset]
  obtain ⟨a, ha, -⟩ := controlled_closure_of_complete two_pos one_pos hlift b hmem
  exact ⟨a, ha⟩

/-- A closed star subalgebra as a `C*`-algebra with an inclusion. -/
theorem exists_model (S : NonUnitalStarSubalgebra ℂ D) (hS : IsClosed (S : Set D)) :
    ∃ (R : Type u) (_ : NonUnitalCStarAlgebra R) (ι : R →⋆ₙₐ[ℂ] D), Function.Injective ι ∧ Set.range ι = S := by
  let i1 : NonUnitalCStarAlgebra S := NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _ (h_closed := hS)
  exact ⟨S, i1,
    { toFun := Subtype.val
      map_smul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_star' := fun _ => rfl }, Subtype.val_injective, Subtype.range_val⟩

/-- A `*`-homomorphism with values in the range of an injective one factors through it. -/
theorem exists_factor {R : Type u} [NonUnitalCStarAlgebra R] {ι : R →⋆ₙₐ[ℂ] E} (hι : Function.Injective ι)
    (φ : D →⋆ₙₐ[ℂ] E) (hφ : ∀ x, ∃ r, ι r = φ x) : ∃ φ' : D →⋆ₙₐ[ℂ] R, ∀ x, ι (φ' x) = φ x := by
  choose t ht using hφ
  exact ⟨{ toFun := t
           map_smul' := fun r x => hι (by simp only [ht, map_smul, MonoidHom.id_apply])
           map_zero' := hι (by simp only [ht, map_zero])
           map_add' := fun x y => hι (by simp only [ht, map_add])
           map_mul' := fun x y => hι (by simp only [ht, map_mul])
           map_star' := fun x => hι (by simp only [ht, map_star]) }, ht⟩

/-- A `*`-homomorphism is a surjection followed by an injection. -/
theorem exists_image (φ : D →⋆ₙₐ[ℂ] E) :
    ∃ (R : Type u) (_ : NonUnitalCStarAlgebra R) (φ' : D →⋆ₙₐ[ℂ] R) (ι : R →⋆ₙₐ[ℂ] E),
      Function.Surjective φ' ∧ Function.Injective ι ∧ ∀ x, ι (φ' x) = φ x := by
  have hr : ((NonUnitalStarAlgHom.range φ : NonUnitalStarSubalgebra ℂ E) : Set E) = Set.range φ :=
    NonUnitalStarAlgHom.coe_range φ
  obtain ⟨R, _, ι, hι, hιr⟩ := exists_model (NonUnitalStarAlgHom.range φ) (hr ▸ isClosed_range φ)
  rw [hr] at hιr
  obtain ⟨φ', hφ'⟩ := exists_factor hι φ fun x => hιr.superset ⟨x, rfl⟩
  refine ⟨R, _, φ', ι, fun r => ?_, hι, hφ'⟩
  obtain ⟨x, hx⟩ := hιr.subset ⟨r, rfl⟩
  exact ⟨x, hι (by rw [hφ', hx])⟩

/-- A homomorphism which vanishes on the kernel of a surjection factors through the surjection. -/
theorem exists_descend {F : Type u} [NonUnitalCStarAlgebra F] (p : D →⋆ₙₐ[ℂ] E) (hp : Function.Surjective p)
    (q : D →⋆ₙₐ[ℂ] F) (hpq : ∀ x, p x = 0 → q x = 0) : ∃ τ : E →⋆ₙₐ[ℂ] F, ∀ x, τ (p x) = q x := by
  have hs : ∀ y, p (Function.surjInv hp y) = y := Function.surjInv_eq hp
  have key : ∀ x y, p x = p y → q x = q y := fun x y h => by
    rw [← sub_eq_zero, ← map_sub]
    exact hpq _ (by rw [map_sub, h, sub_self])
  refine ⟨{ toFun := fun y => q (Function.surjInv hp y)
            map_smul' := fun r y => ?_
            map_zero' := hpq _ (hs 0)
            map_add' := fun y z => ?_
            map_mul' := fun y z => ?_
            map_star' := fun y => ?_ }, fun x => key _ _ (hs _)⟩
  · rw [MonoidHom.id_apply, ← map_smul]
    exact key _ _ (by rw [map_smul, hs, hs])
  · rw [← map_add]
    exact key _ _ (by rw [map_add, hs, hs, hs])
  · rw [← map_mul]
    exact key _ _ (by rw [map_mul, hs, hs, hs])
  · rw [← map_star]
    exact key _ _ (by rw [map_star, hs, hs])

/-- Every element is almost fixed by a contraction acting from both sides. -/
theorem exists_local_unit (r : D) {ε : ℝ} (hε : 0 < ε) : ∃ e : D, ‖e‖ ≤ 1 ∧ ‖r - e * r * e‖ < ε := by
  let := CStarAlgebra.spectralOrder D
  have := CStarAlgebra.spectralOrderedRing D
  have hU := CStarAlgebra.increasingApproximateUnit D
  have h1 := (Metric.tendsto_nhds.mp (hU.tendsto_mul_right r)) (ε / 2) (by linarith)
  have h2 := (Metric.tendsto_nhds.mp (hU.tendsto_mul_left r)) (ε / 2) (by linarith)
  have := hU.neBot
  obtain ⟨e, he, h1, h2⟩ := (hU.eventually_norm.and (h1.and h2)).exists
  refine ⟨e, he, ?_⟩
  rw [dist_comm, dist_eq_norm] at h1 h2
  have e1 : r - e * r * e = (r - e * r) + e * (r - r * e) := by
    rw [mul_sub, mul_assoc]; abel
  rw [e1]
  have h3 : ‖e * (r - r * e)‖ ≤ ‖r - r * e‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) he)
  exact (norm_add_le _ _).trans_lt (by linarith)

end Range

/-! ### Annihilators -/

section Annihilator

variable {C : Type u} [NonUnitalCStarAlgebra C]

/-- The two-sided annihilator of a star closed set. -/
def ann (T : Set C) (hT : ∀ t ∈ T, star t ∈ T) : NonUnitalStarSubalgebra ℂ C where
  carrier := {c | ∀ t ∈ T, c * t = 0 ∧ t * c = 0}
  zero_mem' t _ := by simp
  add_mem' {x y} hx hy t ht := by
    rw [add_mul, mul_add, (hx t ht).1, (hx t ht).2, (hy t ht).1, (hy t ht).2, add_zero]
    exact ⟨rfl, rfl⟩
  smul_mem' r x hx t ht := by
    rw [smul_mul_assoc, mul_smul_comm, (hx t ht).1, (hx t ht).2, smul_zero]
    exact ⟨rfl, rfl⟩
  mul_mem' {x y} hx hy t ht := by
    rw [mul_assoc, ← mul_assoc t, (hy t ht).1, (hx t ht).2, mul_zero, zero_mul]
    exact ⟨rfl, rfl⟩
  star_mem' {x} hx t ht := by
    have h := hx _ (hT t ht)
    constructor
    · rw [← star_star t, ← star_mul, h.2, star_zero]
    · rw [← star_star t, ← star_mul, h.1, star_zero]

theorem mem_ann {T : Set C} {hT : ∀ t ∈ T, star t ∈ T} {c : C} :
    c ∈ ann T hT ↔ ∀ t ∈ T, c * t = 0 ∧ t * c = 0 := Iff.rfl

theorem isClosed_ann (T : Set C) (hT : ∀ t ∈ T, star t ∈ T) : IsClosed (ann T hT : Set C) := by
  have h : (ann T hT : Set C) = ⋂ t ∈ T, ({c | c * t = 0} ∩ {c | t * c = 0}) := by
    ext c
    simp only [SetLike.mem_coe, mem_ann, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [h]
  exact isClosed_biInter fun t _ =>
    (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)

theorem ann_hereditary {T : Set C} {hT : ∀ t ∈ T, star t ∈ T} {s s' : C} (hs : s ∈ ann T hT) (hs' : s' ∈ ann T hT)
    (c : C) : s * c * s' ∈ ann T hT := fun t ht => by
  rw [mul_assoc, (hs' t ht).1, mul_zero, ← mul_assoc, ← mul_assoc, (hs t ht).2, zero_mul, zero_mul]
  exact ⟨rfl, rfl⟩

end Annihilator

/-! ### Strictly positive elements -/

section StrictlyPositive

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The real function estimate behind `exists_resolvent`. -/
theorem estimate {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) : ‖ε / (t + ε) * t * (ε / (t + ε))‖ ≤ ε := by
  have h1 : 0 < t + ε := by linarith
  rw [Real.norm_of_nonneg (by positivity)]
  have e : ε / (t + ε) * t * (ε / (t + ε)) = ε * (ε * t / (t + ε) ^ 2) := by
    field_simp
  rw [e]
  refine mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).mpr ?_)
  nlinarith

/-- If `a a* ≤ K h`, then `(1 - h g) a` is small, where `g = (h + ε)⁻¹`. -/
theorem exists_resolvent {h : A} (hh : 0 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ v g : A⁺¹, ‖v‖ ≤ 1 ∧ v = 1 - (h : A⁺¹) * g ∧
      ∀ (a : A) (K : ℝ), 0 ≤ K → a * star a ≤ K • h → ‖v * (a : A⁺¹)‖ ^ 2 ≤ K * ε := by
  have hH : 0 ≤ (h : A⁺¹) := Unitization.inr_nonneg_iff.mpr hh
  have hsa : IsSelfAdjoint (h : A⁺¹) := .of_nonneg hH
  have hpos : ∀ t ∈ spectrum ℝ (h : A⁺¹), 0 ≤ t := fun t ht => spectrum_nonneg_of_nonneg hH ht
  have hne : ∀ t ∈ spectrum ℝ (h : A⁺¹), t + ε ≠ 0 := fun t ht => by linarith [hpos t ht]
  have hc1 : ContinuousOn (fun t : ℝ => ε / (t + ε)) (spectrum ℝ (h : A⁺¹)) :=
    continuousOn_const.div (by fun_prop) hne
  have hc2 : ContinuousOn (fun t : ℝ => (t + ε)⁻¹) (spectrum ℝ (h : A⁺¹)) :=
    ContinuousOn.inv₀ (by fun_prop) hne
  have hvsa : IsSelfAdjoint (cfc (fun t : ℝ => ε / (t + ε)) (h : A⁺¹)) := cfc_predicate _ _
  have hvhv : cfc (fun t : ℝ => ε / (t + ε)) (h : A⁺¹) * (h : A⁺¹) * cfc (fun t : ℝ => ε / (t + ε)) (h : A⁺¹)
      = cfc (fun t : ℝ => ε / (t + ε) * t * (ε / (t + ε))) (h : A⁺¹) := by
    rw [cfc_mul (fun t : ℝ => ε / (t + ε) * t) (fun t : ℝ => ε / (t + ε)) (h : A⁺¹) (hc1.mul continuousOn_id) hc1,
      cfc_mul (fun t : ℝ => ε / (t + ε)) (fun t : ℝ => t) (h : A⁺¹) hc1 continuousOn_id, cfc_id' ℝ (h : A⁺¹)]
  refine ⟨cfc (fun t : ℝ => ε / (t + ε)) (h : A⁺¹), cfc (fun t : ℝ => (t + ε)⁻¹) (h : A⁺¹), ?_, ?_, ?_⟩
  · refine norm_cfc_le zero_le_one fun t ht => ?_
    have := hpos t ht
    rw [Real.norm_of_nonneg (by positivity), div_le_one (by linarith)]
    linarith
  · have e : (h : A⁺¹) * cfc (fun t : ℝ => (t + ε)⁻¹) (h : A⁺¹) = cfc (fun t : ℝ => t * (t + ε)⁻¹) (h : A⁺¹) := by
      rw [cfc_mul (fun t : ℝ => t) (fun t : ℝ => (t + ε)⁻¹) (h : A⁺¹) continuousOn_id hc2, cfc_id' ℝ (h : A⁺¹)]
    rw [e, ← cfc_const_one ℝ (h : A⁺¹),
      ← cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t * (t + ε)⁻¹) (h : A⁺¹) continuousOn_const
        (continuousOn_id.mul hc2)]
    refine cfc_congr fun t ht => ?_
    have := hne t ht
    field_simp
    ring
  · intro a K hK ha
    have h1 : (a : A⁺¹) * star (a : A⁺¹) ≤ K • (h : A⁺¹) := by
      have := Unitization.inr_le_inr_iff.mpr ha
      simpa only [Unitization.inr_mul, Unitization.inr_star, Unitization.inr_smul] using this
    have h2 := hvsa.conjugate_le_conjugate h1
    have h0 := hvsa.conjugate_nonneg (mul_star_self_nonneg (a : A⁺¹))
    have h3 := CStarAlgebra.norm_le_norm_of_le_of_nonneg h2 h0
    rw [sq, ← CStarRing.norm_self_mul_star, star_mul, hvsa.star_eq]
    rw [mul_smul_comm, smul_mul_assoc, hvhv, norm_smul, Real.norm_of_nonneg hK] at h3
    calc _ = _ := by simp only [mul_assoc]
      _ ≤ _ := h3
      _ ≤ K * ε := by
        gcongr
        exact norm_cfc_le hε.le fun t ht => estimate hε (hpos t ht)

/-- The elements `h b` are dense when `h` dominates `a a*`, up to a factor, for a dense set of elements `a`. -/
theorem denseRange_mul_left {h : A} (hh : 0 ≤ h) {s : Set A} (hs : Dense s)
    (hdom : ∀ a ∈ s, ∃ K : ℝ, 0 ≤ K ∧ a * star a ≤ K • h) : DenseRange fun b : A => h * b := by
  intro a
  rw [Metric.mem_closure_range_iff]
  intro η hη
  obtain ⟨a', ha', hd⟩ := Metric.mem_closure_iff.mp (hs a) (η / 2) (by linarith)
  obtain ⟨K, hK, hdom⟩ := hdom a' ha'
  obtain ⟨v, g, hv, hvg, hest⟩ := exists_resolvent hh (ε := (η / 4) ^ 2 / (K + 1)) (by positivity)
  have h1 : ‖v * (a' : A⁺¹)‖ ≤ η / 4 := by
    refine le_of_sq_le_sq ((hest a' K hK hdom).trans ?_) (by positivity)
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    gcongr
    linarith
  have h2 : ‖v * (a : A⁺¹)‖ < η := by
    have e : v * (a : A⁺¹) = v * ((a - a' : A) : A⁺¹) + v * (a' : A⁺¹) := by
      rw [← mul_add, ← Unitization.inr_add, sub_add_cancel]
    have h3 : ‖v * ((a - a' : A) : A⁺¹)‖ ≤ ‖a - a'‖ := by
      refine (norm_mul_le _ _).trans ?_
      rw [Unitization.norm_inr]
      exact mul_le_of_le_one_left (norm_nonneg _) hv
    rw [dist_eq_norm] at hd
    rw [e]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hb : g * (a : A⁺¹) = ((g.fst • a + g.snd * a : A) : A⁺¹) := by
    ext <;> simp
  refine ⟨g.fst • a + g.snd * a, ?_⟩
  rw [dist_eq_norm, ← Unitization.norm_inr (𝕜 := ℂ), Unitization.inr_sub, Unitization.inr_mul, ← hb, ← mul_assoc]
  rwa [hvg, sub_mul, one_mul] at h2

/-- A separable algebra has an element that dominates `a a*`, up to a factor, for a dense set of elements `a`. -/
theorem exists_dominating [TopologicalSpace.SeparableSpace A] :
    ∃ h : A, 0 ≤ h ∧ ∀ a ∈ Set.range (TopologicalSpace.denseSeq A), ∃ K : ℝ, 0 ≤ K ∧ a * star a ≤ K • h := by
  let a := TopologicalSpace.denseSeq A
  let c : ℕ → ℝ := fun n => (1 / 2) ^ n / (1 + ‖a n‖ ^ 2)
  have hc : ∀ n, 0 < c n := fun n => by positivity
  have hnn : ∀ n, 0 ≤ c n • (a n * star (a n)) := fun n => smul_nonneg (hc n).le (mul_star_self_nonneg _)
  have hsum : Summable fun n => c n • (a n * star (a n)) := by
    refine Summable.of_norm_bounded summable_geometric_two fun n => ?_
    rw [norm_smul, CStarRing.norm_self_mul_star, Real.norm_of_nonneg (hc n).le, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    gcongr
    nlinarith
  refine ⟨∑' n, c n • (a n * star (a n)), tsum_nonneg hnn, ?_⟩
  rintro _ ⟨n, rfl⟩
  refine ⟨(c n)⁻¹, (inv_pos.mpr (hc n)).le, ?_⟩
  have h1 := hsum.le_tsum n fun m _ => hnn m
  have h2 := smul_le_smul_of_nonneg_left h1 (inv_pos.mpr (hc n)).le
  rwa [smul_smul, inv_mul_cancel₀ (hc n).ne', one_smul] at h2

/-- A separable algebra has a strictly positive element. -/
theorem exists_strictlyPositive (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [TopologicalSpace.SeparableSpace A] : ∃ h : A, 0 ≤ h ∧ DenseRange fun b : A => h * b * h := by
  obtain ⟨h, hh, hdom⟩ := exists_dominating (A := A)
  have hl : DenseRange fun b : A => h * b := denseRange_mul_left hh (TopologicalSpace.denseRange_denseSeq A) hdom
  have hr : DenseRange fun b : A => b * h := by
    have e : (fun b : A => b * h) = star ∘ (fun b : A => h * b) ∘ star := by
      ext b
      simp [(IsSelfAdjoint.of_nonneg hh).star_eq]
    rw [e]
    exact star_involutive.surjective.denseRange.comp
      (hl.comp star_involutive.surjective.denseRange (by fun_prop)) continuous_star
  refine ⟨h, hh, ?_⟩
  have e : (fun b : A => h * b * h) = (fun b : A => h * b) ∘ fun b : A => b * h := by
    ext b
    simp [mul_assoc]
  rw [e]
  exact hl.comp hr (by fun_prop)

end StrictlyPositive

/-! ### Systems in hereditary subalgebras -/

section Hereditary

variable {C Q : Type u} [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra Q]
    {Qn : ℕ → Type u} [∀ n, NonUnitalCStarAlgebra (Qn n)]
    {π : C →⋆ₙₐ[ℂ] Q} {πn : ∀ n, C →⋆ₙₐ[ℂ] Qn n}

/-- A system restricts to a hereditary subalgebra, here the range of `ι`. -/
theorem isSystem_restrict (h : IsSystem π πn) {R P : Type u} [NonUnitalCStarAlgebra R] [NonUnitalCStarAlgebra P]
    {Pn : ℕ → Type u} [∀ n, NonUnitalCStarAlgebra (Pn n)] {ι : R →⋆ₙₐ[ℂ] C} (hι : Function.Injective ι)
    (hher : ∀ r r' c, ∃ x, ι x = ι r * c * ι r') {ρ : R →⋆ₙₐ[ℂ] P} {ρn : ∀ n, R →⋆ₙₐ[ℂ] Pn n}
    (hρ : Function.Surjective ρ) (hρn : ∀ n, Function.Surjective (ρn n)) (hker : ∀ r, ρ r = 0 ↔ π (ι r) = 0)
    (hkern : ∀ n r, ρn n r = 0 ↔ πn n (ι r) = 0) : IsSystem ρ ρn where
  surj := hρ
  surjn := hρn
  mono n r hr := (hkern _ _).mpr (h.mono _ _ ((hkern _ _).mp hr))
  closure_eq := by
    refine subset_antisymm (fun r hr => ?_) (closure_minimal (Set.iUnion_subset fun n r hr => ?_) ?_)
    · refine Metric.mem_closure_iff.mpr fun ε hε => ?_
      obtain ⟨e, he, her⟩ := exists_local_unit r (half_pos hε)
      have hr' : ι r ∈ {c : C | π c = 0} := (hker r).mp hr
      rw [h.closure_eq] at hr'
      obtain ⟨d, hd, hrd⟩ := Metric.mem_closure_iff.mp hr' (ε / 2) (half_pos hε)
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hd
      have hn : πn n d = 0 := hn
      obtain ⟨x, hx⟩ := hher e e d
      refine ⟨x, Set.mem_iUnion.mpr ⟨n, (hkern n x).mpr ?_⟩, ?_⟩
      · rw [hx, map_mul, map_mul, hn, mul_zero, zero_mul]
      · have hie : ‖ι e‖ ≤ 1 := (NonUnitalStarAlgHom.norm_map ι hι e).trans_le he
        have h1 : ‖ι e * (ι r - d) * ι e‖ ≤ ‖ι r - d‖ :=
          (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hie).trans
            ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hie)))
        have e1 : ι (r - x) = ι (r - e * r * e) + ι e * (ι r - d) * ι e := by
          simp only [map_sub, map_mul, hx, mul_sub, sub_mul]
          abel
        rw [dist_eq_norm] at hrd ⊢
        rw [← NonUnitalStarAlgHom.norm_map ι hι (r - x), e1]
        refine (norm_add_le _ _).trans_lt ?_
        rw [NonUnitalStarAlgHom.norm_map ι hι]
        linarith
    · exact (hker r).mpr (h.map_eq_zero ((hkern n r).mp hr))
    · exact isClosed_eq (map_continuous ρ) continuous_const

/-- A homomorphism from a semiprojective algebra into the image of a closed hereditary subalgebra `S` has a lift with
values in the image of `S`. -/
theorem exists_lift_hereditary (h : IsSystem π πn) {A : Type u} [NonUnitalCStarAlgebra A] (hA : IsSemiprojective A)
    (S : NonUnitalStarSubalgebra ℂ C) (hS : IsClosed (S : Set C)) (hher : ∀ s ∈ S, ∀ s' ∈ S, ∀ c, s * c * s' ∈ S)
    (σ : A →⋆ₙₐ[ℂ] Q) (hσ : ∀ a, ∃ s ∈ S, π s = σ a) :
    ∃ n, ∃ ψ : A →⋆ₙₐ[ℂ] Qn n, ∀ a, ∃ s ∈ S, πn n s = ψ a ∧ π s = σ a := by
  obtain ⟨R, _, ι, hι, hιr⟩ := exists_model S hS
  have hmem : ∀ r, ι r ∈ S := fun r => hιr.subset ⟨r, rfl⟩
  have hex : ∀ s ∈ S, ∃ r, ι r = s := fun s hs => hιr.superset hs
  obtain ⟨P, _, ρ, j, hρ, hj, hjρ⟩ := exists_image (π.comp ι)
  choose Pn iPn ρn jn hρn hjn hjρn using fun n => exists_image ((πn n).comp ι)
  have hsys : IsSystem ρ ρn := by
    refine isSystem_restrict h hι (fun r r' c => hex _ (hher _ (hmem r) _ (hmem r') c)) hρ hρn (fun r => ?_)
      fun n r => ?_
    · rw [← map_eq_zero_iff j hj, hjρ, NonUnitalStarAlgHom.comp_apply]
    · rw [← map_eq_zero_iff (jn n) (hjn n), hjρn, NonUnitalStarAlgHom.comp_apply]
  obtain ⟨σ', hσ'⟩ := exists_factor hj σ fun a => by
    obtain ⟨s, hs, hsa⟩ := hσ a
    obtain ⟨r, rfl⟩ := hex s hs
    exact ⟨ρ r, (hjρ r).trans hsa⟩
  obtain ⟨n, ψ, hψ⟩ := hA R P Pn ρ ρn hsys.surj hsys.surjn hsys.mono hsys.closure_eq σ'
  refine ⟨n, (jn n).comp ψ, fun a => ?_⟩
  obtain ⟨r, hr⟩ := hρn n (ψ a)
  refine ⟨ι r, hmem r, ?_, ?_⟩
  · rw [NonUnitalStarAlgHom.comp_apply, ← hr, hjρn, NonUnitalStarAlgHom.comp_apply]
  · rw [← hσ', ← hψ a r hr, hjρ, NonUnitalStarAlgHom.comp_apply]

/-- The same at every later stage. -/
theorem exists_lift_hereditary_le (h : IsSystem π πn) {A : Type u} [NonUnitalCStarAlgebra A]
    (hA : IsSemiprojective A) (S : NonUnitalStarSubalgebra ℂ C) (hS : IsClosed (S : Set C))
    (hher : ∀ s ∈ S, ∀ s' ∈ S, ∀ c, s * c * s' ∈ S) (σ : A →⋆ₙₐ[ℂ] Q) (hσ : ∀ a, ∃ s ∈ S, π s = σ a) :
    ∃ n, ∀ m, n ≤ m → ∃ ψ : A →⋆ₙₐ[ℂ] Qn m, ∀ a, ∃ s ∈ S, πn m s = ψ a ∧ π s = σ a := by
  obtain ⟨n, ψ, hψ⟩ := exists_lift_hereditary h hA S hS hher σ hσ
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_descend (πn n) (h.surjn n) (πn m) fun c hc => h.mono_le hm hc
  refine ⟨τ.comp ψ, fun a => ?_⟩
  obtain ⟨s, hs, h1, h2⟩ := hψ a
  exact ⟨s, hs, by rw [NonUnitalStarAlgHom.comp_apply, ← h1, hτ], h2⟩

end Hereditary

/-! ### Orthogonal lifts -/

/-- Orthogonal positive elements have orthogonal self-adjoint lifts. -/
theorem exists_orthogonal_lifts {C Q : Type u} [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra Q] [PartialOrder Q]
    [StarOrderedRing Q] {π : C →⋆ₙₐ[ℂ] Q} (hπ : Function.Surjective π) {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a * b = 0) :
    ∃ y z : C, IsSelfAdjoint y ∧ IsSelfAdjoint z ∧ y * z = 0 ∧ z * y = 0 ∧ π y = a ∧ π z = b := by
  let := CStarAlgebra.spectralOrder C
  have := CStarAlgebra.spectralOrderedRing C
  obtain ⟨c, hc⟩ := hπ (a - b)
  have hx : IsSelfAdjoint (realPart c : C) := (realPart c).2
  have hxe : π (realPart c : C) = a - b := by
    have hs : IsSelfAdjoint (π c) := hc ▸ (IsSelfAdjoint.of_nonneg ha).sub (.of_nonneg hb)
    have e : π (realPart c : C) = (realPart (π c) : Q) := by
      simp only [realPart_apply_coe, ← Complex.coe_smul, map_smul, map_add, map_star]
    rw [e, hs.coe_realPart, hc]
  generalize (realPart c : C) = x at hx hxe
  have h1 : a - b = π x⁺ - π x⁻ := by rw [← map_sub, CFC.posPart_sub_negPart x hx, hxe]
  have h2 : π x⁺ * π x⁻ = 0 := by rw [← map_mul, CFC.posPart_mul_negPart, map_zero]
  have hp : 0 ≤ π x⁺ := map_nonneg π (CFC.posPart_nonneg x)
  have hn : 0 ≤ π x⁻ := map_nonneg π (CFC.negPart_nonneg x)
  obtain ⟨u1, u2⟩ := CFC.posPart_negPart_unique h1 h2 hp hn
  obtain ⟨u3, u4⟩ := CFC.posPart_negPart_unique (rfl : a - b = a - b) hab ha hb
  exact ⟨x⁺, x⁻, .of_nonneg (CFC.posPart_nonneg x), .of_nonneg (CFC.negPart_nonneg x), CFC.posPart_mul_negPart x,
    CFC.negPart_mul_posPart x, u1.symm.trans u3, u2.symm.trans u4⟩

/-- The image of a closed subalgebra that contains `y C y` contains the image of `σ` when `y` lifts `σ h` for a strictly
positive element `h`. -/
theorem mem_image_of_strictlyPositive {A C Q : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra C]
    [NonUnitalCStarAlgebra Q] {π : C →⋆ₙₐ[ℂ] Q} (hπ : Function.Surjective π) (σ : A →⋆ₙₐ[ℂ] Q) {h : A}
    (hh : DenseRange fun b : A => h * b * h) {y : C} (hy : π y = σ h) (S : NonUnitalStarSubalgebra ℂ C)
    (hS : IsClosed (S : Set C)) (hyS : ∀ c, y * c * y ∈ S) (a : A) : ∃ s ∈ S, π s = σ a := by
  obtain ⟨R, _, ι, -, hιr⟩ := exists_model S hS
  have hcl : IsClosed (Set.range (π.comp ι)) := isClosed_range _
  have key : σ a ∈ closure (Set.range (π.comp ι)) := by
    refine map_mem_closure (map_continuous σ) (hh a) ?_
    rintro _ ⟨b, rfl⟩
    obtain ⟨c, hc⟩ := hπ (σ b)
    obtain ⟨r, hr⟩ := hιr.superset (hyS c)
    exact ⟨r, by simp only [NonUnitalStarAlgHom.comp_apply, hr, map_mul, hy, hc]⟩
  rw [hcl.closure_eq] at key
  obtain ⟨r, hr⟩ := key
  exact ⟨ι r, hιr.subset ⟨r, rfl⟩, hr⟩

/-- Orthogonal homomorphisms from two separable semiprojective algebras have orthogonal lifts at one stage. -/
theorem exists_orthogonal_homs {A B C Q : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra Q] {Qn : ℕ → Type u} [∀ n, NonUnitalCStarAlgebra (Qn n)]
    {π : C →⋆ₙₐ[ℂ] Q} {πn : ∀ n, C →⋆ₙₐ[ℂ] Qn n} (h : IsSystem π πn)
    [TopologicalSpace.SeparableSpace A] [TopologicalSpace.SeparableSpace B] (hA : IsSemiprojective A)
    (hB : IsSemiprojective B) (α : A →⋆ₙₐ[ℂ] Q) (β : B →⋆ₙₐ[ℂ] Q) (hαβ : ∀ a b, α a * β b = 0) :
    ∃ m, ∃ (φ : A →⋆ₙₐ[ℂ] Qn m) (ψ : B →⋆ₙₐ[ℂ] Qn m), (∀ a b, φ a * ψ b = 0 ∧ ψ b * φ a = 0) ∧
      (∀ a, ∃ s, πn m s = φ a ∧ π s = α a) ∧ ∀ b, ∃ s, πn m s = ψ b ∧ π s = β b := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  let := CStarAlgebra.spectralOrder B
  have := CStarAlgebra.spectralOrderedRing B
  let := CStarAlgebra.spectralOrder Q
  have := CStarAlgebra.spectralOrderedRing Q
  obtain ⟨k, hk, hkd⟩ := exists_strictlyPositive A
  obtain ⟨l, hl, hld⟩ := exists_strictlyPositive B
  obtain ⟨y, z, hy, hz, hyz, hzy, hπy, hπz⟩ :=
    exists_orthogonal_lifts h.surj (map_nonneg α hk) (map_nonneg β hl) (hαβ k l)
  have hT : ∀ t ∈ ({z} : Set C), star t ∈ ({z} : Set C) := by
    rintro _ rfl
    exact hz.star_eq
  let S := ann {z} hT
  let T := ann (S : Set C) fun s hs => star_mem hs
  have hyS : y ∈ S := by
    rintro _ rfl
    exact ⟨hyz, hzy⟩
  have hzT : z ∈ T := fun s hs => ⟨(hs z rfl).2, (hs z rfl).1⟩
  obtain ⟨m₁, h₁⟩ := exists_lift_hereditary_le h hA S (isClosed_ann _ _) (fun s hs s' hs' c => ann_hereditary hs hs' c) α
    (mem_image_of_strictlyPositive h.surj α hkd hπy S (isClosed_ann _ _) fun c => ann_hereditary hyS hyS c)
  obtain ⟨m₂, h₂⟩ := exists_lift_hereditary_le h hB T (isClosed_ann _ _) (fun s hs s' hs' c => ann_hereditary hs hs' c) β
    (mem_image_of_strictlyPositive h.surj β hld hπz T (isClosed_ann _ _) fun c => ann_hereditary hzT hzT c)
  obtain ⟨φ, hφ⟩ := h₁ (max m₁ m₂) (le_max_left _ _)
  obtain ⟨ψ, hψ⟩ := h₂ (max m₁ m₂) (le_max_right _ _)
  refine ⟨max m₁ m₂, φ, ψ, fun a b => ?_, fun a => ?_, fun b => ?_⟩
  · obtain ⟨s, hs, hsa, -⟩ := hφ a
    obtain ⟨t, ht, htb, -⟩ := hψ b
    rw [← hsa, ← htb, ← map_mul, ← map_mul, (ht s hs).1, (ht s hs).2, map_zero]
    exact ⟨rfl, rfl⟩
  · obtain ⟨s, -, hs⟩ := hφ a
    exact ⟨s, hs⟩
  · obtain ⟨s, -, hs⟩ := hψ b
    exact ⟨s, hs⟩

/-- The sum of two homomorphisms with orthogonal ranges, on the direct sum. -/
def sumHom {A B D : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra D]
    (φ : A →⋆ₙₐ[ℂ] D) (ψ : B →⋆ₙₐ[ℂ] D) (h : ∀ a b, φ a * ψ b = 0 ∧ ψ b * φ a = 0) : A × B →⋆ₙₐ[ℂ] D where
  toFun x := φ x.1 + ψ x.2
  map_smul' r x := by simp
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, add_mul, mul_add, (h _ _).1, (h _ _).2, add_zero, zero_add]
  map_star' x := by simp only [Prod.fst_star, Prod.snd_star, map_star, star_add]

/-! ### Products of inductive sequences -/

section Limit

variable {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The product of two homomorphisms. -/
def prodMap {A' B' : Type u} [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B'] (φ : A →⋆ₙₐ[ℂ] A')
    (ψ : B →⋆ₙₐ[ℂ] B') : A × B →⋆ₙₐ[ℂ] A' × B' :=
  (φ.comp (NonUnitalStarAlgHom.fst ℂ A B)).prod (ψ.comp (NonUnitalStarAlgHom.snd ℂ A B))

@[simp]
theorem prodMap_apply {A' B' : Type u} [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B'] (φ : A →⋆ₙₐ[ℂ] A')
    (ψ : B →⋆ₙₐ[ℂ] B') (x : A × B) : prodMap φ ψ x = (φ x.1, ψ x.2) := rfl

variable {D E : ℕ → Type u} [∀ n, NonUnitalCStarAlgebra (D n)] [∀ n, NonUnitalCStarAlgebra (E n)]
  {f : ∀ n, D n →⋆ₙₐ[ℂ] D (n + 1)} {f' : ∀ n, E n →⋆ₙₐ[ℂ] E (n + 1)} {g : ∀ n, D n →⋆ₙₐ[ℂ] A} {g' : ∀ n, E n →⋆ₙₐ[ℂ] B}

theorem trans_prodMap (n k : ℕ) (x : D n × E n) :
    trans (B := fun n => D n × E n) (fun n => prodMap (f n) (f' n)) n k x = (trans f n k x.1, trans f' n k x.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change prodMap (f (n + k)) (f' (n + k)) (trans (B := fun n => D n × E n) _ n k x) = _
    rw [ih]
    rfl

theorem monotone_range (h : IsCStarLimit f g) : Monotone fun n => Set.range (g n) :=
  monotone_nat_of_le_succ fun n => by
    rintro _ ⟨x, rfl⟩
    exact ⟨f n x, DFunLike.congr_fun (h.comm n) x⟩

theorem isCStarLimit_prod (h : IsCStarLimit f g) (h' : IsCStarLimit f' g') :
    IsCStarLimit (B := fun n => D n × E n) (fun n => prodMap (f n) (f' n)) fun n => prodMap (g n) (g' n) where
  comm n := by
    ext x
    · exact DFunLike.congr_fun (h.comm n) x.1
    · exact DFunLike.congr_fun (h'.comm n) x.2
  dense := by
    refine (h.dense.prod h'.dense).mono ?_
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hb
    obtain ⟨x, hx⟩ := monotone_range h (le_max_left n m) hn
    obtain ⟨y, hy⟩ := monotone_range h' (le_max_right n m) hm
    exact Set.mem_iUnion.mpr ⟨max n m, (x, y), Prod.ext hx hy⟩
  norm n x := by
    simp only [trans_prodMap, prodMap_apply, Prod.norm_def]
    exact (h.norm n x.1).max (h'.norm n x.2)

end Limit

end DirectSumAux

open DirectSumAux

/-- The direct sum of two separable semiprojective algebras is semiprojective. -/
theorem IsSemiprojective.prod {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [TopologicalSpace.SeparableSpace A] [TopologicalSpace.SeparableSpace B] (hA : IsSemiprojective A)
    (hB : IsSemiprojective B) : IsSemiprojective (A × B) := by
  intro C Q _ _ Qn _ π πn h1 h2 h3 h4 σ
  have h : IsSystem π πn := ⟨h1, h2, h3, h4⟩
  obtain ⟨m, φ, ψ, horth, hφ, hψ⟩ := exists_orthogonal_homs h hA hB
    (σ.comp (NonUnitalStarAlgHom.inl ℂ A B)) (σ.comp (NonUnitalStarAlgHom.inr ℂ A B)) fun a b => by
      simp only [NonUnitalStarAlgHom.comp_apply, ← map_mul, NonUnitalStarAlgHom.inl_apply,
        NonUnitalStarAlgHom.inr_apply, Prod.mk_mul_mk, mul_zero, zero_mul, Prod.mk_zero_zero, map_zero]
  refine ⟨m, sumHom φ ψ horth, fun x c hc => ?_⟩
  obtain ⟨s, hs, hs'⟩ := hφ x.1
  obtain ⟨t, ht, ht'⟩ := hψ x.2
  have hc : πn m c = φ x.1 + ψ x.2 := hc
  rw [h.map_eq (m := m) (c := c) (d := s + t) (by rw [hc, map_add, hs, ht]), map_add, hs', ht',
    NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.comp_apply, ← map_add]
  congr 1
  simp

/-- The direct sum of two algebras with strong shape systems has one. -/
theorem HasStrongShapeSystem.prod {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (hA : HasStrongShapeSystem A) (hB : HasStrongShapeSystem B) : HasStrongShapeSystem (A × B) := by
  obtain ⟨D, _, f, g, hs, hp, hl⟩ := hA
  obtain ⟨E, _, f', g', hs', hp', hl'⟩ := hB
  exact ⟨fun n => D n × E n, fun n => inferInstance, fun n => prodMap (f n) (f' n), fun n => prodMap (g n) (g' n),
    fun n => inferInstance, fun n => (hp n).prod (hp' n), isCStarLimit_prod hl hl'⟩

end SoftSphere
