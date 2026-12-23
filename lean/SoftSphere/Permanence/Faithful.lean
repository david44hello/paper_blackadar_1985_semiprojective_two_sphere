-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Representation
import Mathlib

@[expose] public section

/-!
# Direct sums of representations and faithful representations
-/

namespace SoftSphere.Permanence

open scoped TensorProduct InnerProductSpace ENNReal NNReal

universe u

/-! ### Direct sums of representations -/

section DirectSum

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]

theorem memℓp_diag (T : ∀ i, G i →L[ℂ] G i) (C : ℝ≥0) (hT : ∀ i, ‖T i‖ ≤ C) (v : lp G 2) :
    Memℓp (fun i => T i (v i)) 2 := by
  refine ((lp.memℓp v).const_smul (C : ℂ)).mono' fun i => ?_
  rw [Pi.smul_apply, norm_smul]
  refine ((T i).le_opNorm _).trans ?_
  gcongr
  simpa using hT i

/-- The diagonal operator of a bounded family of operators on a Hilbert sum. -/
noncomputable def diagOp (T : ∀ i, G i →L[ℂ] G i) (C : ℝ≥0) (hT : ∀ i, ‖T i‖ ≤ C) : lp G 2 →L[ℂ] lp G 2 :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun i => T i (v i), memℓp_diag T C hT v⟩
      map_add' := fun v w => lp.ext (funext fun i => map_add (T i) (v i) (w i))
      map_smul' := fun c v => lp.ext (funext fun i => map_smul (T i) c (v i)) } C fun v => by
    have h1 : ‖(⟨fun i => T i (v i), memℓp_diag T C hT v⟩ : lp G 2)‖ ≤ ‖(C : ℂ) • v‖ := by
      refine lp.norm_mono two_ne_zero fun i => ?_
      rw [lp.coeFn_smul, Pi.smul_apply, norm_smul]
      refine ((T i).le_opNorm _).trans ?_
      gcongr
      simpa using hT i
    refine h1.trans ?_
    rw [norm_smul]
    simp

@[simp]
theorem diagOp_apply (T : ∀ i, G i →L[ℂ] G i) (C : ℝ≥0) (hT : ∀ i, ‖T i‖ ≤ C) (v : lp G 2) (i : ι) :
    diagOp T C hT v i = T i (v i) := rfl

variable [∀ i, CompleteSpace (G i)] {A : Type*} [NonUnitalCStarAlgebra A]

/-- The direct sum of a family of representations. -/
noncomputable def directSumRep (ρ : ∀ i, A →⋆ₙₐ[ℂ] (G i →L[ℂ] G i)) : A →⋆ₙₐ[ℂ] (lp G 2 →L[ℂ] lp G 2) where
  toFun a := diagOp (fun i => ρ i a) ‖a‖₊ fun i => NonUnitalStarAlgHom.norm_apply_le (ρ i) a
  map_smul' c a := ContinuousLinearMap.ext fun v => lp.ext (funext fun i =>
    show ρ i (c • a) (v i) = c • ρ i a (v i) by simp)
  map_zero' := ContinuousLinearMap.ext fun v => lp.ext (funext fun i => show ρ i 0 (v i) = 0 by simp)
  map_add' a b := ContinuousLinearMap.ext fun v => lp.ext (funext fun i =>
    show ρ i (a + b) (v i) = ρ i a (v i) + ρ i b (v i) by simp)
  map_mul' a b := ContinuousLinearMap.ext fun v => lp.ext (funext fun i =>
    show ρ i (a * b) (v i) = ρ i a (ρ i b (v i)) by simp)
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro v w
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun i => ?_
    change ⟪ρ i (star a) (v i), w i⟫_ℂ = ⟪v i, ρ i a (w i)⟫_ℂ
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

@[simp]
theorem directSumRep_apply (ρ : ∀ i, A →⋆ₙₐ[ℂ] (G i →L[ℂ] G i)) (a : A) (v : lp G 2) (i : ι) :
    directSumRep ρ a v i = ρ i a (v i) := rfl

theorem directSumRep_eq_zero {ρ : ∀ i, A →⋆ₙₐ[ℂ] (G i →L[ℂ] G i)} {a : A} (h : directSumRep ρ a = 0) (i : ι) :
    ρ i a = 0 := by
  classical
  ext v
  have h1 := directSumRep_apply ρ a (lp.single 2 i v) i
  rw [h, lp.single_apply_self] at h1
  simpa using h1.symm

end DirectSum

/-! ### Faithful representations -/

/-- Every nonzero element of a unital `C*`-algebra is seen by the representation of some state. -/
theorem exists_state_representation_ne_zero {D : Type u} [CStarAlgebra D] [Nontrivial D] {d : D} (hd : d ≠ 0) :
    ∃ φ : D →ₗ[ℂ] ℂ, IsState φ ∧ φ (star d * d) ≠ 0 := by
  obtain ⟨φ, hφ, h⟩ := exists_norming_state (IsSelfAdjoint.star_mul_self d)
  refine ⟨φ, hφ, ?_⟩
  have h0 : (‖star d * d‖ : ℂ) ≠ 0 := by
    rw [CStarRing.norm_star_mul_self]
    simpa using hd
  rcases h with h | h
  · rwa [h]
  · rw [h]
    exact neg_ne_zero.2 h0

/-- Every `C*`-algebra has a faithful representation on a Hilbert space of the same universe. -/
theorem exists_faithful_representation (A : Type u) [NonUnitalCStarAlgebra A] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), Function.Injective π := by
  choose H i1 i2 i3 ρ ξ hξ h hd using fun φ : {φ : Unitization ℂ A →ₗ[ℂ] ℂ // IsState φ} =>
    exists_cyclic_representation φ.2
  let j : A →⋆ₙₐ[ℂ] Unitization ℂ A := Unitization.inrNonUnitalStarAlgHom ℂ A
  refine ⟨lp H 2, inferInstance, inferInstance, inferInstance,
    directSumRep fun φ => (ρ φ).toNonUnitalStarAlgHom.comp j, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra h0
  have hj : j a ≠ 0 := fun hj => h0 (Unitization.inr_injective (R := ℂ) (by simpa [j] using hj))
  obtain ⟨φ, hφ, hne⟩ := exists_state_representation_ne_zero hj
  have h1 : ρ ⟨φ, hφ⟩ (j a) = 0 := directSumRep_eq_zero ha ⟨φ, hφ⟩
  apply hne
  rw [← h ⟨φ, hφ⟩ (star (j a) * j a), map_mul, h1]
  simp

end SoftSphere.Permanence
