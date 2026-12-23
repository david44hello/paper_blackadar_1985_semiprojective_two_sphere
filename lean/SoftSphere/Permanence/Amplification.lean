-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Permanence.MinNorm
import Mathlib

@[expose] public section

/-!
# The minimal norm is computed by a faithful representation of the first factor
-/

namespace SoftSphere.Permanence

open scoped TensorProduct InnerProductSpace ENNReal NNReal

universe u

/-! ### Matrices of operators -/

section Amplification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : Type*} [Fintype n]

/-- The operator on `Hⁿ` of a matrix of operators on `H`. -/
noncomputable def matrixOp (T : n → n → H →L[ℂ] H) : PiLp 2 (fun _ : n => H) →L[ℂ] PiLp 2 (fun _ : n => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : n => H)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun r => ∑ s, T r s ∘L PiLp.proj 2 (fun _ : n => H) s)

@[simp]
theorem matrixOp_apply (T : n → n → H →L[ℂ] H) (v : PiLp 2 (fun _ : n => H)) (r : n) :
    matrixOp T v r = ∑ s, T r s (v s) := by
  simp [matrixOp]

variable [CompleteSpace H] {A : Type*} [NonUnitalCStarAlgebra A]

/-- The representation of `Mₙ(A)` on `Hⁿ` given by a representation of `A` on `H`. -/
noncomputable def ampRep (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    CStarMatrix n n A →⋆ₙₐ[ℂ] (PiLp 2 (fun _ : n => H) →L[ℂ] PiLp 2 (fun _ : n => H)) where
  toFun X := matrixOp fun r s => π (X r s)
  map_smul' c X := by ext v r; simp [Finset.smul_sum]
  map_zero' := by ext v r; simp
  map_add' X Y := by ext v r; simp [Finset.sum_add_distrib]
  map_mul' X Y := by
    ext v r
    simp only [matrixOp_apply, CStarMatrix.mul_apply, map_sum, map_mul, sum_apply,
      mul_apply_eq_comp]
    exact Finset.sum_comm
  map_star' X := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro v w
    simp only [PiLp.inner_apply, matrixOp_apply, CStarMatrix.star_apply, map_star, sum_inner, inner_sum,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    exact Finset.sum_comm

@[simp]
theorem ampRep_apply (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (X : CStarMatrix n n A) (v : PiLp 2 (fun _ : n => H)) (r : n) :
    ampRep π X v r = ∑ s, π (X r s) (v s) := by
  simp [ampRep]

theorem ampRep_injective {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) :
    Function.Injective (ampRep (n := n) π) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro X hX
  ext r s
  refine (map_eq_zero_iff π hπ).1 ?_
  ext v
  have h := ampRep_apply π X (WithLp.toLp 2 (Pi.single s v)) r
  rw [hX, Finset.sum_eq_single s] at h
  · simpa using h.symm
  · intro t _ ht
    simp [ht]
  · simp

end Amplification

/-- The amplification of any representation is dominated by the amplification of a faithful one. -/
theorem norm_ampRep_le {A H H' n : Type*} [NonUnitalCStarAlgebra A] [Fintype n]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {σ : A →⋆ₙₐ[ℂ] (H' →L[ℂ] H')} (hσ : Function.Injective σ) (X : CStarMatrix n n A) :
    ‖ampRep π X‖ ≤ ‖ampRep σ X‖ := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  rw [NonUnitalStarAlgHom.norm_map (ampRep σ) (ampRep_injective hσ) X]
  exact NonUnitalStarAlgHom.norm_apply_le (ampRep π) X

/-! ### Matrix coefficients in the second factor -/

section Coefficients

variable {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {n : Type*} [Fintype n]

/-- The functional `b ↦ ⟨η, ρ(b) ζ⟩`. -/
noncomputable def vectorFunctional (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (η ζ : K) : B →ₗ[ℂ] ℂ where
  toFun b := ⟪η, ρ b ζ⟫_ℂ
  map_add' b c := by simp
  map_smul' c b := by simp

/-- The matrix over `A` with entries `∑ᵢ ⟨e r, ρ(bᵢ) e s⟩ aᵢ`, for `x = ∑ᵢ aᵢ ⊗ bᵢ`. -/
noncomputable def coeffMatrix (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (e : n → K) (x : A ⊗[ℂ] B) : CStarMatrix n n A :=
  CStarMatrix.ofMatrix fun r s =>
    TensorProduct.rid ℂ A (LinearMap.lTensor A (vectorFunctional ρ (e r) (e s)) x)

omit [Fintype n] in
theorem coeffMatrix_apply (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (e : n → K) (x : A ⊗[ℂ] B) (r s : n) :
    coeffMatrix ρ e x r s = TensorProduct.rid ℂ A (LinearMap.lTensor A (vectorFunctional ρ (e r) (e s)) x) := rfl

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The vector `∑ₛ v s ⊗ e s`. -/
noncomputable def tensorVector (e : n → K) (v : PiLp 2 (fun _ : n => H)) : H ⊗[ℂ] K := ∑ s, v s ⊗ₜ[ℂ] e s

omit [CompleteSpace H] [CompleteSpace K] in
theorem norm_tensorVector {e : n → K} (he : Orthonormal ℂ e) (v : PiLp 2 (fun _ : n => H)) :
    ‖tensorVector e v‖ = ‖v‖ := by
  classical
  have h : (‖tensorVector e v‖ : ℂ) ^ 2 = ∑ s, (‖v s‖ : ℂ) ^ 2 := by
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (tensorVector e v)).symm.trans ?_
    simp only [tensorVector, sum_inner, inner_sum, TensorProduct.inner_tmul, orthonormal_iff_ite.1 he]
    simp
  have h' : ‖tensorVector e v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h'

/-- The matrix coefficients of `(π ⊗ ρ)(x)` are those of the amplification of `π` at the coefficient matrix. -/
theorem inner_tensorRep (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (e : n → K) (x : A ⊗[ℂ] B)
    (w v : PiLp 2 (fun _ : n => H)) :
    ⟪tensorVector e w, tensorRep π ρ x (tensorVector e v)⟫_ℂ = ⟪w, ampRep π (coeffMatrix ρ e x) v⟫_ℂ := by
  simp only [PiLp.inner_apply, ampRep_apply, coeffMatrix_apply, inner_sum]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [inner_add_right, Finset.sum_add_distrib, hx, hy]
  | tmul a b =>
    simp only [tensorRep_tmul, tensorVector, map_sum, TensorProduct.mapL_tmul, sum_inner, inner_sum,
      TensorProduct.inner_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul,
      smul_apply, inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [mul_comm]
    rfl

omit [CompleteSpace H] [CompleteSpace K] in
/-- Two vectors of `H ⊗ K` are of the form `∑ₛ v s ⊗ e s` for one finite orthonormal family `e`. -/
theorem exists_tensorVector (z w : H ⊗[ℂ] K) :
    ∃ (m : ℕ) (e : Fin m → K), Orthonormal ℂ e ∧ (∃ v, tensorVector e v = z) ∧ ∃ v, tensorVector e v = w := by
  obtain ⟨N, hN, hs⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite {z, w} (Set.toFinite _)
  let b := stdOrthonormalBasis ℂ N
  have key : ∀ y : H ⊗[ℂ] N, ∃ v : PiLp 2 (fun _ : Fin (Module.finrank ℂ N) => H),
      tensorVector (fun i => (b i : K)) v = N.subtype.lTensor H y := fun y => by
    induction y using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨v, hv⟩ := hx
      obtain ⟨v', hv'⟩ := hy
      refine ⟨v + v', ?_⟩
      rw [map_add, ← hv, ← hv']
      simp [tensorVector, TensorProduct.add_tmul, Finset.sum_add_distrib]
    | tmul h k =>
      refine ⟨WithLp.toLp 2 fun i => ⟪b i, k⟫_ℂ • h, ?_⟩
      rw [LinearMap.lTensor_tmul]
      nth_rw 2 [← b.sum_repr' k]
      simp [tensorVector, TensorProduct.smul_tmul, TensorProduct.tmul_sum]
  refine ⟨_, fun i => (b i : K), b.orthonormal.comp_linearIsometry N.subtypeₗᵢ, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hs (Set.mem_insert z {w})
    obtain ⟨v, hv⟩ := key y
    exact ⟨v, hv.trans hy⟩
  · obtain ⟨y, hy⟩ := hs (Set.mem_insert_of_mem z rfl)
    obtain ⟨v, hv⟩ := key y
    exact ⟨v, hv.trans hy⟩

theorem norm_ampRep_coeffMatrix_le (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) {e : n → K}
    (he : Orthonormal ℂ e) (x : A ⊗[ℂ] B) : ‖ampRep π (coeffMatrix ρ e x)‖ ≤ ‖tensorRep π ρ x‖ := by
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le (𝕜 := ℂ) (ContinuousLinearMap.opNorm_nonneg _) fun v w hv hw => ?_
  rw [inner_re_symm, ← inner_tensorRep]
  have h := norm_inner_le_norm (𝕜 := ℂ) (tensorVector e w) (tensorRep π ρ x (tensorVector e v))
  refine (Complex.re_le_norm _).trans (h.trans ?_)
  rw [norm_tensorVector he, hw, one_mul]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_tensorVector he, hv, mul_one]

end Coefficients

/-- The spatial norm of `x` is computed by any faithful representation of the first factor. -/
theorem norm_tensorRep_le_of_injective {A B H H' K : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {σ : A →⋆ₙₐ[ℂ] (H' →L[ℂ] H')} (hσ : Function.Injective σ)
    (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (x : A ⊗[ℂ] B) : ‖tensorRep π ρ x‖ ≤ ‖tensorRep σ ρ x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun z => ?_
  obtain ⟨m, e, he, ⟨v, hv⟩, w, hw⟩ := exists_tensorVector z (tensorRep π ρ x z)
  have h1 : ‖tensorRep π ρ x z‖ ^ 2 ≤ ‖tensorRep π ρ x z‖ * (‖tensorRep σ ρ x‖ * ‖z‖) := by
    calc ‖tensorRep π ρ x z‖ ^ 2 = ‖⟪tensorRep π ρ x z, tensorRep π ρ x z⟫_ℂ‖ := by
          have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (tensorRep π ρ x z)
          refine Eq.trans ?_ (congrArg norm h).symm
          simp
      _ = ‖⟪w, ampRep π (coeffMatrix ρ e x) v⟫_ℂ‖ := by
          rw [← inner_tensorRep, hw, hv]
      _ ≤ ‖w‖ * (‖ampRep π (coeffMatrix ρ e x)‖ * ‖v‖) := by
          refine (norm_inner_le_norm _ _).trans ?_
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖w‖ * (‖tensorRep σ ρ x‖ * ‖v‖) := by
          gcongr
          exact (norm_ampRep_le π hσ _).trans (norm_ampRep_coeffMatrix_le σ ρ he x)
      _ = _ := by rw [← norm_tensorVector he w, ← norm_tensorVector he v, hw, hv]
  rcases (norm_nonneg (tensorRep π ρ x z)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · rw [pow_two] at h1
    exact le_of_mul_le_mul_left h1 h0

end SoftSphere.Permanence
