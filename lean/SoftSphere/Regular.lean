-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Defs
public import SoftSphere.Permanence
import Mathlib

@[expose] public section

/-!
# The left regular representation, and the diagonal functional on `C*(G) ⊗ C*(G)`
-/

namespace SoftSphere

open scoped TensorProduct InnerProductSpace

universe u

/-- `L` is the left regular representation of `G` on a Hilbert space with the orthonormal basis `b` indexed by `G`. -/
structure IsLeftRegular {G : Type} [Group G] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis G ℂ H) (L : G →* unitary (H →L[ℂ] H)) : Prop where
  apply : ∀ g h, (L g : H →L[ℂ] H) (b h) = b (g * h)

namespace Regular

/-! ### Unitary operators that permute a Hilbert basis -/

section Permutation

variable {ι κ : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Hilbert basis `i ↦ b (σ i)`. -/
noncomputable def reindex (b : HilbertBasis ι ℂ H) (σ : κ ≃ ι) : HilbertBasis κ ℂ H :=
  HilbertBasis.mk (b.orthonormal.comp σ σ.injective) (by rw [σ.surjective.range_comp]; exact b.dense_span.ge)

@[simp]
theorem reindex_apply (b : HilbertBasis ι ℂ H) (σ : κ ≃ ι) (i : κ) : reindex b σ i = b (σ i) :=
  congrFun (HilbertBasis.coe_mk _ _) i

omit [CompleteSpace H] in
/-- Bounded operators that agree on a Hilbert basis are equal. -/
theorem ext_basis (b : HilbertBasis ι ℂ H) {S T : H →L[ℂ] H} (h : ∀ i, S (b i) = T (b i)) : S = T := by
  refine ContinuousLinearMap.ext_on (s := Set.range b) ?_ (by rintro _ ⟨i, rfl⟩; exact h i)
  exact Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span

/-- The unitary operator with `b i ↦ b (σ i)`. -/
noncomputable def permUnitary (b : HilbertBasis ι ℂ H) (σ : Equiv.Perm ι) : unitary (H →L[ℂ] H) :=
  Unitary.linearIsometryEquiv.symm (b.repr.trans (reindex b σ).repr.symm)

@[simp]
theorem permUnitary_apply (b : HilbertBasis ι ℂ H) (σ : Equiv.Perm ι) (i : ι) :
    (permUnitary b σ : H →L[ℂ] H) (b i) = b (σ i) := by
  classical
  change (reindex b σ).repr.symm (b.repr (b i)) = _
  rw [b.repr_self, HilbertBasis.repr_symm_single, reindex_apply]

/-- The permutations of a Hilbert basis act by unitary operators. -/
noncomputable def permRep (b : HilbertBasis ι ℂ H) : Equiv.Perm ι →* unitary (H →L[ℂ] H) where
  toFun := permUnitary b
  map_one' := Subtype.ext (ext_basis b fun i => by simp)
  map_mul' σ τ := Subtype.ext (ext_basis b fun i => by simp)

@[simp]
theorem permRep_apply (b : HilbertBasis ι ℂ H) (σ : Equiv.Perm ι) (i : ι) :
    (permRep b σ : H →L[ℂ] H) (b i) = b (σ i) :=
  permUnitary_apply b σ i

end Permutation

end Regular

open Regular Permanence

theorem exists_leftRegular (G : Type) [Group G] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (b : HilbertBasis G ℂ H) (L : G →* unitary (H →L[ℂ] H)), IsLeftRegular b L := by
  let b₀ : HilbertBasis (ULift.{u} G) ℂ (lp (fun _ : ULift.{u} G => ℂ) 2) := default
  let b := reindex b₀ Equiv.ulift.symm
  exact ⟨lp (fun _ : ULift.{u} G => ℂ) 2, inferInstance, inferInstance, inferInstance, b,
    (permRep b).comp (MulAction.toPermHom G G), ⟨fun g h => permRep_apply b _ h⟩⟩

namespace Regular

/-! ### The functional of the diagonal vector -/

section Diagonal

variable {Γ : Type*} [Fintype Γ] {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The vector `∑ₓ b x ⊗ b x`. -/
noncomputable def diagVector (b : HilbertBasis Γ ℂ K) : K ⊗[ℂ] K := ∑ x, b x ⊗ₜ[ℂ] b x

open Classical in
/-- The diagonal vector counts the points where two maps agree. -/
theorem inner_diagVector (b : HilbertBasis Γ ℂ K) (σ τ : Γ → Γ) :
    ⟪diagVector b, ∑ y, b (σ y) ⊗ₜ[ℂ] b (τ y)⟫_ℂ = ∑ y, if σ y = τ y then 1 else 0 := by
  simp only [diagVector, sum_inner, inner_sum, TensorProduct.inner_tmul, orthonormal_iff_ite.1 b.orthonormal]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (σ y) (fun x _ hx => by rw [ite_eq_right hx, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, one_mul]

theorem norm_diagVector_sq (b : HilbertBasis Γ ℂ K) : ‖diagVector b‖ ^ 2 = Fintype.card Γ := by
  have h : (‖diagVector b‖ : ℂ) ^ 2 = Fintype.card Γ := by
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (diagVector b)).symm.trans ?_
    refine (inner_diagVector b id id).trans ?_
    simp
  exact_mod_cast h

variable [CompleteSpace K] {B : Type u} [NonUnitalCStarAlgebra B]

/-- The functional `x ↦ ⟨ζ, (π ⊗ π)(x) ζ⟩` of the unit vector `ζ` in the direction of the diagonal vector. -/
noncomputable def diagFunctional (b : HilbertBasis Γ ℂ K) (π : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) : B ⊗[ℂ] B →ₗ[ℂ] ℂ where
  toFun x := (Fintype.card Γ : ℂ)⁻¹ * ⟪diagVector b, tensorRep π π x (diagVector b)⟫_ℂ
  map_add' x y := by rw [map_add, add_apply, inner_add_right, mul_add]
  map_smul' c x := by
    rw [map_smul, smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul, mul_left_comm]

theorem diagFunctional_apply (b : HilbertBasis Γ ℂ K) (π : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (x : B ⊗[ℂ] B) :
    diagFunctional b π x = (Fintype.card Γ : ℂ)⁻¹ * ⟪diagVector b, tensorRep π π x (diagVector b)⟫_ℂ := rfl

theorem norm_diagFunctional_le [Nonempty Γ] (b : HilbertBasis Γ ℂ K) (π : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (x : B ⊗[ℂ] B) :
    ‖diagFunctional b π x‖ ≤ minNorm x := by
  have hc : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  refine le_trans ?_ (norm_tensorRep_le_minNorm π π x)
  rw [diagFunctional_apply, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hc]
  calc _ ≤ ‖diagVector b‖ * (‖tensorRep π π x‖ * ‖diagVector b‖) := by
        refine (norm_inner_le_norm (𝕜 := ℂ) (diagVector b) (tensorRep π π x (diagVector b))).trans ?_
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖diagVector b‖ ^ 2 * ‖tensorRep π π x‖ := by ring
    _ = _ := by rw [norm_diagVector_sq]

open Classical in
theorem diagFunctional_tmul (b : HilbertBasis Γ ℂ K) (π : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) {a a' : B} {σ τ : Γ → Γ}
    (ha : ∀ y, π a (b y) = b (σ y)) (ha' : ∀ y, π a' (b y) = b (τ y)) :
    diagFunctional b π (a ⊗ₜ[ℂ] a') = (Fintype.card Γ : ℂ)⁻¹ * ∑ y, if σ y = τ y then 1 else 0 := by
  rw [diagFunctional_apply, ← inner_diagVector b σ τ, tensorRep_tmul]
  congr 2
  rw [diagVector, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [TensorProduct.mapL_tmul, ha, ha']

end Diagonal

open Classical in
/-- A homomorphism `q` to a finite group gives the functional `g ⊗ h ↦ [q g = q h]`. -/
theorem exists_quotient_functional {G Γ : Type} [Group G] [Group Γ] [Finite Γ] (q : G →* Γ)
    {B : Type u} [CStarAlgebra B] {w : G →* unitary B} (hB : IsGroupCStarAlgebra G B w) :
    ∃ φ : B ⊗[ℂ] B →ₗ[ℂ] ℂ, (∀ g h, φ ((w g : B) ⊗ₜ[ℂ] (w h : B)) = if q g = q h then 1 else 0) ∧
      ∀ x, ‖φ x‖ ≤ minNorm x := by
  have := Fintype.ofFinite Γ
  obtain ⟨K, _, _, _, b, L, hL⟩ := exists_leftRegular.{u} Γ
  obtain ⟨π, hπ⟩ := hB.lift (K →L[ℂ] K) (L.comp q)
  have hw : ∀ g y, π.toNonUnitalStarAlgHom (w g : B) (b y) = b (q g * y) := fun g y => by
    rw [← hL.apply]
    exact congrArg (fun T : K →L[ℂ] K => T (b y)) (hπ g)
  refine ⟨diagFunctional b π.toNonUnitalStarAlgHom, fun g h => ?_, norm_diagFunctional_le b _⟩
  rw [diagFunctional_tmul b _ (hw g) (hw h)]
  by_cases hgh : q g = q h <;> simp [hgh]

/-! ### Limits of functionals -/

/-- Pointwise bounded linear functionals have a pointwise limit along an ultrafilter. -/
theorem exists_limit_functional {ι V : Type*} [AddCommGroup V] [Module ℂ V] (U : Ultrafilter ι)
    (φ : ι → V →ₗ[ℂ] ℂ) (N : V → ℝ) (hφ : ∀ i x, ‖φ i x‖ ≤ N x) :
    ∃ ψ : V →ₗ[ℂ] ℂ, (∀ x, Filter.Tendsto (fun i => φ i x) U (nhds (ψ x))) ∧ ∀ x, ‖ψ x‖ ≤ N x := by
  have key : ∀ x, ∃ z ∈ Metric.closedBall (0 : ℂ) (N x), Filter.Tendsto (fun i => φ i x) U (nhds z) := fun x =>
    (isCompact_closedBall (0 : ℂ) (N x)).ultrafilter_le_nhds' (U.map fun i => φ i x)
      (Ultrafilter.mem_map.2 (Filter.univ_mem' fun i => mem_closedBall_zero_iff.2 (hφ i x)))
  choose ψ hψ ht using key
  refine ⟨{ toFun := ψ, map_add' := fun x y => ?_, map_smul' := fun c x => ?_ }, ht,
    fun x => mem_closedBall_zero_iff.1 (hψ x)⟩
  · refine tendsto_nhds_unique (ht (x + y)) ?_
    simpa only [map_add] using (ht x).add (ht y)
  · refine tendsto_nhds_unique (ht (c • x)) ?_
    simpa only [map_smul, RingHom.id_apply] using (ht x).const_smul c

end Regular

open Classical in
/-- For a residually finite group the functional `g ⊗ h ↦ [g = h]` is bounded for the minimal norm on `C*(G) ⊗ C*(G)`. -/
theorem exists_diagonal_functional {G : Type} [Group G]
    (hG : ∀ F : Finset G, ∃ (Γ : Type) (_ : Group Γ) (_ : Finite Γ) (q : G →* Γ), ∀ g ∈ F, q g = 1 → g = 1)
    {B : Type u} [CStarAlgebra B] {w : G →* unitary B} (hB : IsGroupCStarAlgebra G B w) :
    ∃ φ : B ⊗[ℂ] B →ₗ[ℂ] ℂ, (∀ g h, φ ((w g : B) ⊗ₜ[ℂ] (w h : B)) = if g = h then 1 else 0) ∧
      ∀ x, ‖φ x‖ ≤ minNorm x := by
  choose Γ _ _ q hq using hG
  choose φ hφ hN using fun F => exists_quotient_functional (q F) hB
  obtain ⟨ψ, hψ, hψN⟩ := exists_limit_functional (Ultrafilter.of Filter.atTop) φ minNorm hN
  refine ⟨ψ, fun g h => tendsto_nhds_unique (hψ _) (tendsto_const_nhds.congr' ?_), hψN⟩
  filter_upwards [Ultrafilter.of_le Filter.atTop (Filter.mem_atTop {g⁻¹ * h})] with F hF
  have hgh : q F g = q F h ↔ g = h := by
    refine ⟨fun h1 => ?_, congrArg _⟩
    refine inv_mul_eq_one.1 (hq F (g⁻¹ * h) (hF (Finset.mem_singleton_self _)) ?_)
    rw [map_mul, map_inv, h1, inv_mul_cancel]
  rw [hφ, if_congr hgh rfl rfl]

end SoftSphere
