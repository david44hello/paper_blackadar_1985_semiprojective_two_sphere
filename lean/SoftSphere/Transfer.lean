-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.System
public import SoftSphere.Defs
import Mathlib

@[expose] public section

/-!
# Strong shape systems: isomorphism, semiprojective algebras, the scalars
-/

namespace SoftSphere

universe u

theorem trans_id {A : Type u} [NonUnitalCStarAlgebra A] (n k : ℕ) (b : A) :
    trans (B := fun _ => A) (fun _ => NonUnitalStarAlgHom.id ℂ A) n k b = b := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- A separable semiprojective algebra has a strong shape system, the constant one. -/
theorem HasStrongShapeSystem.of_isSemiprojective {A : Type u} [NonUnitalCStarAlgebra A]
    [TopologicalSpace.SeparableSpace A] (hA : IsSemiprojective A) : HasStrongShapeSystem A := by
  refine ⟨fun _ => A, fun _ => inferInstance, fun _ => NonUnitalStarAlgHom.id ℂ A,
    fun _ => NonUnitalStarAlgHom.id ℂ A, fun _ => inferInstance, fun _ => hA, ⟨fun _ => rfl, ?_, fun n b => ?_⟩⟩
  · have h : (⋃ _ : ℕ, Set.range (NonUnitalStarAlgHom.id ℂ A)) = Set.univ :=
      Set.eq_univ_of_forall fun a => Set.mem_iUnion.mpr ⟨0, a, rfl⟩
    rw [h]
    exact dense_univ
  · simp only [trans_id]
    exact tendsto_const_nhds

/-- A strong shape system passes along an isomorphism. -/
theorem HasStrongShapeSystem.of_equiv {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) (hA : HasStrongShapeSystem A) : HasStrongShapeSystem B := by
  obtain ⟨D, _, f, g, hsep, hsemi, hlim⟩ := hA
  let ε : A →⋆ₙₐ[ℂ] B :=
    { toFun := e
      map_smul' := fun r a => map_smul e r a
      map_zero' := map_zero e
      map_add' := map_add e
      map_mul' := map_mul e
      map_star' := map_star e }
  have hiso : Isometry ε := NonUnitalStarAlgHom.isometry ε e.injective
  refine ⟨D, _, f, fun n => ε.comp (g n), hsep, hsemi, ⟨fun n => ?_, ?_, fun n b => ?_⟩⟩
  · rw [NonUnitalStarAlgHom.comp_assoc, hlim.comm n]
  · have h := (e.surjective.denseRange : DenseRange ε).dense_image hiso.continuous hlim.dense
    rw [Set.image_iUnion] at h
    simp only [← Set.range_comp] at h
    exact h
  · have h : ‖(ε.comp (g n)) b‖ = ‖g n b‖ := hiso.norm_map_of_map_zero (map_zero ε) (g n b)
    rw [h]
    exact hlim.norm n b

theorem isSemiprojective_of_subsingleton {A : Type u} [NonUnitalCStarAlgebra A] [Subsingleton A] :
    IsSemiprojective A := by
  intro C Q _ _ Qn _ π πn hπ hπn hmono hcl σ
  have h : IsSystem π πn := ⟨hπ, hπn, hmono, hcl⟩
  refine ⟨0, 0, fun a c hc => ?_⟩
  rw [Subsingleton.elim a 0, map_zero] at hc ⊢
  exact h.map_eq_zero hc

/-- The zero algebra has a strong shape system. -/
theorem HasStrongShapeSystem.of_subsingleton {A : Type u} [NonUnitalCStarAlgebra A] [Subsingleton A] :
    HasStrongShapeSystem A :=
  .of_isSemiprojective isSemiprojective_of_subsingleton

/-- The `*`-homomorphism `z ↦ z • p` from the scalars given by a projection `p`. -/
def scalarHom {B : Type*} [NonUnitalCStarAlgebra B] {p : B} (hp : IsStarProjection p) : ℂ →⋆ₙₐ[ℂ] B where
  toFun z := z • p
  map_smul' r z := by rw [MonoidHom.id_apply, smul_assoc]
  map_zero' := zero_smul ℂ p
  map_add' y z := add_smul y z p
  map_mul' y z := by rw [smul_mul_smul_comm, hp.isIdempotentElem.eq]
  map_star' z := by rw [star_smul, hp.isSelfAdjoint.star_eq]

theorem scalarHom_apply {B : Type*} [NonUnitalCStarAlgebra B] {p : B} (hp : IsStarProjection p) (z : ℂ) :
    scalarHom hp z = z • p := rfl

/-- The complex numbers are semiprojective. -/
theorem isSemiprojective_complex : IsSemiprojective ℂ := by
  intro C Q _ _ Qn _ π πn hπ hπn hmono hcl σ
  have h : IsSystem π πn := ⟨hπ, hπn, hmono, hcl⟩
  have he : IsStarProjection (σ 1) := (IsStarProjection.one ℂ).map σ
  obtain ⟨f, hf, hev⟩ := h.exists_projection he
  obtain ⟨m, hm⟩ := hev.exists
  refine ⟨m, scalarHom hm, fun a c hc => ?_⟩
  rw [scalarHom_apply, ← map_smul] at hc
  rw [h.map_eq hc, map_smul, hf, ← map_smul, smul_eq_mul, mul_one]

/-- A homotopy of maps `X → Y` gives a homotopy of the homomorphisms `C(Y) → C(X)`. -/
theorem homotopic_comp {X Y : Type u} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {u v : C(X, Y)} (H : u.Homotopic v) {φ ψ : C(Y, ℂ) →⋆ₙₐ[ℂ] C(X, ℂ)}
    (hφ : ∀ a, φ a = a.comp u) (hψ : ∀ a, ψ a = a.comp v) : Homotopic φ ψ := by
  obtain ⟨H⟩ := H
  refine ⟨{ toFun := fun a => (a.comp H.toContinuousMap).curry
            map_smul' := fun _ _ => rfl
            map_zero' := rfl
            map_add' := fun _ _ => rfl
            map_mul' := fun _ _ => rfl
            map_star' := fun _ => rfl }, fun a => ?_, fun a => ?_⟩
  · rw [hφ]
    exact ContinuousMap.ext fun x => congrArg a (H.map_zero_left x)
  · rw [hψ]
    exact ContinuousMap.ext fun x => congrArg a (H.map_one_left x)

/-- Homotopy equivalent compact spaces have homotopy equivalent algebras of continuous functions. -/
theorem homotopyEquivalent_continuousMap {X Y : Type u} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) : HomotopyEquivalent C(X, ℂ) C(Y, ℂ) :=
  ⟨(ContinuousMap.compStarAlgHom' ℂ ℂ e.invFun).toNonUnitalStarAlgHom,
    (ContinuousMap.compStarAlgHom' ℂ ℂ e.toFun).toNonUnitalStarAlgHom,
    homotopic_comp e.left_inv (fun _ => rfl) (fun _ => rfl),
    homotopic_comp e.right_inv (fun _ => rfl) (fun _ => rfl)⟩

end SoftSphere
