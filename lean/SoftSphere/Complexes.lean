-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Transfer
import Mathlib

@[expose] public section

/-!
# Finite CW complexes: separability, components, assembly
-/

namespace SoftSphere

/-! ### Separability -/

/-- A continuous image `X` of a second countable compact space has a separable algebra of continuous functions:
composition with the surjection embeds `C(X)` isometrically into a second countable space. -/
theorem separableSpace_continuousMap_of_surjective {Z X : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [T2Space Z] [SecondCountableTopology Z] [TopologicalSpace X] [CompactSpace X] (p : C(Z, X))
    (hp : Function.Surjective p) : TopologicalSpace.SeparableSpace C(X, ℂ) := by
  have hiso : Isometry fun f : C(X, ℂ) => f.comp p := by
    refine Isometry.of_dist_eq fun f g => le_antisymm ?_ ?_
    · exact (ContinuousMap.dist_le dist_nonneg).2 fun z => ContinuousMap.dist_apply_le_dist (f := f) (g := g) (p z)
    · refine (ContinuousMap.dist_le dist_nonneg).2 fun x => ?_
      obtain ⟨z, rfl⟩ := hp x
      exact ContinuousMap.dist_apply_le_dist (f := f.comp p) (g := g.comp p) z
  have : SecondCountableTopology C(X, ℂ) := hiso.isEmbedding.secondCountableTopology
  infer_instance

/-! ### Finite products -/

/-- A product over `Fin (n + 1)` is the product of the first factor and of the others. -/
noncomputable def piFinSuccEquiv {n : ℕ} (A : Fin (n + 1) → Type) [∀ i, NonUnitalCStarAlgebra (A i)] :
    (A 0 × ∀ i : Fin n, A i.succ) ≃⋆ₐ[ℂ] ∀ i, A i where
  toFun x := Fin.cons x.1 x.2
  invFun y := (y 0, fun i => y i.succ)
  left_inv x := by simp
  right_inv y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_mul' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_star' x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- If strong shape systems pass to products of two separable algebras, then they pass to finite products. -/
theorem hasStrongShapeSystem_pi
    (sum : ∀ (A B : Type) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [TopologicalSpace.SeparableSpace A]
      [TopologicalSpace.SeparableSpace B], HasStrongShapeSystem A → HasStrongShapeSystem B →
        HasStrongShapeSystem (A × B)) :
    ∀ (n : ℕ) (A : Fin n → Type) [∀ i, NonUnitalCStarAlgebra (A i)] [∀ i, TopologicalSpace.SeparableSpace (A i)],
      (∀ i, HasStrongShapeSystem (A i)) → HasStrongShapeSystem (∀ i, A i)
  | 0, _, _, _, _ => HasStrongShapeSystem.of_subsingleton
  | n + 1, A, _, _, hA =>
    HasStrongShapeSystem.of_equiv (piFinSuccEquiv A)
      (sum _ _ (hA 0) (hasStrongShapeSystem_pi sum n (fun i => A i.succ) fun i => hA i.succ))

/-! ### Partitions into open sets -/

section

variable {X ι : Type*} [TopologicalSpace X] (S : ι → Set X)

/-- The restrictions of a continuous function to the sets of a family. -/
noncomputable def restrictPi : C(X, ℂ) →⋆ₐ[ℂ] ∀ i, C(S i, ℂ) where
  toFun f i := f.restrict (S i)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

variable {S}

/-- Continuous functions on the members of a partition into open sets glue in exactly one way. -/
theorem bijective_restrictPi (hS : ∀ i, IsOpen (S i)) (hcover : ∀ x, ∃ i, x ∈ S i)
    (hdisj : ∀ i j x, x ∈ S i → x ∈ S j → i = j) : Function.Bijective (restrictPi S) := by
  refine ⟨fun f g hfg => ?_, fun φ => ?_⟩
  · ext x
    obtain ⟨i, hi⟩ := hcover x
    exact DFunLike.congr_fun (congrFun hfg i) (⟨x, hi⟩ : S i)
  · have hφ : ∀ (i j) (x : X) (hxi : x ∈ S i) (hxj : x ∈ S j), φ i ⟨x, hxi⟩ = φ j ⟨x, hxj⟩ := by
      intro i j x hxi hxj
      obtain rfl := hdisj i j x hxi hxj
      rfl
    refine ⟨ContinuousMap.liftCover S φ hφ fun x => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hcover x
      exact ⟨i, (hS i).mem_nhds hi⟩
    · funext i
      exact ContinuousMap.liftCover_restrict

end

section

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Topology.CWComplex (Set.univ : Set X)]
    [Topology.RelCWComplex.Finite (Set.univ : Set X)]

open Topology Metric

omit [T2Space X] [CompactSpace X] [Topology.RelCWComplex.Finite (Set.univ : Set X)] in
/-- Every point lies in the image of a closed ball under a characteristic map. -/
theorem exists_map_eq (x : X) : ∃ (e : Σ n, RelCWComplex.cell (Set.univ : Set X) n)
    (b : closedBall (0 : Fin e.1 → ℝ) 1), RelCWComplex.map e.1 e.2 b = x := by
  have hx : x ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (Set.univ : Set X) n), RelCWComplex.closedCell n j := by
    rw [CWComplex.union]
    trivial
  simp only [Set.mem_iUnion] at hx
  obtain ⟨n, j, b, hb, rfl⟩ := hx
  exact ⟨⟨n, j⟩, ⟨b, hb⟩, rfl⟩

variable (X) in
/-- The characteristic maps together, on the disjoint union of the closed balls. -/
noncomputable def charMap :
    C(Σ e : Σ n, RelCWComplex.cell (Set.univ : Set X) n, closedBall (0 : Fin e.1 → ℝ) 1, X) where
  toFun z := RelCWComplex.map z.1.1 z.1.2 z.2
  continuous_toFun := continuous_sigma fun e =>
    continuousOn_iff_continuous_domRestrict.1 (RelCWComplex.continuousOn e.1 e.2)

omit [T2Space X] [CompactSpace X] [Topology.RelCWComplex.Finite (Set.univ : Set X)] in
theorem surjective_charMap : Function.Surjective (charMap X) := fun x => by
  obtain ⟨e, b, h⟩ := exists_map_eq x
  exact ⟨⟨e, b⟩, h⟩

set_option linter.unusedSectionVars false in
/-- A finite CW complex has finitely many components. -/
theorem finite_connectedComponents : Finite (ConnectedComponents X) := by
  have : Finite (Σ n, RelCWComplex.cell (Set.univ : Set X) n) := RelCWComplex.finite_cells_of_finite
  let z : ∀ e : Σ n, RelCWComplex.cell (Set.univ : Set X) n, closedBall (0 : Fin e.1 → ℝ) 1 :=
    fun e => ⟨0, by simp⟩
  refine Finite.of_surjective
    (fun e : Σ n, RelCWComplex.cell (Set.univ : Set X) n => (charMap X ⟨e, z e⟩ : ConnectedComponents X))
    fun c => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨⟨e, b⟩, rfl⟩ := surjective_charMap x
  refine ⟨e, ConnectedComponents.coe_eq_coe'.2 ?_⟩
  have : PreconnectedSpace (closedBall (0 : Fin e.1 → ℝ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  have hrange : IsPreconnected (Set.range fun b' : closedBall (0 : Fin e.1 → ℝ) 1 => charMap X ⟨e, b'⟩) :=
    isPreconnected_range ((charMap X).continuous.comp continuous_sigmaMk)
  exact hrange.subset_connectedComponent (Set.mem_range_self b) (Set.mem_range_self (z e))

set_option linter.unusedSectionVars false in
/-- The continuous functions on a finite CW complex form a separable algebra. -/
theorem separableSpace_continuousMap : TopologicalSpace.SeparableSpace C(X, ℂ) := by
  have : Finite (Σ n, RelCWComplex.cell (Set.univ : Set X) n) := RelCWComplex.finite_cells_of_finite
  have : ∀ e : Σ n, RelCWComplex.cell (Set.univ : Set X) n, CompactSpace (closedBall (0 : Fin e.1 → ℝ) 1) :=
    fun e => isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  exact separableSpace_continuousMap_of_surjective (charMap X) surjective_charMap

/-- If every component of a finite CW complex `X` is homotopy equivalent to a compact space `Y` such that `C(Y)` is separable
and has a strong shape system, then `C(X)` has one. The hypotheses `homotopy` and `sum` are the results that the paper
cites. -/
theorem hasStrongShapeSystem_of_components
    (homotopy : ∀ (A B : Type) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [TopologicalSpace.SeparableSpace A]
      [TopologicalSpace.SeparableSpace B], HomotopyEquivalent A B → HasStrongShapeSystem A → HasStrongShapeSystem B)
    (sum : ∀ (A B : Type) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [TopologicalSpace.SeparableSpace A]
      [TopologicalSpace.SeparableSpace B], HasStrongShapeSystem A → HasStrongShapeSystem B →
        HasStrongShapeSystem (A × B))
    (hX : ∀ x : X, ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y),
      Nonempty (ContinuousMap.HomotopyEquiv (connectedComponent x) Y) ∧ TopologicalSpace.SeparableSpace C(Y, ℂ) ∧
        HasStrongShapeSystem C(Y, ℂ)) :
    HasStrongShapeSystem C(X, ℂ) := by
  have : Finite (ConnectedComponents X) := finite_connectedComponents
  have : TopologicalSpace.SeparableSpace C(X, ℂ) := separableSpace_continuousMap
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents X)
  -- the components, numbered by `Fin n`
  let r : Fin n → X := fun i => Function.surjInv ConnectedComponents.surjective_coe (e.symm i)
  have hr : ∀ i, (r i : ConnectedComponents X) = e.symm i := fun i => Function.surjInv_eq _ _
  let S : Fin n → Set X := fun i => connectedComponent (r i)
  have hmem : ∀ i x, x ∈ S i ↔ e x = i := fun i x => by
    rw [← ConnectedComponents.coe_eq_coe', hr, Equiv.eq_symm_apply]
  have hopen : ∀ i, IsOpen (S i) := fun i => ConnectedComponents.discreteTopology_iff.1 inferInstance (r i)
  have hbij : Function.Bijective (restrictPi S) := bijective_restrictPi hopen (fun x => ⟨e x, (hmem _ _).2 rfl⟩)
    fun i j x hi hj => ((hmem i x).1 hi).symm.trans ((hmem j x).1 hj)
  have hcompact : ∀ i, CompactSpace (S i) := fun i =>
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have hsep : ∀ i, TopologicalSpace.SeparableSpace C(S i, ℂ) := fun i =>
    ((Function.surjective_eval i).comp hbij.surjective).denseRange.separableSpace
      (ContinuousMap.continuous_restrict (S i))
  have hshape : ∀ i, HasStrongShapeSystem C(S i, ℂ) := fun i => by
    obtain ⟨Y, _, _, ⟨h⟩, hY, hYs⟩ := hX (r i)
    exact homotopy _ _ (homotopyEquivalent_continuousMap h.symm) hYs
  exact HasStrongShapeSystem.of_equiv (StarAlgEquiv.ofBijective (restrictPi S) hbij).symm
    (hasStrongShapeSystem_pi sum n (fun i => C(S i, ℂ)) hshape)

end

end SoftSphere
