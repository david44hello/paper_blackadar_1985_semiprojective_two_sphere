-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Wedges
public import SoftSphere.Complexes
import Mathlib

@[expose] public section

/-!
# The functions on a finite wedge form a separable algebra
-/

namespace SoftSphere

open Topology

theorem isClosedEmbedding_pair {ι X : Type} [TopologicalSpace ι] [T1Space ι] [TopologicalSpace X] (i : ι) :
    IsClosedEmbedding fun x : X => (i, x) := by
  refine ⟨isEmbedding_prodMkRight i, ?_⟩
  have : Set.range (fun x : X => (i, x)) = Prod.fst ⁻¹' {i} := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [this]
  exact isClosed_singleton.preimage continuous_fst

/-- A finite wedge is the image of finitely many circles, two-spheres and a point. -/
def wedgeCover (k l : ℕ) : (Fin k × OnePoint ℝ) ⊕ (Fin l × OnePoint (EuclideanSpace ℝ (Fin 2))) ⊕ PUnit.{1} → Wedge k l :=
  Sum.elim (fun x => OnePoint.map (fun t => Sum.inl (x.1, t)) x.2)
    (Sum.elim (fun x => OnePoint.map (fun t => Sum.inr (x.1, t)) x.2) fun _ => OnePoint.infty)

theorem continuous_wedgeCover (k l : ℕ) : Continuous (wedgeCover k l) := by
  refine continuous_sum_dom.2 ⟨continuous_prod_of_discrete_left.2 fun i => ?_,
    continuous_sum_dom.2 ⟨continuous_prod_of_discrete_left.2 fun i => ?_, continuous_const⟩⟩
  · have h : IsClosedEmbedding fun t : ℝ => (Sum.inl (i, t) : (Fin k × ℝ) ⊕ (Fin l × EuclideanSpace ℝ (Fin 2))) :=
      IsClosedEmbedding.inl.comp (isClosedEmbedding_pair i)
    exact OnePoint.continuous_map h.continuous (by simpa using h.tendsto_cocompact)
  · have h : IsClosedEmbedding fun t : EuclideanSpace ℝ (Fin 2) =>
        (Sum.inr (i, t) : (Fin k × ℝ) ⊕ (Fin l × EuclideanSpace ℝ (Fin 2))) :=
      IsClosedEmbedding.inr.comp (isClosedEmbedding_pair i)
    exact OnePoint.continuous_map h.continuous (by simpa using h.tendsto_cocompact)

theorem surjective_wedgeCover (k l : ℕ) : Function.Surjective (wedgeCover k l) := by
  intro y
  induction y using OnePoint.rec with
  | infty => exact ⟨Sum.inr (Sum.inr ⟨⟩), rfl⟩
  | coe z =>
    rcases z with ⟨i, t⟩ | ⟨i, t⟩
    · exact ⟨Sum.inl (i, t), rfl⟩
    · exact ⟨Sum.inr (Sum.inl (i, t)), rfl⟩

theorem separableSpace_wedge (k l : ℕ) : TopologicalSpace.SeparableSpace C(Wedge k l, ℂ) := by
  obtain ⟨line⟩ := nonempty_onePoint_real_homeomorph
  have h1 : SecondCountableTopology (OnePoint ℝ) := line.secondCountableTopology
  have h2 : SecondCountableTopology (OnePoint (EuclideanSpace ℝ (Fin 2))) := onePointPlane.secondCountableTopology
  exact separableSpace_continuousMap_of_surjective ⟨_, continuous_wedgeCover k l⟩ (surjective_wedgeCover k l)

end SoftSphere
