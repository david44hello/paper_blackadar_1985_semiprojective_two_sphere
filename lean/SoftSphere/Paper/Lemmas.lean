-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Paper.Statements
public import SoftSphere.Defs.Lifting
public import SoftSphere.Homotopy
public import SoftSphere.Ranks
import Mathlib

@[expose] public section

/-!
# Numbered results of Sections 2, 4 and 5, and the two tensor norms
-/

namespace SoftSphere

open scoped TensorProduct InnerProductSpace

universe u

/-- The minimal norm is a genuine supremum: the set in its definition is not empty and bounded. -/
theorem minNorm_isLUB {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (x : A ⊗[ℂ] B) :
    IsLUB {r : ℝ | ∃ (H K : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)), r = ‖tensorRep π ρ x‖} (minNorm x) := by
  obtain ⟨M, hM⟩ := Permanence.exists_norm_tensorRep_le x
  refine isLUB_csSup ⟨_, PUnit, PUnit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, 0, 0, rfl⟩ ⟨M, ?_⟩
  rintro r ⟨H, K, _, _, _, _, _, _, π, ρ, rfl⟩
  exact hM H K π ρ

/-- The maximal norm is a genuine supremum: the set in its definition is not empty and bounded. -/
theorem maxNorm_isLUB {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (x : A ⊗[ℂ] B) :
    IsLUB {r : ℝ | ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)),
      (∀ a b, Commute (π a) (ρ b)) ∧ r = ‖productRep π ρ x‖} (maxNorm x) := by
  obtain ⟨M, hM⟩ := Nuclear.exists_norm_productRep_le x
  refine isLUB_csSup ⟨_, PUnit, inferInstance, inferInstance, inferInstance, 0, 0, fun _ _ => Commute.zero_left _, rfl⟩
    ⟨M, ?_⟩
  rintro r ⟨H, _, _, _, π, ρ, -, rfl⟩
  exact hM H π ρ

/-- Lemma 2.1, first sentence. `C(S²)` with the Bott projection is the soft sphere at level zero. -/
theorem lemma_2_1_sphere : IsSoftSphere 0 C(TwoSphere, ℂ) bott := isSoftSphere_bott

/-- Lemma 2.1, second sentence. If the levels decrease to zero, then the canonical maps are surjective and the limit is
`C(S²)`. -/
theorem lemma_2_1_limit {δ : ℕ → ℝ} (hanti : Antitone δ) (hlim : Filter.Tendsto δ Filter.atTop (nhds 0))
    (S : ℕ → Type) [∀ n, CStarAlgebra (S n)] (p : ∀ n, Matrix (Fin 2) (Fin 2) (S n))
    (hS : ∀ n, IsSoftSphere (δ n) (S n) (p n)) :
    ∃ (f : ∀ n, S n →⋆ₐ[ℂ] S (n + 1)) (g : ∀ n, S n →⋆ₐ[ℂ] C(TwoSphere, ℂ)),
      (∀ n i j, f n (p n i j) = p (n + 1) i j) ∧ (∀ n i j, g n (p n i j) = bott i j) ∧
      (∀ n, Function.Surjective (f n)) ∧ (∀ n, Function.Surjective (g n)) ∧
      IsCStarLimit (fun n => (f n).toNonUnitalStarAlgHom) (fun n => (g n).toNonUnitalStarAlgHom) :=
  exists_isCStarLimit hanti hlim S p hS

/-- Theorem 4.2. The ideal is the kernel of `π`, and `‖μ(p) + I‖` is the norm of the image of `μ(p)`. The constant `κ` depends
on `δ` only. -/
theorem theorem_4_2 {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (hc : ∀ n : ℕ, (n : ℝ) * δ ≠ 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (C Q : Type u) [CStarAlgebra C] [CStarAlgebra Q] (π : C →⋆ₐ[ℂ] Q)
      (p : Matrix (Fin 2) (Fin 2) C), IsStarProjection p → ‖mu p‖ ≤ δ + κ → ‖mu (p.map π)‖ ≤ δ →
      ∃ p' : Matrix (Fin 2) (Fin 2) C, IsStarProjection p' ∧ p'.map π = p.map π ∧ ‖mu p'‖ ≤ δ :=
  exists_lift h0 h1 hc

/-- Proposition 4.3. Between two neighbouring critical levels the canonical surjection `S_δ → S_δ'` is a homotopy
equivalence. -/
theorem proposition_4_3 {n : ℕ} (hn : 1 ≤ n) {δ δ' : ℝ} (h1 : 1 / ((n : ℝ) + 1) < δ') (h2 : δ' < δ)
    (h3 : δ < 1 / (n : ℝ)) {S S' : Type u} [CStarAlgebra S] [CStarAlgebra S'] {p : Matrix (Fin 2) (Fin 2) S}
    {p' : Matrix (Fin 2) (Fin 2) S'} (hS : IsSoftSphere δ S p) (hS' : IsSoftSphere δ' S' p') :
    ∃ (φ : S →⋆ₐ[ℂ] S') (β : S' →⋆ₐ[ℂ] S), (∀ i j, φ (p i j) = p' i j) ∧ Function.Surjective φ ∧
      Homotopic (β.comp φ).toNonUnitalStarAlgHom (NonUnitalStarAlgHom.id ℂ S) ∧
      Homotopic (φ.comp β).toNonUnitalStarAlgHom (NonUnitalStarAlgHom.id ℂ S') :=
  homotopyEquivalence_between_levels hn h1 h2 h3 hS hS'

/-- Section 5, after the proof of (c). The conclusion of (c) for finite connected complexes of dimension at most two with free
fundamental group. The hypotheses are those of `main_theorem_c_simplyConnected`. -/
theorem section_5_free_fundamental_group
    (homotopy : ∀ (A B : Type) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [TopologicalSpace.SeparableSpace A]
      [TopologicalSpace.SeparableSpace B], HomotopyEquivalent A B → HasStrongShapeSystem A → HasStrongShapeSystem B)
    (wall : ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
      [Topology.CWComplex (Set.univ : Set Y)] [Topology.RelCWComplex.Finite (Set.univ : Set Y)] (y : Y),
      (∀ n, 2 < n → IsEmpty (Topology.RelCWComplex.cell (Set.univ : Set Y) n)) → IsFreeGroup (FundamentalGroup Y y) →
        ∃ k l : ℕ, Nonempty (ContinuousMap.HomotopyEquiv Y (Wedge k l)))
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [Topology.CWComplex (Set.univ : Set X)] [Topology.RelCWComplex.Finite (Set.univ : Set X)] (x : X)
    (hdim : ∀ n, 2 < n → IsEmpty (Topology.RelCWComplex.cell (Set.univ : Set X) n))
    (hfree : IsFreeGroup (FundamentalGroup X x)) : HasStrongShapeSystem C(X, ℂ) := by
  obtain ⟨k, l, ⟨e⟩⟩ := wall X x hdim hfree
  have h1 : TopologicalSpace.SeparableSpace C(X, ℂ) := separableSpace_continuousMap
  have h2 := separableSpace_wedge k l
  exact homotopy C(Wedge k l, ℂ) C(X, ℂ) (homotopyEquivalent_continuousMap e.symm) (finite_wedge_strongShapeSystem k l)

/-- Corollary 5.1. The pair `(C(S²), π)` has the asymptotic homotopy lifting property for every surjective `π : E → B`. The hypothesis
`carrion_schafhauser` is Theorem A of Carrión and Schafhauser. -/
theorem corollary_5_1
    (carrion_schafhauser : ∀ (A E B : Type) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra B]
      [TopologicalSpace.SeparableSpace A] (π : E →⋆ₙₐ[ℂ] B), Function.Surjective π → HasStrongShapeSystem A →
        HasAsymptoticHomotopyLifting A π)
    {E B : Type} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra B] (π : E →⋆ₙₐ[ℂ] B) (hπ : Function.Surjective π) :
    HasAsymptoticHomotopyLifting C(TwoSphere, ℂ) π :=
  carrion_schafhauser _ E B π hπ main_theorem_b_strongShapeSystem

open scoped Matrix.Norms.L2Operator in
/-- Proposition 4.4. Among the projections `p ∈ M₂(M_k(ℂ))` of rank `k + m`, `0 < |m| ≤ k`, the minimum of `‖μ(p)‖` is
`1/⌊k/|m|⌋`. -/
theorem proposition_4_4 {k : ℕ} (hk : 1 ≤ k) {m : ℤ} (hm : m ≠ 0) (hmk : |m| ≤ k) :
    IsLeast {r : ℝ | ∃ p : Matrix (Fin 2) (Fin 2) (Matrix (Fin k) (Fin k) ℂ), IsStarProjection p ∧
        ((Matrix.comp (Fin 2) (Fin 2) (Fin k) (Fin k) ℂ p).rank : ℤ) = k + m ∧ r = ‖mu p‖}
      (1 / ((k / m.natAbs : ℕ) : ℝ)) :=
  isLeast_norm_mu hk hm hmk

end SoftSphere
