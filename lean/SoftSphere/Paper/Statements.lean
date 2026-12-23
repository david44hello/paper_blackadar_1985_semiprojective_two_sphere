-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.MainB
public import SoftSphere.Permanence
public import SoftSphere.PermanenceMatrix
public import SoftSphere.PermanenceNuclear
public import SoftSphere.GroupAlgebra
public import SoftSphere.Wassermann
public import SoftSphere.WedgeSeparable
public import SoftSphere.Levels
import Mathlib

@[expose] public section

/-!
# The Main Theorem

The definitions are in `SoftSphere/Defs/Main.lean`.
-/

namespace SoftSphere

universe u

/-- For every `δ ≥ 0` the soft sphere `S_δ` exists, and it is separable and not zero. -/
theorem soft_sphere_exists {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ (S : Type u) (_ : CStarAlgebra S) (p : Matrix (Fin 2) (Fin 2) S),
      IsSoftSphere δ S p ∧ TopologicalSpace.SeparableSpace S ∧ Nontrivial S := by
  obtain ⟨S, iS, p, hS⟩ := exists_isSoftSphere.{u} hδ
  exact ⟨S, iS, p, hS, hS.separableSpace, hS.nontrivial hδ⟩

/-- Main Theorem (a). If `0 < δ < 1` and `1/δ` is not an integer, then the soft sphere `S_δ` exists, is not zero, and every
algebra with its universal property is separable and semiprojective. -/
theorem main_theorem_a {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (hc : ∀ n : ℤ, 1 / δ ≠ n) :
    (∃ (S : Type u) (_ : CStarAlgebra S) (p : Matrix (Fin 2) (Fin 2) S), Nontrivial S ∧ IsSoftSphere δ S p) ∧
    ∀ (S : Type u) [CStarAlgebra S] (p : Matrix (Fin 2) (Fin 2) S), IsSoftSphere δ S p →
      TopologicalSpace.SeparableSpace S ∧ IsSemiprojective S := by
  have hc' : ∀ n : ℕ, (n : ℝ) * δ ≠ 1 := fun n hn => hc n (by
    rw [div_eq_iff h0.ne']
    exact_mod_cast hn.symm)
  refine ⟨?_, fun S _ p hS => ⟨hS.separableSpace, hS.isSemiprojective h0 h1 hc'⟩⟩
  obtain ⟨S, iS, p, hS⟩ := exists_isSoftSphere.{u} h0.le
  exact ⟨S, iS, p, hS.nontrivial h0.le, hS⟩

/-- Main Theorem (b), first sentence. `C(S²)` is the inductive limit of the semiprojective algebras `S_{δ_n}`,
`δ_n = 1/(n + 1/2)` with `n ≥ 1`, along the canonical surjections. Lean's `n = 0, 1, 2, …` stands for the paper's `n + 1`, so the level
is `1/(n + 1 + 1/2)`. -/
theorem main_theorem_b_limit (S : ℕ → Type) [∀ n, CStarAlgebra (S n)] (p : ∀ n, Matrix (Fin 2) (Fin 2) (S n))
    (hS : ∀ n : ℕ, IsSoftSphere (1 / ((n : ℝ) + 1 + 1 / 2)) (S n) (p n)) :
    (∀ n, TopologicalSpace.SeparableSpace (S n) ∧ IsSemiprojective (S n)) ∧
    ∃ (f : ∀ n, S n →⋆ₐ[ℂ] S (n + 1)) (g : ∀ n, S n →⋆ₐ[ℂ] C(TwoSphere, ℂ)),
      (∀ n i j, f n (p n i j) = p (n + 1) i j) ∧ (∀ n i j, g n (p n i j) = bott i j) ∧
      (∀ n, Function.Surjective (f n)) ∧
      IsCStarLimit (fun n => (f n).toNonUnitalStarAlgHom) (fun n => (g n).toNonUnitalStarAlgHom) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 + 1 / 2 := fun n => by positivity
  refine ⟨fun n => ⟨(hS n).separableSpace,
    (hS n).isSemiprojective (by have := hpos n; positivity) ?_ (noncritical_half n)⟩, ?_⟩
  · rw [div_lt_one (hpos n)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · obtain ⟨f, g, hf, hg, hfs, -, hlim⟩ := exists_isCStarLimit antitone_levels tendsto_levels S p hS
    exact ⟨f, g, hf, hg, hfs, hlim⟩

/-- Main Theorem (b), second sentence. `C(S²)` has a strong shape system. -/
theorem main_theorem_b_strongShapeSystem : HasStrongShapeSystem C(TwoSphere, ℂ) := by
  choose S iS p hS using fun n : ℕ => exists_isSoftSphere.{0} (δ := 1 / ((n : ℝ) + 1 + 1 / 2)) (by positivity)
  obtain ⟨hsemi, f, g, -, -, -, hlim⟩ := main_theorem_b_limit S p hS
  exact ⟨S, fun n => inferInstance, _, _, fun n => (hsemi n).1, fun n => (hsemi n).2, hlim⟩

open scoped ZeroAtInfty in
/-- The functions on the plane that vanish at infinity have a strong shape system. -/
theorem hasStrongShapeSystem_plane : HasStrongShapeSystem C₀(EuclideanSpace ℝ (Fin 2), ℂ) := by
  choose S iS p hS using fun n : ℕ => exists_isSoftSphere.{0} (δ := 1 / ((n : ℝ) + 1 + 1 / 2)) (by positivity)
  obtain ⟨hsemi, f, g, -, -, -, hlim⟩ := main_theorem_b_limit S p hS
  exact .ker_character (fun n => (hsemi n).1) (fun n => (hsemi n).2) hlim
    (ContinuousMap.evalStarAlgHom ℂ ℂ (onePointPlane OnePoint.infty)) (zeroAtInftyInclusion onePointPlane.symm)
    (zeroAtInftyInclusion_injective _) (range_zeroAtInftyInclusion onePointPlane.symm)

/-- The case of (c) that needs no result of others: `C(Y)` has a strong shape system for every finite wedge `Y` of circles and
two-spheres. -/
theorem finite_wedge_strongShapeSystem (k l : ℕ) : HasStrongShapeSystem C(Wedge k l, ℂ) :=
  hasStrongShapeSystem_wedge hasStrongShapeSystem_plane k l

/-- Main Theorem (c), first sentence. The hypothesis `homotopy` says that among separable algebras a strong shape system passes
along a homotopy equivalence: Thiel, Theorem 4.9(4), or Corollary 4.5 there with Blackadar, Corollary 4.11, as the paper cites it. -/
theorem main_theorem_c
    (homotopy : ∀ (A B : Type) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [TopologicalSpace.SeparableSpace A]
      [TopologicalSpace.SeparableSpace B], HomotopyEquivalent A B → HasStrongShapeSystem A → HasStrongShapeSystem B)
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Topology.CWComplex (Set.univ : Set X)]
    [Topology.RelCWComplex.Finite (Set.univ : Set X)]
    (hX : ∀ x : X, ∃ k l : ℕ, Nonempty (ContinuousMap.HomotopyEquiv (connectedComponent x) (Wedge k l))) :
    HasStrongShapeSystem C(X, ℂ) := by
  refine hasStrongShapeSystem_of_components homotopy (fun _ _ _ _ _ _ hA hB => hA.prod hB) fun x => ?_
  obtain ⟨k, l, h⟩ := hX x
  exact ⟨Wedge k l, inferInstance, inferInstance, h, separableSpace_wedge k l,
    hasStrongShapeSystem_wedge hasStrongShapeSystem_plane k l⟩

/-- Main Theorem (c), second sentence. The hypothesis `wall` is Proposition 3.3 of C. T. C. Wall, *Finiteness conditions for
CW-complexes*, Ann. of Math. 81 (1965), p. 67, for finite connected complexes of dimension at most two, which satisfy its conditions
D2 and F2. The paper cites it for complexes with free fundamental group, after its proof of (c). For simply connected `X` the paper derives the homotopy equivalence with a wedge
from the theorems of Hurewicz and Whitehead. Here this topological step is taken from Wall's theorem. It is assumed, not proved. -/
theorem main_theorem_c_simplyConnected
    (homotopy : ∀ (A B : Type) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [TopologicalSpace.SeparableSpace A]
      [TopologicalSpace.SeparableSpace B], HomotopyEquivalent A B → HasStrongShapeSystem A → HasStrongShapeSystem B)
    (wall : ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
      [Topology.CWComplex (Set.univ : Set Y)] [Topology.RelCWComplex.Finite (Set.univ : Set Y)] (y : Y),
      (∀ n, 2 < n → IsEmpty (Topology.RelCWComplex.cell (Set.univ : Set Y) n)) → IsFreeGroup (FundamentalGroup Y y) →
        ∃ k l : ℕ, Nonempty (ContinuousMap.HomotopyEquiv Y (Wedge k l)))
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Topology.CWComplex (Set.univ : Set X)]
    [Topology.RelCWComplex.Finite (Set.univ : Set X)] [SimplyConnectedSpace X]
    (hdim : ∀ n, 2 < n → IsEmpty (Topology.RelCWComplex.cell (Set.univ : Set X) n)) :
    HasStrongShapeSystem C(X, ℂ) := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have hfree : IsFreeGroup (FundamentalGroup X x) := isFreeGroup_of_subsingleton
  obtain ⟨k, l, ⟨e⟩⟩ := wall X x hdim hfree
  have h1 : TopologicalSpace.SeparableSpace C(X, ℂ) := separableSpace_continuousMap
  have h2 := separableSpace_wedge k l
  exact homotopy C(Wedge k l, ℂ) C(X, ℂ) (homotopyEquivalent_continuousMap e.symm)
    (hasStrongShapeSystem_wedge hasStrongShapeSystem_plane k l)

/-- Wassermann's theorem: the full `C*`-algebra of the free group on two generators is not exact. The paper cites it. -/
theorem freeGroup_not_exact {B : Type u} [CStarAlgebra B] {w : FreeGroup (Fin 2) →* unitary B}
    (hB : IsGroupCStarAlgebra (FreeGroup (Fin 2)) B w) : ¬ IsExact B :=
  not_isExact_freeGroup hB

/-- Main Theorem (d). For `δ > 0` the algebra `S_δ` is not exact and not nuclear. -/
theorem main_theorem_d
    {δ : ℝ} (h0 : 0 < δ) {S : Type u} [CStarAlgebra S] {p : Matrix (Fin 2) (Fin 2) S} (hS : IsSoftSphere δ S p) :
    ¬ IsExact S ∧ ¬ IsNuclear S := by
  have h : ¬ IsExact S := fun hex => by
    let _ := CStarAlgebra.spectralOrder S
    have _ := CStarAlgebra.spectralOrderedRing S
    obtain ⟨B, _, w, hB⟩ := exists_isGroupCStarAlgebra.{u} (FreeGroup (Fin 2))
    obtain ⟨j, hj⟩ := exists_embedding h0 hS hB
    exact not_isExact_freeGroup hB (IsExact.of_injective j.toNonUnitalStarAlgHom hj hex.cstarMatrix)
  exact ⟨h, fun hn => h hn.isExact⟩

/-- Critical levels. If `μ(p)` is a scalar `c` with `0 < |c| < 1` for a projection `p` over the bounded operators of a
nonzero Hilbert space, then `|c| = 1/n` for an integer `n`. -/
theorem critical_levels {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    {p : Matrix (Fin 2) (Fin 2) (K →L[ℂ] K)} (hp : IsStarProjection p) {c : ℝ} (h0 : 0 < |c|) (h1 : |c| < 1)
    (hμ : mu p = algebraMap ℂ (K →L[ℂ] K) c) : ∃ n : ℕ, |c| = 1 / n := by
  have key : ∀ {q : Matrix (Fin 2) (Fin 2) (K →L[ℂ] K)}, IsStarProjection q →
      mu q = algebraMap ℂ (K →L[ℂ] K) (|c| : ℝ) → ∃ n : ℕ, |c| = 1 / n := fun {q} hq h => by
    obtain ⟨n, hn⟩ := critical_level hq h0 h1 h
    exact ⟨n, eq_one_div_of_mul_eq_one_right hn⟩
  rcases abs_cases c with ⟨h, -⟩ | ⟨h, -⟩
  · exact key hp (by rw [h]; exact hμ)
  · refine key hp.one_sub ?_
    have : mu (1 - p) = -mu p := by
      simp only [mu, Matrix.sub_apply, Matrix.one_apply_eq]
      abel
    rw [this, hμ, h, Complex.ofReal_neg, map_neg]

/-- The levels `1/n`, `n ≥ 2`, are attained over the `n × n` matrices (the fuzzy spheres). -/
theorem critical_levels_attained (n : ℕ) (hn : 2 ≤ n) :
    ∃ p : Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) ℂ),
      IsStarProjection p ∧ mu p = algebraMap ℂ _ ((n : ℂ)⁻¹) :=
  exists_critical n hn

end SoftSphere
