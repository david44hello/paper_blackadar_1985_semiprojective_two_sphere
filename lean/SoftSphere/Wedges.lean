-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Transfer
public import SoftSphere.Circle
public import SoftSphere.Sphere
public import SoftSphere.DirectSum
public import SoftSphere.UnitizationShape
import Mathlib

@[expose] public section

/-!
# Finite wedges of circles and two-spheres
-/

namespace SoftSphere

open scoped ZeroAtInfty
open Filter Topology

/-! ### Separable algebras with a strong shape system -/

/-- A separable `C*`-algebra with a strong shape system. -/
def SeparableWithSystem (A : Type) [NonUnitalCStarAlgebra A] : Prop :=
  TopologicalSpace.SeparableSpace A ∧ HasStrongShapeSystem A

/-- A `C*`-algebra which embeds into a separable one is separable. -/
theorem separableSpace_of_injective {A B F : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [TopologicalSpace.SeparableSpace B] [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B] (φ : F)
    (hφ : Function.Injective φ) : TopologicalSpace.SeparableSpace A := by
  have hB : SecondCountableTopology B := UniformSpace.secondCountable_of_separable B
  have hA : SecondCountableTopology A :=
    (NonUnitalStarAlgHom.isometry φ hφ).isEmbedding.isInducing.secondCountableTopology
  infer_instance

theorem SeparableWithSystem.of_equiv {A B : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) (hA : SeparableWithSystem A) : SeparableWithSystem B := by
  have := hA.1
  exact ⟨separableSpace_of_injective e.symm e.symm.injective, hA.2.of_equiv e⟩

theorem SeparableWithSystem.of_subsingleton {A : Type} [NonUnitalCStarAlgebra A] [Subsingleton A] :
    SeparableWithSystem A :=
  ⟨inferInstance, HasStrongShapeSystem.of_subsingleton⟩

/-! ### Functions that vanish at infinity -/

section ZeroAtInfty

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Restriction of a function that vanishes at infinity to a closed subspace. -/
def zeroAtInftyRestrict (i : X → Y) (hi : IsClosedEmbedding i) : C₀(Y, ℂ) →⋆ₙₐ[ℂ] C₀(X, ℂ) where
  toFun f := ⟨⟨f ∘ i, (map_continuous f).comp hi.continuous⟩, (zero_at_infty f).comp hi.tendsto_cocompact⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

@[simp]
theorem zeroAtInftyRestrict_apply (i : X → Y) (hi : IsClosedEmbedding i) (f : C₀(Y, ℂ)) (x : X) :
    zeroAtInftyRestrict i hi f x = f (i x) := rfl

/-- Homeomorphic spaces have isomorphic algebras of functions that vanish at infinity. -/
noncomputable def zeroAtInftyCongr (e : X ≃ₜ Y) : C₀(Y, ℂ) ≃⋆ₐ[ℂ] C₀(X, ℂ) :=
  StarAlgEquiv.ofBijective (zeroAtInftyRestrict e e.isClosedEmbedding)
    ⟨fun f g h => by
      ext y
      simpa using DFunLike.congr_fun h (e.symm y),
    fun f => ⟨zeroAtInftyRestrict e.symm e.symm.isClosedEmbedding f, by ext x; simp⟩⟩

theorem cocompact_sum_le :
    cocompact (X ⊕ Y) ≤ map Sum.inl (cocompact X) ⊔ map Sum.inr (cocompact Y) := by
  intro s hs
  rw [mem_sup, mem_map, mem_map, mem_cocompact, mem_cocompact] at hs
  obtain ⟨⟨K, hK, hKs⟩, L, hL, hLs⟩ := hs
  refine mem_cocompact.mpr ⟨Sum.inl '' K ∪ Sum.inr '' L,
    (hK.image continuous_inl).union (hL.image continuous_inr), ?_⟩
  rintro (x | y) h
  · exact hKs fun hx => h (Or.inl ⟨x, hx, rfl⟩)
  · exact hLs fun hy => h (Or.inr ⟨y, hy, rfl⟩)

/-- The function on a disjoint union with the given restrictions. -/
def zeroAtInftyGlue (f : C₀(X, ℂ)) (g : C₀(Y, ℂ)) : C₀(X ⊕ Y, ℂ) where
  toFun := Sum.elim f g
  continuous_toFun := (map_continuous f).sumElim (map_continuous g)
  zero_at_infty' := by
    refine Tendsto.mono_left (tendsto_sup.mpr ⟨tendsto_map'_iff.mpr ?_, tendsto_map'_iff.mpr ?_⟩) cocompact_sum_le
    · exact zero_at_infty f
    · exact zero_at_infty g

/-- `C₀(X ⊔ Y) ≃ C₀(X) ⊕ C₀(Y)`. -/
noncomputable def zeroAtInftySum : C₀(X ⊕ Y, ℂ) ≃⋆ₐ[ℂ] C₀(X, ℂ) × C₀(Y, ℂ) :=
  StarAlgEquiv.ofBijective
    ((zeroAtInftyRestrict Sum.inl IsClosedEmbedding.inl).prod (zeroAtInftyRestrict Sum.inr IsClosedEmbedding.inr) :
      C₀(X ⊕ Y, ℂ) →⋆ₙₐ[ℂ] C₀(X, ℂ) × C₀(Y, ℂ))
    ⟨fun f g h => by
      ext (x | y)
      · exact DFunLike.congr_fun (congrArg Prod.fst h) x
      · exact DFunLike.congr_fun (congrArg Prod.snd h) y,
    fun fg => ⟨zeroAtInftyGlue fg.1 fg.2, rfl⟩⟩

/-- On a locally compact space that is not compact the functions that vanish at infinity have no unit. -/
theorem not_exists_unit [T2Space X] [LocallyCompactSpace X] [NoncompactSpace X] :
    ¬ ∃ e : C₀(X, ℂ), ∀ a, e * a = a ∧ a * e = a := by
  rintro ⟨e, he⟩
  have hone : ∀ x, e x = 1 := by
    intro x
    obtain ⟨f, hf, -, hfc, -⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := x))
      isClosed_empty (Set.disjoint_empty _)
    let g : C₀(X, ℂ) := ⟨⟨fun y => (f y : ℂ), by fun_prop⟩,
      (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp hfc.is_zero_at_infty⟩
    have hg : g x = 1 := by
      change ((f x : ℝ) : ℂ) = 1
      rw [hf rfl]
      simp
    have := DFunLike.congr_fun (he g).1 x
    rwa [ZeroAtInftyContinuousMap.mul_apply, hg, mul_one] at this
  have hlim : Tendsto e (cocompact X) (𝓝 0) := zero_at_infty e
  rw [show (e : X → ℂ) = fun _ => 1 from funext hone] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- `C₀(X)` is separable if `C(X ∪ {∞})` is. -/
theorem separableSpace_zeroAtInfty [T2Space X] [LocallyCompactSpace X]
    [TopologicalSpace.SeparableSpace C(OnePoint X, ℂ)] : TopologicalSpace.SeparableSpace C₀(X, ℂ) := by
  have : TopologicalSpace.SeparableSpace (Unitization ℂ C₀(X, ℂ)) :=
    separableSpace_of_injective (ZeroAtInftyContinuousMap.unitizationStarAlgEquiv X ℂ ℂ) (EquivLike.injective _)
  exact separableSpace_of_injective (Unitization.inrNonUnitalStarAlgHom ℂ C₀(X, ℂ)) Unitization.inr_injective

/-- A disjoint union of two locally compact Hausdorff spaces is locally compact. -/
theorem locallyCompactSpace_sum [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y] :
    LocallyCompactSpace (X ⊕ Y) := by
  have : WeaklyLocallyCompactSpace (X ⊕ Y) := ⟨by
    rintro (x | y)
    · obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
      exact ⟨_, hK.image continuous_inl, IsOpenEmbedding.inl.isOpenMap.image_mem_nhds hx⟩
    · obtain ⟨K, hK, hy⟩ := exists_compact_mem_nhds y
      exact ⟨_, hK.image continuous_inr, IsOpenEmbedding.inr.isOpenMap.image_mem_nhds hy⟩⟩
  infer_instance

end ZeroAtInfty

/-! ### The open cells -/

section Cells

/-- `C₀(X)` as the functions on a one-point compactification `Y` of `X` that vanish at the added point. -/
noncomputable def zeroAtInftyInclusion {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] (e : Y ≃ₜ OnePoint X) :
    C₀(X, ℂ) →⋆ₙₐ[ℂ] C(Y, ℂ) :=
  ((ContinuousMap.compStarAlgHom' ℂ ℂ (e : C(Y, OnePoint X))).toNonUnitalStarAlgHom).comp
    (ZeroAtInftyContinuousMap.toOnePointNonUnitalStarAlgHom X ℂ ℂ)

theorem zeroAtInftyInclusion_apply {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    (e : Y ≃ₜ OnePoint X) (f : C₀(X, ℂ)) (y : Y) : zeroAtInftyInclusion e f y = f.toOnePoint (e y) := rfl

theorem zeroAtInftyInclusion_injective {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    (e : Y ≃ₜ OnePoint X) :
    Function.Injective (zeroAtInftyInclusion e) := fun f g h => by
  refine ZeroAtInftyContinuousMap.toOnePoint_injective (ContinuousMap.ext fun x => ?_)
  simpa [zeroAtInftyInclusion_apply] using DFunLike.congr_fun h (e.symm x)

theorem range_zeroAtInftyInclusion {X Y : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TopologicalSpace Y]
    (e : Y ≃ₜ OnePoint X) : Set.range (zeroAtInftyInclusion e) = {f | f (e.symm OnePoint.infty) = 0} := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    simp [zeroAtInftyInclusion_apply]
  · intro hf
    let F : C(OnePoint X, ℂ) := f.comp (e.symm : C(OnePoint X, Y))
    have hF : F OnePoint.infty = 0 := hf
    refine ⟨F.toZeroAtInfty, ContinuousMap.ext fun y => ?_⟩
    rw [zeroAtInftyInclusion_apply]
    have key : ∀ x : OnePoint X, (F.toZeroAtInfty).toOnePoint x = F x := fun x => by
      induction x using OnePoint.rec with
      | infty => simp [hF]
      | coe x => simp [hF]
    rw [key]
    simp [F]

theorem onePoint_of_zeroAtInfty {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [NoncompactSpace X] (h : SeparableWithSystem C₀(X, ℂ)) : HasStrongShapeSystem C(OnePoint X, ℂ) := by
  have := h.1
  exact h.2.unitization.of_equiv (ZeroAtInftyContinuousMap.unitizationStarAlgEquiv X ℂ ℂ)

end Cells

/-- The one-point compactification of the line is the circle. -/
theorem nonempty_onePoint_real_homeomorph : Nonempty (OnePoint ℝ ≃ₜ Circle) := by
  have hv : ‖(1 : ℂ)‖ = 1 := norm_one
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hV : Module.finrank ℝ ℝ = Module.finrank ℝ (ℝ ∙ (1 : ℂ))ᗮ := by
    rw [Module.finrank_self, Submodule.finrank_orthogonal_span_singleton (n := 1) one_ne_zero]
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hV
  exact ⟨e.toHomeomorph.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere hv)⟩

/-- The one-point compactification of the plane is the two-sphere. -/
noncomputable def onePointPlane : OnePoint (EuclideanSpace ℝ (Fin 2)) ≃ₜ TwoSphere :=
  onePointEquivSphereOfFinrankEq (by simp)

theorem separableWithSystem_circle : SeparableWithSystem C(Circle, ℂ) :=
  ⟨inferInstance, .of_isSemiprojective isSemiprojective_circle⟩

/-! ### Finite disjoint unions -/

/-- `Fin (n + 1) × X` is the disjoint union of `Fin n × X` and `X`. -/
def finSuccProd (n : ℕ) (X : Type) [TopologicalSpace X] : (Fin n × X) ⊕ X ≃ₜ Fin (n + 1) × X :=
  ((Homeomorph.refl _).sumCongr (Homeomorph.uniqueProd (Fin 1) X).symm).trans
    (Homeomorph.sumProdDistrib.symm.trans
      ((finSumFinEquiv (m := n) (n := 1)).toHomeomorphOfDiscrete.prodCongr (Homeomorph.refl X)))

section Sum

theorem separableWithSystem_sum {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : SeparableWithSystem C₀(X, ℂ)) (hY : SeparableWithSystem C₀(Y, ℂ)) :
    SeparableWithSystem C₀(X ⊕ Y, ℂ) := by
  have := hX.1
  have := hY.1
  have hprod : SeparableWithSystem (C₀(X, ℂ) × C₀(Y, ℂ)) := ⟨inferInstance, hX.2.prod hY.2⟩
  exact hprod.of_equiv zeroAtInftySum.symm

theorem separableWithSystem_fin_prod {X : Type} [TopologicalSpace X] (hX : SeparableWithSystem C₀(X, ℂ)) (n : ℕ) :
    SeparableWithSystem C₀(Fin n × X, ℂ) := by
  induction n with
  | zero =>
    have : Subsingleton C₀(Fin 0 × X, ℂ) := ⟨ZeroAtInftyContinuousMap.eq_of_empty⟩
    exact .of_subsingleton
  | succ n ih => exact (separableWithSystem_sum ih hX).of_equiv (zeroAtInftyCongr (finSuccProd n X).symm)

end Sum

/-! ### The wedge without cells -/

/-- Over a one-point space the continuous functions are the scalars. -/
noncomputable def continuousMapUnique (X : Type) [TopologicalSpace X] [CompactSpace X] [Unique X] :
    ℂ ≃⋆ₐ[ℂ] C(X, ℂ) :=
  StarAlgEquiv.ofBijective (StarAlgHom.ofId ℂ C(X, ℂ))
    ⟨fun z w h => DFunLike.congr_fun h (default : X), fun f => ⟨f default, by
      ext x
      rw [Unique.eq_default x]
      rfl⟩⟩

theorem hasStrongShapeSystem_unique (X : Type) [TopologicalSpace X] [CompactSpace X] [Unique X] :
    HasStrongShapeSystem C(X, ℂ) :=
  (HasStrongShapeSystem.of_isSemiprojective isSemiprojective_complex).of_equiv (continuousMapUnique X)

/-- `C₀(ℝ)` has a strong shape system. -/
theorem separableWithSystem_line : SeparableWithSystem C₀(ℝ, ℂ) := by
  obtain ⟨line⟩ := nonempty_onePoint_real_homeomorph
  have hsep : TopologicalSpace.SeparableSpace C₀(ℝ, ℂ) :=
    separableSpace_of_injective (zeroAtInftyInclusion line.symm) (zeroAtInftyInclusion_injective _)
  exact ⟨hsep, .of_isSemiprojective (isSemiprojective_circle.ker_character
    (ContinuousMap.evalStarAlgHom ℂ ℂ (line OnePoint.infty)) (zeroAtInftyInclusion line.symm)
    (zeroAtInftyInclusion_injective _) (range_zeroAtInftyInclusion line.symm))⟩

/-- `C(Y)` has a strong shape system for every finite wedge `Y` of circles and two-spheres, if `C₀(ℝ²)` has one. -/
theorem hasStrongShapeSystem_wedge (plane : HasStrongShapeSystem C₀(EuclideanSpace ℝ (Fin 2), ℂ)) (k l : ℕ) :
    HasStrongShapeSystem C(Wedge k l, ℂ) := by
  have hsep : TopologicalSpace.SeparableSpace C₀(EuclideanSpace ℝ (Fin 2), ℂ) :=
    separableSpace_of_injective (zeroAtInftyInclusion onePointPlane.symm) (zeroAtInftyInclusion_injective _)
  have h := separableWithSystem_sum (separableWithSystem_fin_prod separableWithSystem_line k)
    (separableWithSystem_fin_prod ⟨hsep, plane⟩ l)
  have hloc : LocallyCompactSpace ((Fin k × ℝ) ⊕ (Fin l × EuclideanSpace ℝ (Fin 2))) := locallyCompactSpace_sum
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · have : Unique (Wedge 0 0) := inferInstanceAs (Unique (Option _))
      exact hasStrongShapeSystem_unique _
    · have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
      have : NoncompactSpace ((Fin 0 × ℝ) ⊕ (Fin l × EuclideanSpace ℝ (Fin 2))) :=
        IsClosedEmbedding.inr.noncompactSpace
      exact onePoint_of_zeroAtInfty h
  · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have : NoncompactSpace ((Fin k × ℝ) ⊕ (Fin l × EuclideanSpace ℝ (Fin 2))) :=
      IsClosedEmbedding.inl.noncompactSpace
    exact onePoint_of_zeroAtInfty h

end SoftSphere
