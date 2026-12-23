-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Defs
public import SoftSphere.Representation
import Mathlib

@[expose] public section

/-!
# Nuclear `C*`-algebras are exact

For the maximal norm the sequence `A ⊗ ker π → A ⊗ B → A ⊗ Q` is always exact. Suppose that `x ∈ A ⊗ B` has distance
more than `r` to `A ⊗ ker π`. For each `e` in the approximate unit of `ker π` there is a pair of representations with
commuting ranges and a unit vector in the range of `1 - e` at which `x` has norm at least `r`. A limit along an
ultrafilter gives a pair of representations and a unit vector that is killed by `ker π`. The projection onto all
such vectors commutes with both representations, and after cutting by it the second representation factors through `Q`.
-/

namespace SoftSphere

open scoped TensorProduct InnerProductSpace ENNReal ComplexOrder

universe u

namespace Nuclear

/-! ### Pairs of representations with commuting ranges -/

section Pair

variable {A B Q : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra Q]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

@[simp]
theorem productRep_tmul (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a : A) (b : B) :
    productRep π ρ (a ⊗ₜ b) = π a * ρ b := rfl

/-- The norms of the operators of a fixed element of the algebraic tensor product are bounded. -/
theorem exists_norm_productRep_le (x : A ⊗[ℂ] B) :
    ∃ M : ℝ, ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)), ‖productRep π ρ x‖ ≤ M := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    refine ⟨‖a‖ * ‖b‖, fun H _ _ _ π ρ => ?_⟩
    rw [productRep_tmul]
    refine (norm_mul_le _ _).trans ?_
    gcongr
    · exact NonUnitalStarAlgHom.norm_apply_le π a
    · exact NonUnitalStarAlgHom.norm_apply_le ρ b
  | add x y hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    refine ⟨M + N, fun H _ _ _ π ρ => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hM H π ρ) (hN H π ρ))

/-- The maximal norm dominates each pair of representations. -/
theorem norm_productRep_le_maxNorm (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (hc : ∀ a b, Commute (π a) (ρ b)) (x : A ⊗[ℂ] B) : ‖productRep π ρ x‖ ≤ maxNorm x := by
  obtain ⟨M, hM⟩ := exists_norm_productRep_le x
  refine le_csSup ⟨M, ?_⟩ ⟨H, _, _, _, π, ρ, hc, rfl⟩
  rintro _ ⟨K, _, _, _, π', ρ', -, rfl⟩
  exact hM K π' ρ'

/-- The maximal norm is approximated by pairs of representations. -/
theorem exists_lt_norm_productRep {x : A ⊗[ℂ] B} {r : ℝ} (hr : 0 ≤ r) (h : r < maxNorm x) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)),
      (∀ a b, Commute (π a) (ρ b)) ∧ r < ‖productRep π ρ x‖ := by
  rcases Set.eq_empty_or_nonempty {r : ℝ | ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)),
      (∀ a b, Commute (π a) (ρ b)) ∧ r = ‖productRep π ρ x‖} with he | hne
  · have h0 : maxNorm x = 0 := by rw [maxNorm, he, Real.sSup_empty]
    linarith
  · obtain ⟨_, ⟨H, i1, i2, i3, π, ρ, hc, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne h
    exact ⟨H, i1, i2, i3, π, ρ, hc, hlt⟩

/-- Multiplication by `e` in the second factor. -/
theorem productRep_lTensor_mulRight (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (e : B)
    (x : A ⊗[ℂ] B) : productRep π ρ (LinearMap.lTensor A (LinearMap.mulRight ℂ e) x) = productRep π ρ x * ρ e := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [mul_assoc]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, add_mul]

theorem lTensor_mulRight_eq_zero (q : B →⋆ₙₐ[ℂ] Q) {e : B} (he : q e = 0) (x : A ⊗[ℂ] B) :
    LinearMap.lTensor A (q : B →ₗ[ℂ] Q) (LinearMap.lTensor A (LinearMap.mulRight ℂ e) x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [he]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

end Pair

/-! ### Cutting by the vectors that an ideal kills -/

section Cut

variable {A B Q : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra Q]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An operator commutes with the projection onto a subspace that is invariant under it and its adjoint. -/
theorem commute_starProjection (V : Submodule ℂ H) [V.HasOrthogonalProjection] {T : H →L[ℂ] H}
    (h1 : ∀ v ∈ V, T v ∈ V) (h2 : ∀ v ∈ V, star T v ∈ V) : Commute T V.starProjection := by
  refine ContinuousLinearMap.ext fun v => ?_
  change T (V.starProjection v) = V.starProjection (T v)
  have h3 : T (v - V.starProjection v) ∈ Vᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun w hw => ?_
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (Submodule.mem_orthogonal _ _).1 (V.sub_starProjection_mem_orthogonal v) _ (h2 w hw)
  have h4 : V.starProjection (T (v - V.starProjection v)) = 0 := V.starProjection_apply_eq_zero_iff.2 h3
  rw [map_sub, map_sub, sub_eq_zero] at h4
  rw [h4]
  exact (Submodule.starProjection_eq_self_iff.2 (h1 _ (V.starProjection_apply_mem v))).symm

/-- The vectors that the kernel of `q` kills. -/
def killed (q : B →⋆ₙₐ[ℂ] Q) (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : Submodule ℂ H where
  carrier := {v | ∀ k, q k = 0 → ρ k v = 0}
  zero_mem' := fun k _ => map_zero _
  add_mem' := fun {v w} hv hw k hk => by rw [map_add, hv k hk, hw k hk, add_zero]
  smul_mem' := fun c v hv k hk => by rw [map_smul, hv k hk, smul_zero]

theorem isClosed_killed (q : B →⋆ₙₐ[ℂ] Q) (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : IsClosed (killed q ρ : Set H) := by
  have : (killed q ρ : Set H) = ⋂ (k : B) (_ : q k = 0), {v | ρ k v = 0} := by
    ext v
    simp [killed]
  rw [this]
  exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_eq (ρ k).continuous continuous_const

/-- Given a pair of representations with commuting ranges and a vector that the kernel of `q` kills, there is a
representation of `Q` that has the same action on the vector. -/
theorem exists_factor (q : B →⋆ₙₐ[ℂ] Q) (hq : Function.Surjective q) (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (hc : ∀ a b, Commute (π a) (ρ b)) {ξ : H} (hξ : ∀ k, q k = 0 → ρ k ξ = 0) :
    ∃ ρ' : Q →⋆ₙₐ[ℂ] (H →L[ℂ] H), (∀ a b, Commute (π a) (ρ' b)) ∧
      ∀ x : A ⊗[ℂ] B, productRep π ρ' (LinearMap.lTensor A (q : B →ₗ[ℂ] Q) x) ξ = productRep π ρ x ξ := by
  have hcl := isClosed_killed q ρ
  have : CompleteSpace (killed q ρ) := hcl.completeSpace_coe
  set P := (killed q ρ).starProjection with hP
  have hPs : IsStarProjection P := isStarProjection_starProjection
  have hPπ : ∀ a, Commute (π a) P := fun a => by
    have key : ∀ a, ∀ v ∈ killed q ρ, π a v ∈ killed q ρ := fun a v hv k hk => by
      have := congrArg (fun T : H →L[ℂ] H => T v) (hc a k).eq
      change π a (ρ k v) = ρ k (π a v) at this
      rw [← this, hv k hk, map_zero]
    exact commute_starProjection _ (key a) (by rw [← map_star]; exact key (star a))
  have hPρ : ∀ b, Commute (ρ b) P := fun b => by
    have key : ∀ b, ∀ v ∈ killed q ρ, ρ b v ∈ killed q ρ := fun b v hv k hk => by
      have h1 : ρ (k * b) v = 0 := hv _ (by rw [map_mul, hk, zero_mul])
      rwa [map_mul] at h1
    exact commute_starProjection _ (key b) (by rw [← map_star]; exact key (star b))
  have hkP : ∀ k, q k = 0 → ρ k * P = 0 := fun k hk => ContinuousLinearMap.ext fun v =>
    (killed q ρ).starProjection_apply_mem v k hk
  have heq : ∀ b b', q b = q b' → ρ b * P = ρ b' * P := fun b b' h => by
    rw [← sub_eq_zero, ← sub_mul, ← map_sub]
    exact hkP _ (by rw [map_sub, h, sub_self])
  have hs : ∀ y, q (Function.surjInv hq y) = y := Function.surjInv_eq hq
  let ρ' : Q →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun y => ρ (Function.surjInv hq y) * P
      map_smul' := fun c y => by
        rw [MonoidHom.id_apply, ← smul_mul_assoc, ← map_smul]
        exact heq _ _ (by rw [map_smul, hs, hs])
      map_zero' := hkP _ (hs 0)
      map_add' := fun y z => by
        rw [← add_mul, ← map_add]
        exact heq _ _ (by rw [map_add, hs, hs, hs])
      map_mul' := fun y z => by
        have h1 : ρ (Function.surjInv hq y) * P * (ρ (Function.surjInv hq z) * P)
            = ρ (Function.surjInv hq y * Function.surjInv hq z) * P := by
          rw [mul_assoc, ← mul_assoc P, ← (hPρ _).eq, mul_assoc _ P P, hPs.isIdempotentElem.eq, ← mul_assoc, map_mul]
        rw [h1]
        exact heq _ _ (by rw [map_mul, hs, hs, hs])
      map_star' := fun y => by
        rw [star_mul, hPs.isSelfAdjoint.star_eq, ← map_star, ← (hPρ _).eq]
        exact heq _ _ (by rw [map_star, hs, hs]) }
  have hρ' : ∀ b, ρ' (q b) = ρ b * P := fun b => heq _ _ (hs _)
  have hPξ : P ξ = ξ := Submodule.starProjection_eq_self_iff.2 hξ
  refine ⟨ρ', fun a y => (hc a _).mul_right (hPπ a), fun x => ?_⟩
  have h : productRep π ρ' (LinearMap.lTensor A (q : B →ₗ[ℂ] Q) x) = productRep π ρ x * P := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, productRep_tmul, productRep_tmul, mul_assoc]
      exact congrArg _ (hρ' b)
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, add_mul]
  rw [h]
  change productRep π ρ x (P ξ) = _
  rw [hPξ]

end Cut

/-! ### The limit of a family of representations -/

section Limit

/-- The bounded product of nontrivial unital `C*`-algebras is a unital `C*`-algebra. -/
noncomputable local instance instCStarAlgebraLpInfty {I : Type*} {D : I → Type*} [∀ i, Nontrivial (D i)]
    [∀ i, CStarAlgebra (D i)] : CStarAlgebra (lp D ∞) where

/-- The coordinate `i` of the bounded product. -/
def coordHom {I : Type*} {D : I → Type*} [∀ i, Nontrivial (D i)] [∀ i, CStarAlgebra (D i)] (i : I) :
    lp D ∞ →⋆ₐ[ℂ] D i where
  toFun a := a i
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- A family of `*`-homomorphisms gives a `*`-homomorphism into the bounded product. -/
def bundle {A : Type*} [NonUnitalCStarAlgebra A] {I : Type*} {D : I → Type*} [∀ i, Nontrivial (D i)]
    [∀ i, CStarAlgebra (D i)] (π : ∀ i, A →⋆ₙₐ[ℂ] D i) : A →⋆ₙₐ[ℂ] lp D ∞ where
  toFun a := ⟨fun i => π i a, memℓp_infty ⟨‖a‖, by
    rintro _ ⟨i, rfl⟩
    exact NonUnitalStarAlgHom.norm_apply_le (π i) a⟩⟩
  map_smul' c a := lp.ext (funext fun i => map_smul (π i) c a)
  map_zero' := lp.ext (funext fun i => map_zero (π i))
  map_add' a b := lp.ext (funext fun i => map_add (π i) a b)
  map_mul' a b := lp.ext (funext fun i => map_mul (π i) a b)
  map_star' a := lp.ext (funext fun i => map_star (π i) a)

variable {I : Type u} (U : Ultrafilter I)

/-- The limit of a family of states along an ultrafilter is a state on the bounded product. -/
theorem exists_limit_state {D : I → Type u} [∀ i, Nontrivial (D i)] [∀ i, CStarAlgebra (D i)]
    {φ : ∀ i, D i →ₗ[ℂ] ℂ} (hφ : ∀ i, IsState (φ i)) :
    ∃ Φ : lp D ∞ →ₗ[ℂ] ℂ, IsState Φ ∧ ∀ a, Filter.Tendsto (fun i => φ i (coordHom i a)) U (nhds (Φ a)) := by
  have hex : ∀ a : lp D ∞, ∃ z : ℂ, Filter.Tendsto (fun i => φ i (coordHom i a)) U (nhds z) := fun a => by
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) ‖a‖).ultrafilter_le_nhds
      (U.map fun i => φ i (coordHom i a)) (by
        refine Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun i => ?_))
        exact mem_closedBall_zero_iff.2 (((hφ i).norm_apply_le _).trans
          (lp.norm_apply_le_norm ENNReal.top_ne_zero a i)))
    exact ⟨z, hz⟩
  choose Φ hΦ using hex
  refine ⟨⟨⟨Φ, fun a b => ?_⟩, fun c a => ?_⟩, ⟨?_, fun a => ?_⟩, hΦ⟩
  · refine tendsto_nhds_unique (hΦ (a + b)) ?_
    simpa using (hΦ a).add (hΦ b)
  · refine tendsto_nhds_unique (hΦ (c • a)) ?_
    simpa using (hΦ a).const_mul c
  · refine tendsto_nhds_unique (hΦ 1) ?_
    simp [(hφ _).map_one]
  · refine ge_of_tendsto' (hΦ (star a * a)) fun i => ?_
    rw [map_mul, map_star]
    exact (hφ i).nonneg _

/-- The vector state of a unit vector. -/
theorem exists_vector_state {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ζ : H}
    (hζ : ‖ζ‖ = 1) :
    ∃ φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ, IsState φ ∧ ∀ T, φ (star T * T) = ((‖T ζ‖ ^ 2 : ℝ) : ℂ) := by
  have key : ∀ T : H →L[ℂ] H, ⟪ζ, (star T * T) ζ⟫_ℂ = ((‖T ζ‖ ^ 2 : ℝ) : ℂ) := fun T => by
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  refine ⟨⟨⟨fun T => ⟪ζ, T ζ⟫_ℂ, fun S T => ?_⟩, fun c T => ?_⟩, ⟨?_, fun T => ?_⟩, key⟩
  · exact inner_add_right _ _ _
  · exact inner_smul_right _ _ _
  · change ⟪ζ, ζ⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, hζ]
    simp
  · exact (Complex.zero_le_real.2 (by positivity)).trans_eq (key T).symm

variable {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The limit of a family of pairs of representations with commuting ranges, each with a unit vector, along an
ultrafilter. -/
theorem exists_limit_pair (H : I → Type u) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (π : ∀ i, A →⋆ₙₐ[ℂ] (H i →L[ℂ] H i)) (ρ : ∀ i, B →⋆ₙₐ[ℂ] (H i →L[ℂ] H i))
    (hc : ∀ i a b, Commute (π i a) (ρ i b)) (ζ : ∀ i, H i) (hζ : ∀ i, ‖ζ i‖ = 1) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (π' : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (ρ' : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (ξ : K),
      (∀ a b, Commute (π' a) (ρ' b)) ∧ ‖ξ‖ = 1 ∧
      (∀ b, Filter.Tendsto (fun i => ‖ρ i b (ζ i)‖ ^ 2) U (nhds (‖ρ' b ξ‖ ^ 2))) ∧
      ∀ x : A ⊗[ℂ] B, Filter.Tendsto (fun i => ‖productRep (π i) (ρ i) x (ζ i)‖ ^ 2) U
        (nhds (‖productRep π' ρ' x ξ‖ ^ 2)) := by
  have hnt : ∀ i, Nontrivial (H i) := fun i => ⟨ζ i, 0, fun h => by simpa [h] using hζ i⟩
  choose φ hφ hφn using fun i => exists_vector_state (hζ i)
  obtain ⟨Φ, hΦs, hΦ⟩ := exists_limit_state U hφ
  obtain ⟨K, i1, i2, i3, σ, ξ, hξ, h, -⟩ := exists_cyclic_representation hΦs
  let σ' : lp (fun i => H i →L[ℂ] H i) ∞ →⋆ₙₐ[ℂ] (K →L[ℂ] K) := σ.toNonUnitalStarAlgHom
  have hlim : ∀ m : lp (fun i => H i →L[ℂ] H i) ∞,
      Filter.Tendsto (fun i => ‖m i (ζ i)‖ ^ 2) U (nhds (‖σ m ξ‖ ^ 2)) := fun m => by
    have h1 := (Complex.continuous_re.tendsto _).comp (hΦ (star m * m))
    rw [← norm_sq_apply_vector h, Complex.ofReal_re] at h1
    refine h1.congr fun i => ?_
    have h2 := hφn i (m i)
    exact (congrArg Complex.re h2).trans (Complex.ofReal_re _)
  refine ⟨K, i1, i2, i3, σ'.comp (bundle π), σ'.comp (bundle ρ), ξ, fun a b => ?_, hξ, fun b => ?_, fun x => ?_⟩
  · have h1 : Commute (bundle π a) (bundle ρ b) := lp.ext (funext fun i => (hc i a b).eq)
    exact h1.map σ
  · exact hlim (bundle ρ b)
  · obtain ⟨m, hm1, hm2⟩ : ∃ m : lp (fun i => H i →L[ℂ] H i) ∞, (∀ i, m i = productRep (π i) (ρ i) x) ∧
        productRep (σ'.comp (bundle π)) (σ'.comp (bundle ρ)) x = σ m := by
      induction x using TensorProduct.inductionOn with
      | tmul a b => exact ⟨bundle π a * bundle ρ b, fun i => rfl, (map_mul σ _ _).symm⟩
      | add x y hx hy =>
        obtain ⟨m, hm1, hm2⟩ := hx
        obtain ⟨n, hn1, hn2⟩ := hy
        exact ⟨m + n, fun i => by rw [map_add, ← hm1, ← hn1]; rfl, by rw [map_add, map_add, hm2, hn2]⟩
    rw [hm2]
    simpa only [hm1] using hlim m

end Limit

/-! ### Exactness for the maximal norm -/

section Max

variable {A B Q : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra Q]

/-- The complement of a positive contraction is a contraction. -/
theorem norm_one_sub_le {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] {c : D} (h0 : 0 ≤ c)
    (h1 : ‖c‖ ≤ 1) : ‖1 - c‖ ≤ 1 := by
  have h2 : c ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg c h0).1 h1
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg (1 - c) (sub_nonneg.2 h2)).2 (sub_le_self 1 h0)

/-- The kernel of a `*`-homomorphism has an approximate unit of positive contractions. For every representation `ρ` the
operators `1 - ρ e` are contractions in the limit. -/
theorem exists_approximateUnit (q : B →⋆ₙₐ[ℂ] Q) :
    ∃ (I : Type u) (l : Filter I) (_ : l.NeBot) (e : I → B), (∀ i, q (e i) = 0) ∧
      (∀ k, q k = 0 → Filter.Tendsto (fun i => ‖k - k * e i‖) l (nhds 0)) ∧
      ∀ᶠ i in l, ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)), ‖1 - ρ (e i)‖ ≤ 1 := by
  let J : NonUnitalStarSubalgebra ℂ B :=
    { carrier := {b | q b = 0}
      zero_mem' := map_zero q
      add_mem' := fun {a b} ha hb => by
        change q (a + b) = 0
        rw [map_add, show q a = 0 from ha, show q b = 0 from hb, add_zero]
      mul_mem' := fun {a b} ha _ => by
        change q (a * b) = 0
        rw [map_mul, show q a = 0 from ha, zero_mul]
      smul_mem' := fun c a ha => by
        change q (c • a) = 0
        rw [map_smul, show q a = 0 from ha, smul_zero]
      star_mem' := fun {a} ha => by
        change q (star a) = 0
        rw [map_star, show q a = 0 from ha, star_zero] }
  have hqc : Continuous q := AddMonoidHomClass.continuous_of_bound q 1 fun x => by
    simpa using NonUnitalStarAlgHom.norm_apply_le q x
  have hJ : IsClosed (J : Set B) := isClosed_eq hqc continuous_const
  let _ : NonUnitalCStarAlgebra J := NonUnitalStarSubalgebra.nonUnitalCStarAlgebra J
  let _ := CStarAlgebra.spectralOrder J
  have _ := CStarAlgebra.spectralOrderedRing J
  have hu := CStarAlgebra.increasingApproximateUnit J
  refine ⟨J, CStarAlgebra.approximateUnit J, hu.neBot, fun e => e, fun e => e.2, fun k hk => ?_, ?_⟩
  · have h1 := ((tendsto_const_nhds (x := (⟨k, hk⟩ : J))).sub (hu.tendsto_mul_left ⟨k, hk⟩)).norm
    rw [sub_self, norm_zero] at h1
    exact h1
  · filter_upwards [hu.eventually_nonneg, hu.eventually_norm] with e he0 he1 H _ _ _ ρ
    let ρJ : J →⋆ₙₐ[ℂ] (H →L[ℂ] H) := ρ.comp (NonUnitalStarSubalgebraClass.subtype J)
    exact norm_one_sub_le (map_nonneg ρJ he0) ((NonUnitalStarAlgHom.norm_apply_le ρJ e).trans he1)

/-- The maximal tensor product is exact: modulo the kernel of `id ⊗ q` the maximal norm of `x` is the maximal norm of
its image. -/
theorem exists_maxNorm_sub_le (q : B →⋆ₙₐ[ℂ] Q) (hq : Function.Surjective q) (x : A ⊗[ℂ] B) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : A ⊗[ℂ] B, LinearMap.lTensor A (q : B →ₗ[ℂ] Q) y = 0 ∧
      maxNorm (x - y) ≤ maxNorm (LinearMap.lTensor A (q : B →ₗ[ℂ] Q) x) + ε := by
  by_contra! hcon
  set N := maxNorm (LinearMap.lTensor A (q : B →ₗ[ℂ] Q) x) with hN
  have hN0 : 0 ≤ N := Real.sSup_nonneg (by rintro _ ⟨H, _, _, _, π, ρ, -, rfl⟩; exact norm_nonneg _)
  set r := N + ε with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨I, l, hl, e, he, hk, h1⟩ := exists_approximateUnit q
  obtain ⟨M, hM⟩ := exists_norm_productRep_le x
  -- the representations and vectors for each `e i`
  have key : ∀ i, ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (v : H), (∀ a b, Commute (π a) (ρ b)) ∧ ‖v‖ ≤ 1 ∧
      r < ‖productRep π ρ x ((1 - ρ (e i)) v)‖ := fun i => by
    obtain ⟨H, i1, i2, i3, π, ρ, hc, hlt⟩ := exists_lt_norm_productRep hr0.le
      (hcon _ (lTensor_mulRight_eq_zero q (he i) x))
    obtain ⟨v, hv, hlt'⟩ := ContinuousLinearMap.exists_lt_apply_of_lt_opNorm _ hlt
    refine ⟨H, i1, i2, i3, π, ρ, v, hc, hv.le, ?_⟩
    rwa [map_sub, productRep_lTensor_mulRight, ← mul_one_sub] at hlt'
  choose H i1 i2 i3 π ρ v hc hv hlt using key
  let η : ∀ i, H i := fun i => (1 - ρ i (e i)) (v i)
  have hηlt : ∀ i, r < ‖productRep (π i) (ρ i) x (η i)‖ := hlt
  have hη0 : ∀ i, 0 < ‖η i‖ := fun i => norm_pos_iff.2 fun h0 => by
    have := hηlt i
    rw [h0, map_zero, norm_zero] at this
    linarith
  have hηM : ∀ i, r ≤ M * ‖η i‖ := fun i => (hηlt i).le.trans
    ((ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hM _ _ _))
  have hM0 : 0 < M := by
    obtain ⟨i⟩ := hl.nonempty
    by_contra! h0
    nlinarith [hηM i, hη0 i]
  let ζ : ∀ i, H i := fun i => ((‖η i‖⁻¹ : ℝ) : ℂ) • η i
  have hsmul : ∀ i (T : H i →L[ℂ] H i), ‖T (ζ i)‖ = ‖η i‖⁻¹ * ‖T (η i)‖ := fun i T => by
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hζ : ∀ i, ‖ζ i‖ = 1 := fun i => by
    have := hsmul i 1
    rw [one_apply_eq_self, one_apply_eq_self, inv_mul_cancel₀ (hη0 i).ne'] at this
    exact this
  let U : Ultrafilter I := Ultrafilter.of l
  have hU : (U : Filter I) ≤ l := Ultrafilter.of_le l
  obtain ⟨K, _, _, _, π', ρ', ξ, hc', hξ, hρ', hx'⟩ := exists_limit_pair U H π ρ hc ζ hζ
  -- the limit vector is killed by the kernel
  have hkill : ∀ k, q k = 0 → ρ' k ξ = 0 := fun k hk0 => by
    have h2 : Filter.Tendsto (fun i => (M / r * ‖k - k * e i‖) ^ 2) U (nhds 0) := by
      have := (((hk k hk0).mono_left hU).const_mul (M / r)).pow 2
      simpa using this
    have h3 : ‖ρ' k ξ‖ ^ 2 ≤ 0 := by
      refine le_of_tendsto_of_tendsto' (hρ' k) h2 fun i => ?_
      gcongr
      rw [hsmul]
      have h4 : ‖ρ i k (η i)‖ ≤ ‖k - k * e i‖ := by
        have h5 : ρ i k (η i) = ρ i (k - k * e i) (v i) := by
          rw [map_sub, map_mul]
          change ρ i k ((1 - ρ i (e i)) (v i)) = _
          rw [← mul_apply_eq_comp, mul_one_sub]
        rw [h5]
        refine ((ρ i _).le_opNorm _).trans ?_
        calc ‖ρ i (k - k * e i)‖ * ‖v i‖ ≤ ‖k - k * e i‖ * 1 := by
              gcongr
              · exact NonUnitalStarAlgHom.norm_apply_le (ρ i) _
              · exact hv i
          _ = _ := mul_one _
      have h6 : ‖η i‖⁻¹ ≤ M / r := by
        rw [inv_le_comm₀ (hη0 i) (by positivity), inv_div, div_le_iff₀ hM0]
        linarith [hηM i]
      gcongr
    have h7 : ‖ρ' k ξ‖ = 0 := by nlinarith [norm_nonneg (ρ' k ξ)]
    exact norm_eq_zero.1 h7
  -- the limit vector still sees `x`
  have hbig : r ^ 2 ≤ ‖productRep π' ρ' x ξ‖ ^ 2 := by
    refine ge_of_tendsto (hx' x) ?_
    filter_upwards [hU h1] with i hi
    gcongr
    rw [hsmul]
    have h2 : ‖η i‖ ≤ 1 := by
      refine ((1 - ρ i (e i)).le_opNorm (v i)).trans ?_
      exact (mul_le_mul (hi (H i) (ρ i)) (hv i) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h3 : 1 ≤ ‖η i‖⁻¹ := (one_le_inv₀ (hη0 i)).2 h2
    nlinarith [hηlt i]
  have hbig' : r ≤ ‖productRep π' ρ' x ξ‖ := le_of_sq_le_sq hbig (norm_nonneg _)
  obtain ⟨ρQ, hcQ, hQ⟩ := exists_factor q hq π' ρ' hc' hkill
  have h8 : ‖productRep π' ρ' x ξ‖ ≤ N := by
    rw [← hQ x]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hξ, mul_one]
    exact norm_productRep_le_maxNorm π' ρQ hcQ _
  linarith

end Max

end Nuclear

/-- Nuclear `C*`-algebras are exact. -/
theorem IsNuclear.isExact {A : Type u} [NonUnitalCStarAlgebra A] (h : IsNuclear A) : IsExact A := by
  intro B Q _ _ π hπ x ε hε
  obtain ⟨y, hy, hle⟩ := Nuclear.exists_maxNorm_sub_le (A := A) π hπ x hε
  exact ⟨y, hy, by rwa [h B, h Q] at hle⟩

end SoftSphere
