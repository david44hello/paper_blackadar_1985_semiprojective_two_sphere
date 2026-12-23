-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Regular
import Mathlib

@[expose] public section

/-!
# A norm bound in the regular representation of the free group

The free group acts on `ℤ × ℕ`: the first generator shifts the first coordinate, the second one exchanges `{0} × ℕ` with its
complement. The first coordinate of the orbit of a point gives a function `c` on the group and elements `s i` with
`c (s i * g) = i` whenever `c g ≠ i`. With the projections `P i` onto the span of `{b g | c g = i}` the operators
`L (s i) (1 - P i)` have orthogonal ranges and the operators `L (s i) (P i)` have orthogonal supports. So the sum of `n ^ 2`
operators `v (s i) ⊗ L (s i)` has norm at most `2 n`.
-/

namespace SoftSphere

open scoped TensorProduct InnerProductSpace

universe u

namespace PingPong

/-! ### The combinatorial part -/

/-- A permutation of `ℤ × ℕ` that maps the complement of `{0} × ℕ` into `{0} × ℕ`. -/
theorem exists_swap : ∃ β : Equiv.Perm (ℤ × ℕ), ∀ x, x.1 ≠ 0 → (β x).1 = 0 := by
  classical
  have : Infinite {x : ℤ × ℕ // x.1 = 0} :=
    Infinite.of_injective (fun n : ℕ => ⟨(0, n), rfl⟩) fun m n h => congrArg (fun y => y.1.2) h
  have : Infinite {x : ℤ × ℕ // ¬ x.1 = 0} :=
    Infinite.of_injective (fun n : ℕ => ⟨(1, n), one_ne_zero⟩) fun m n h => congrArg (fun y => y.1.2) h
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := {x : ℤ × ℕ // x.1 = 0}) (β := {x : ℤ × ℕ // ¬ x.1 = 0})
  let S := Equiv.sumCompl fun x : ℤ × ℕ => x.1 = 0
  refine ⟨S.symm.trans (((Equiv.sumCongr e e.symm).trans (Equiv.sumComm _ _)).trans S), fun x hx => ?_⟩
  have h : S.symm x = Sum.inr ⟨x, hx⟩ := S.symm_apply_eq.2 rfl
  simp only [Equiv.trans_apply, h]
  exact (e.symm ⟨x, hx⟩).2

/-- Ping-pong in the free group: the sets `{g | c g = i}` are pairwise disjoint, and `s i` maps the complement of the set
number `i` into this set. -/
theorem exists_pingPong : ∃ (s : ℤ → FreeGroup (Fin 2)) (c : FreeGroup (Fin 2) → ℤ), ∀ i g, c g ≠ i → c (s i * g) = i := by
  obtain ⟨β, hβ⟩ := exists_swap
  let α : ℤ → Equiv.Perm (ℤ × ℕ) := fun i => (Equiv.addRight i).prodCongr (Equiv.refl ℕ)
  let ρ : FreeGroup (Fin 2) →* Equiv.Perm (ℤ × ℕ) := FreeGroup.lift ![α 1, β]
  have hα : ∀ (i : ℤ) (x : ℤ × ℕ), ((α 1 ^ i) x).1 = x.1 + i := by
    have h1 : ∀ x : ℤ × ℕ, (α 1 x).1 = x.1 + 1 := fun x => rfl
    have h2 : ∀ x : ℤ × ℕ, ((α 1)⁻¹ x).1 = x.1 - 1 := fun x => by
      have h3 : α 1 ((α 1)⁻¹ x) = x := (α 1).apply_symm_apply x
      have h4 := h1 ((α 1)⁻¹ x)
      rw [h3] at h4
      omega
    intro i
    induction i using Int.induction_on with
    | zero => intro x; simp
    | succ n ih => intro x; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, h1]; ring
    | pred n ih => intro x; rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, h2]; ring
  have h0 : ρ (FreeGroup.of 0) = α 1 := by simp [ρ]
  have h1 : ρ (FreeGroup.of 1) = β := by simp [ρ]
  refine ⟨fun i => FreeGroup.of 0 ^ i * FreeGroup.of 1 * FreeGroup.of 0 ^ (-i), fun g => (ρ g (0, 0)).1, fun i g hg => ?_⟩
  simp only [map_mul, map_zpow, h0, h1, Equiv.Perm.mul_apply, hα]
  have hg' : (ρ g (0, 0)).1 ≠ i := hg
  rw [hβ _ (by rw [hα]; omega), zero_add]

/-! ### Orthogonal families in a tensor product -/

section Orthogonal

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem norm_sum_sq {x : ι → E} (hx : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℂ = 0) : ‖∑ i, x i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  classical
  have h : ⟪∑ i, x i, ∑ i, x i⟫_ℂ = ∑ i, ⟪x i, x i⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i (fun j _ hj => hx i j hj.symm) (by simp)]
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Orthogonal projections on the second factor give orthogonal vectors in the tensor product. -/
theorem inner_lTensor_eq_zero {p q : K →L[ℂ] K} (hp : IsSelfAdjoint p) (hpq : p * q = 0) (x y : H ⊗[ℂ] K) :
    ⟪p.lTensor H x, q.lTensor H y⟫_ℂ = 0 := by
  have h : ∀ k l : K, ⟪p k, q l⟫_ℂ = 0 := fun k l => by
    have h1 : ⟪p k, q l⟫_ℂ = ⟪k, p (q l)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hp.star_eq]
    have h2 : p (q l) = 0 := DFunLike.congr_fun hpq l
    rw [h1, h2, inner_zero_right]
  induction x using TensorProduct.inductionOn with
  | tmul a k =>
    induction y using TensorProduct.inductionOn with
    | tmul b l => rw [ContinuousLinearMap.lTensor_tmul, ContinuousLinearMap.lTensor_tmul, TensorProduct.inner_tmul, h, mul_zero]
    | add y z hy hz => rw [map_add, inner_add_right, hy, hz, add_zero]
  | add x z hx hz => rw [map_add, inner_add_left, hx, hz, add_zero]

/-- Bessel's inequality for pairwise orthogonal projections on the second factor. -/
theorem sum_norm_sq_le {p : ι → K →L[ℂ] K} (hp : ∀ i, IsStarProjection (p i)) (hpq : ∀ i j, i ≠ j → p i * p j = 0)
    (x : H ⊗[ℂ] K) : ∑ i, ‖(p i).lTensor H x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  have hP : IsStarProjection (∑ i, p i) := by
    refine ⟨OrthogonalIdempotents.isIdempotentElem_sum ⟨fun i => (hp i).isIdempotentElem, fun i j h => hpq i j h⟩,
      isSelfAdjoint_sum _ fun i _ => (hp i).isSelfAdjoint⟩
  have hsum : ∑ i, (p i).lTensor H x = (∑ i, p i).lTensor H x := by
    have h : ∀ s : Finset ι, (∑ i ∈ s, p i).lTensor H = ∑ i ∈ s, (p i).lTensor H := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ContinuousLinearMap.lTensor_add, ih]
    rw [h, sum_apply]
  rw [← norm_sum_sq fun i j h => inner_lTensor_eq_zero (hp i).isSelfAdjoint (hpq i j h) x x, hsum]
  gcongr
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  exact (ContinuousLinearMap.norm_lTensor_le _ _).trans hP.norm_le

theorem mul_le_one_of_le {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb ha).trans hb1

theorem norm_unitary_le {A : Type*} [CStarAlgebra A] (u : unitary A) : ‖(u : A)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with h | h
  · rw [Subsingleton.elim (u : A) 0, norm_zero]; exact zero_le_one
  · exact (CStarRing.norm_coe_unitary u).le

variable [CompleteSpace H]

/-- The norm bound for unitaries `u i` that map the complement of the projection `p i` into `p i`, for pairwise orthogonal
projections `p i`. -/
theorem norm_sum_mapL_le {n : ℕ} (hn : Fintype.card ι = n ^ 2) {p : ι → K →L[ℂ] K} (hp : ∀ i, IsStarProjection (p i))
    (hpq : ∀ i j, i ≠ j → p i * p j = 0) (v : ι → unitary (H →L[ℂ] H)) (u : ι → unitary (K →L[ℂ] K))
    (hu : ∀ i, p i * (u i * (1 - p i)) = u i * (1 - p i)) :
    ‖∑ i, TensorProduct.mapL (v i : H →L[ℂ] H) (u i : K →L[ℂ] K)‖ ≤ 2 * n := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hn0 : (0 : ℝ) ≤ n * ‖x‖ := by positivity
  -- the two pieces of each summand
  let y : ι → H ⊗[ℂ] K := fun i => TensorProduct.mapL (v i : H →L[ℂ] H) (u i * (1 - p i) : K →L[ℂ] K) x
  let z : ι → H ⊗[ℂ] K := fun i => TensorProduct.mapL (v i : H →L[ℂ] H) (u i : K →L[ℂ] K) ((p i).lTensor H x)
  have hsplit : (∑ i, TensorProduct.mapL (v i : H →L[ℂ] H) (u i : K →L[ℂ] K)) x = ∑ i, y i + ∑ i, z i := by
    rw [sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : z i = TensorProduct.mapL (v i : H →L[ℂ] H) (u i * p i : K →L[ℂ] K) x :=
      DFunLike.congr_fun (ContinuousLinearMap.mapL_comp_lTensor (v i : H →L[ℂ] H) (u i : K →L[ℂ] K) (p i)) x
    rw [h1, ← add_apply, ← TensorProduct.mapL_add_right, ← mul_add, sub_add_cancel, mul_one]
  have hy1 : ∀ i, ‖y i‖ ≤ ‖x‖ := fun i => by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    refine (TensorProduct.norm_mapL_le _ _).trans (mul_le_one_of_le (norm_unitary_le _) (norm_nonneg _) ?_)
    exact (norm_mul_le _ _).trans (mul_le_one_of_le (norm_unitary_le _) (norm_nonneg _) (hp i).one_sub.norm_le)
  have hz1 : ∀ i, ‖z i‖ ≤ ‖(p i).lTensor H x‖ := fun i => by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    exact (TensorProduct.norm_mapL_le _ _).trans (mul_le_one_of_le (norm_unitary_le _) (norm_nonneg _) (norm_unitary_le _))
  have hy2 : ∀ i, y i = (p i).lTensor H (y i) := fun i => by
    have h1 := DFunLike.congr_fun (ContinuousLinearMap.lTensor_comp_mapL (v i : H →L[ℂ] H) (p i)
      (u i * (1 - p i) : K →L[ℂ] K)) x
    exact (h1.trans (congrArg (fun t => TensorProduct.mapL (v i : H →L[ℂ] H) t x) (hu i))).symm
  have hy : ‖∑ i, y i‖ ≤ n * ‖x‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) hn0).1 ?_
    rw [norm_sum_sq fun i j h => by
      rw [hy2 i, hy2 j]; exact inner_lTensor_eq_zero (hp i).isSelfAdjoint (hpq i j h) _ _]
    calc ∑ i, ‖y i‖ ^ 2 ≤ ∑ _i : ι, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by gcongr; exact hy1 i
      _ = (n * ‖x‖) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul, mul_pow, Nat.cast_pow]
  have hz : ‖∑ i, z i‖ ≤ n * ‖x‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hz1 i).trans ?_)
    refine (sq_le_sq₀ (Finset.sum_nonneg fun i _ => norm_nonneg _) hn0).1 ?_
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [Finset.card_univ, hn, mul_pow, Nat.cast_pow]
    gcongr
    exact sum_norm_sq_le hp hpq x
  rw [hsplit]
  calc _ ≤ ‖∑ i, y i‖ + ‖∑ i, z i‖ := norm_add_le _ _
    _ ≤ n * ‖x‖ + n * ‖x‖ := add_le_add hy hz
    _ = 2 * n * ‖x‖ := by ring

end Orthogonal

/-! ### Coordinate projections of a Hilbert basis -/

section Coordinate

variable {G : Type*} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace K] in
theorem ext_basis (b : HilbertBasis G ℂ K) {f g : K →L[ℂ] K} (h : ∀ x, f (b x) = g (b x)) : f = g := by
  refine ContinuousLinearMap.ext_on (s := Set.range b) ?_ ?_
  · exact Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span
  · rintro _ ⟨x, rfl⟩
    exact h x

open Classical in
/-- The projection onto the closed span of a part of a Hilbert basis. -/
theorem exists_projection (b : HilbertBasis G ℂ K) (S : Set G) :
    ∃ p : K →L[ℂ] K, IsStarProjection p ∧ ∀ x, p (b x) = if x ∈ S then b x else 0 := by
  let U : Submodule ℂ K := (Submodule.span ℂ (b '' S)).topologicalClosure
  have : CompleteSpace U := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine ⟨U.starProjection, isStarProjection_starProjection, fun x => ?_⟩
  split_ifs with hx
  · exact Submodule.starProjection_eq_self_iff.2
      (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_image_of_mem b hx)))
  · refine (Submodule.starProjection_apply_eq_zero_iff U).2 ?_
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨y, hy, rfl⟩ := hw
      exact b.orthonormal.2 fun h => hx (h ▸ hy)
    | zero => exact inner_zero_left _
    | add w w' _ _ h h' => rw [inner_add_left, h, h', add_zero]
    | smul a w _ h => rw [inner_smul_left, h, mul_zero]

end Coordinate

end PingPong

open PingPong

/-- There are `m` elements of the free group on two generators such that `∑ v(sᵢ) ⊗ L(sᵢ)` has norm at most `r < m`, for every
unitary representation `v`, where `L` is the left regular representation. -/
theorem exists_norm_sum_le : ∃ (m : ℕ) (s : Fin m → FreeGroup (Fin 2)) (r : ℝ), r < m ∧
    ∀ (H K : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (b : HilbertBasis (FreeGroup (Fin 2)) ℂ K) (L : FreeGroup (Fin 2) →* unitary (K →L[ℂ] K))
      (v : FreeGroup (Fin 2) →* unitary (H →L[ℂ] H)), IsLeftRegular b L →
      ‖∑ i, TensorProduct.mapL (v (s i) : H →L[ℂ] H) (L (s i) : K →L[ℂ] K)‖ ≤ r := by
  classical
  obtain ⟨s, c, hc⟩ := exists_pingPong
  refine ⟨9, fun i => s (i : ℕ), 2 * (3 : ℕ), by norm_num, fun H K _ _ _ _ _ _ b L v hL => ?_⟩
  choose p hp hpb using fun i : Fin 9 => exists_projection b {g | c g = ((i : ℕ) : ℤ)}
  simp only [Set.mem_ofPred_eq] at hpb
  refine norm_sum_mapL_le (by simp) hp (fun i j hij => ?_) (fun i => v (s (i : ℕ))) (fun i => L (s (i : ℕ))) fun i => ?_
  · refine ext_basis b fun g => ?_
    rw [mul_apply_eq_comp, hpb, zero_apply]
    split_ifs with h
    · rw [hpb, ite_eq_right]
      intro h'
      exact hij (Fin.ext (by omega))
    · exact map_zero _
  · refine ext_basis b fun g => ?_
    simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, hpb]
    split_ifs with h
    · simp
    · rw [sub_zero, hL.apply, hpb, ite_eq_left (hc _ _ h)]

end SoftSphere
