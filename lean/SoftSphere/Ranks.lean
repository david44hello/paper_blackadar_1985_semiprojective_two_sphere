-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Critical
import Mathlib

@[expose] public section

/-!
# The minimum of `‖μ(p)‖` over projections of given rank
-/

namespace SoftSphere

open scoped Matrix.Norms.L2Operator InnerProductSpace

open Module (finrank)

namespace Ranks

/-! ### The dimension chain -/

section Chain

variable {R H : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

lemma finrank_comap_ge (B : R →ₗ[ℂ] H) (E : Submodule ℂ H) :
    finrank ℂ E + finrank ℂ R ≤ finrank ℂ (E.comap B) + finrank ℂ H := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (E.mkQ.comp B)
  have h2 : LinearMap.ker (E.mkQ.comp B) = E.comap B := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have h3 := Submodule.finrank_le (LinearMap.range (E.mkQ.comp B))
  have h4 := Submodule.finrank_quotient_add_finrank E
  rw [h2] at h1
  omega

omit [FiniteDimensional ℂ R] [FiniteDimensional ℂ H] in
/-- If `A'` is adjoint to `A`, then `‖A u‖⁴ ≤ ‖A' (A u)‖² ‖u‖²`. -/
lemma sq_norm_le {A : R →ₗ[ℂ] H} {A' : H → R} (hA : ∀ x u, ⟪A' x, u⟫_ℂ = ⟪x, A u⟫_ℂ) (u : R) :
    (‖A u‖ ^ 2) ^ 2 ≤ ‖A' (A u)‖ ^ 2 * ‖u‖ ^ 2 := by
  have h : ‖A u‖ ^ 2 ≤ ‖A' (A u)‖ * ‖u‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← hA]
    exact re_inner_le_norm _ _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h 2

/-- From `B B* ≤ 1 - t` on `E` to `A A* ≥ t` on a subspace whose dimension is larger by `dim R - dim H`. -/
lemma transfer {A B : R →ₗ[ℂ] H} {A' B' : H → R} (hA : ∀ x u, ⟪A' x, u⟫_ℂ = ⟪x, A u⟫_ℂ)
    (hB : ∀ x u, ⟪B' x, u⟫_ℂ = ⟪x, B u⟫_ℂ) (h1 : ∀ u, ‖A u‖ ^ 2 + ‖B u‖ ^ 2 = ‖u‖ ^ 2) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (E : Submodule ℂ H) (hE : ∀ x ∈ E, ‖B' x‖ ^ 2 ≤ (1 - t) * ‖x‖ ^ 2) :
    ∃ E' : Submodule ℂ H, finrank ℂ E + finrank ℂ R ≤ finrank ℂ E' + finrank ℂ H ∧
      ∀ x ∈ E', t * ‖x‖ ^ 2 ≤ ‖A' x‖ ^ 2 := by
  have key : ∀ u ∈ E.comap B, t * ‖u‖ ^ 2 ≤ ‖A u‖ ^ 2 := by
    intro u hu
    have h2 := sq_norm_le hB u
    have h3 := mul_le_mul_of_nonneg_right (hE _ hu) (sq_nonneg ‖u‖)
    have h4 := h1 u
    rcases (sq_nonneg ‖B u‖).eq_or_lt with h0 | h0
    · nlinarith [sq_nonneg ‖u‖]
    · have : ‖B u‖ ^ 2 ≤ (1 - t) * ‖u‖ ^ 2 := le_of_mul_le_mul_left (by linarith) h0
      linarith
  refine ⟨(E.comap B).map A, ?_, ?_⟩
  · have hinj : Function.Injective (A.domRestrict (E.comap B)) := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have h2 := key u u.2
      have h3 : A u = 0 := hu
      rw [h3, norm_zero] at h2
      have h4 : ‖(u : R)‖ ^ 2 ≤ 0 := by nlinarith
      exact Subtype.ext (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h4 (sq_nonneg _))))
    have h2 := LinearMap.finrank_range_of_inj hinj
    rw [LinearMap.range_domRestrict] at h2
    rw [h2]
    exact finrank_comap_ge B E
  · rintro _ ⟨u, hu, rfl⟩
    have h2 := sq_norm_le hA u
    have h3 := mul_le_mul_of_nonneg_left (key u hu) (sq_nonneg ‖A' (A u)‖)
    rcases (sq_nonneg ‖A u‖).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; positivity
    · refine le_of_mul_le_mul_left ?_ h0
      nlinarith

lemma chain {A B : R →ₗ[ℂ] H} {A' B' : H → R} (hA : ∀ x u, ⟪A' x, u⟫_ℂ = ⟪x, A u⟫_ℂ)
    (hB : ∀ x u, ⟪B' x, u⟫_ℂ = ⟪x, B u⟫_ℂ) (h1 : ∀ u, ‖A u‖ ^ 2 + ‖B u‖ ^ 2 = ‖u‖ ^ 2) {d : ℝ} (hd : 0 ≤ d)
    (h2 : ∀ x, ‖A' x‖ ^ 2 + ‖B' x‖ ^ 2 ≤ (1 + d) * ‖x‖ ^ 2) {m : ℕ}
    (hm : finrank ℂ R = finrank ℂ H + m) (j : ℕ) (hj : j * d < 1) :
    ∃ E : Submodule ℂ H, (j + 1) * m ≤ finrank ℂ E ∧ ∀ x ∈ E, (1 - j * d) * ‖x‖ ^ 2 ≤ ‖A' x‖ ^ 2 := by
  induction j with
  | zero =>
    obtain ⟨E, hE, h⟩ := transfer hA hB h1 one_pos le_rfl ⊥ (by
      intro x hx
      have h := h2 x
      rw [(Submodule.mem_bot ℂ).mp hx, norm_zero] at h ⊢
      nlinarith [sq_nonneg ‖A' 0‖])
    refine ⟨E, ?_, by simpa using h⟩
    rw [finrank_bot] at hE
    omega
  | succ j ih =>
    push_cast at hj
    obtain ⟨E, hE, h⟩ := ih (by linarith)
    obtain ⟨E', hE', h'⟩ := transfer hA hB h1 (t := 1 - (j + 1) * d) (by linarith)
      (by have : 0 ≤ (j + 1) * d := by positivity
          linarith) E (by
        intro x hx
        have h3 := h x hx
        have h4 := h2 x
        linarith)
    refine ⟨E', ?_, by simpa using h'⟩
    rw [add_mul, one_mul]
    omega

end Chain

/-! ### Blocks of a projection -/

section Blocks

variable {k : ℕ}

/-- The `i`-th block of a vector of length `2k`. -/
noncomputable def block (i : Fin 2) : EuclideanSpace ℂ (Fin 2 × Fin k) →ₗ[ℂ] EuclideanSpace ℂ (Fin k) where
  toFun v := WithLp.toLp 2 fun a => v (i, a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The vector of length `2k` whose `i`-th block is `x` and whose other block is zero. -/
noncomputable def incl (i : Fin 2) (x : EuclideanSpace ℂ (Fin k)) : EuclideanSpace ℂ (Fin 2 × Fin k) :=
  WithLp.toLp 2 fun b => if b.1 = i then x b.2 else 0

lemma inner_incl (i : Fin 2) (x : EuclideanSpace ℂ (Fin k)) (v : EuclideanSpace ℂ (Fin 2 × Fin k)) :
    ⟪incl i x, v⟫_ℂ = ⟪x, block i v⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i <;> simp [incl, block]

lemma norm_sq_block (v : EuclideanSpace ℂ (Fin 2 × Fin k)) :
    ‖block 0 v‖ ^ 2 + ‖block 1 v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  rfl

/-- A `2 × 2` matrix of `k × k` matrices as a `2k × 2k` matrix. -/
abbrev flat (p : Matrix (Fin 2) (Fin 2) (Matrix (Fin k) (Fin k) ℂ)) :
    Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ := Matrix.comp (Fin 2) (Fin 2) (Fin k) (Fin k) ℂ p

lemma block_flat_incl (p : Matrix (Fin 2) (Fin 2) (Matrix (Fin k) (Fin k) ℂ)) (i : Fin 2)
    (x : EuclideanSpace ℂ (Fin k)) :
    block i (Matrix.toEuclideanCLM (𝕜 := ℂ) (flat p) (incl i x)) = Matrix.toEuclideanCLM (𝕜 := ℂ) (p i i) x := by
  ext a
  change ∑ b : Fin 2 × Fin k, flat p (i, a) b * (if b.1 = i then x b.2 else 0) = ∑ b, p i i a b * x b
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i <;> simp

lemma isStarProjection_flat {p : Matrix (Fin 2) (Fin 2) (Matrix (Fin k) (Fin k) ℂ)} (hp : IsStarProjection p) :
    IsStarProjection (flat p) := by
  constructor
  · have h := congrArg (Matrix.compRingEquiv (Fin 2) (Fin k) ℂ) hp.isIdempotentElem.eq
    rw [map_mul] at h
    exact h
  · refine Matrix.ext fun a b => ?_
    have h := congrFun (congrFun (congrFun (congrFun hp.isSelfAdjoint.star_eq a.1) b.1) a.2) b.2
    exact h

/-- The rank of a projection is `k` plus the trace of `μ(p)`. -/
lemma rank_flat {p : Matrix (Fin 2) (Fin 2) (Matrix (Fin k) (Fin k) ℂ)} (hp : IsStarProjection p) :
    ((flat p).rank : ℂ) = k + (mu p).trace := by
  have h1 : IsIdempotentElem (Matrix.toLin' (flat p)) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, (isStarProjection_flat hp).isIdempotentElem.eq]
  have h2 := (LinearMap.IsIdempotentElem.isProj_range _ h1).trace
  rw [Matrix.trace_toLin'_eq] at h2
  have h3 : (flat p).rank = finrank ℂ (LinearMap.range (Matrix.toLin' (flat p))) := rfl
  rw [h3, ← h2, mu, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Matrix.trace,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Matrix.trace, Matrix.diag, flat, Matrix.comp_apply]
  ring

end Blocks

/-! ### The lower bound -/

section Lower

variable {k : ℕ}

lemma lower_aux {p : Matrix (Fin 2) (Fin 2) (Matrix (Fin k) (Fin k) ℂ)} (hp : IsStarProjection p) {m : ℕ}
    (hr : (flat p).rank = k + m) (j : ℕ) (hj : j * ‖mu p‖ < 1) : (j + 1) * m ≤ k := by
  set T := Matrix.toEuclideanCLM (𝕜 := ℂ) (flat p) with hT
  have hP := (isStarProjection_flat hp).map (Matrix.toEuclideanCLM (n := Fin 2 × Fin k) (𝕜 := ℂ))
  have hTT : ∀ v, T (T v) = T v := fun v => congrArg (fun S => S v) hP.isIdempotentElem.eq
  have hTs : ∀ v w, ⟪T v, w⟫_ℂ = ⟪v, T w⟫_ℂ := by
    intro v w
    have h : ContinuousLinearMap.adjoint T = T := hP.isSelfAdjoint.star_eq
    conv_lhs => rw [← h]
    exact ContinuousLinearMap.adjoint_inner_left T w v
  set R : Submodule ℂ (EuclideanSpace ℂ (Fin 2 × Fin k)) := LinearMap.range T.toLinearMap with hR
  have hmem : ∀ v, T v ∈ R := fun v => ⟨v, rfl⟩
  have hfix : ∀ u ∈ R, T u = u := by
    rintro _ ⟨v, rfl⟩
    exact hTT v
  have hrank : finrank ℂ R = finrank ℂ (EuclideanSpace ℂ (Fin k)) + m := by
    rw [finrank_euclideanSpace, Fintype.card_fin, ← hr]
    rw [Matrix.rank_eq_finrank_range_toLin (flat p) (EuclideanSpace.basisFun _ ℂ).toBasis
      (EuclideanSpace.basisFun _ ℂ).toBasis, ← Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rfl
  have hadj : ∀ (i : Fin 2) (x : EuclideanSpace ℂ (Fin k)) (u : R),
      ⟪(⟨T (incl i x), hmem _⟩ : R), u⟫_ℂ = ⟪x, (block i ∘ₗ R.subtype) u⟫_ℂ := by
    intro i x u
    rw [Submodule.coe_inner, hTs, hfix u u.2, inner_incl]
    rfl
  have hsq : ∀ (i : Fin 2) (x : EuclideanSpace ℂ (Fin k)), ‖(⟨T (incl i x), hmem _⟩ : R)‖ ^ 2 =
      RCLike.re ⟪x, Matrix.toEuclideanCLM (𝕜 := ℂ) (p i i) x⟫_ℂ := by
    intro i x
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), Submodule.coe_inner, hTs, hTT, inner_incl, hT, block_flat_incl]
  obtain ⟨E, hE, -⟩ := chain (hadj 0) (hadj 1) (fun u => norm_sq_block (u : EuclideanSpace ℂ (Fin 2 × Fin k)))
    (norm_nonneg (mu p)) (by
      intro x
      rw [hsq, hsq, ← map_add, ← inner_add_right]
      have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (p 0 0) x + Matrix.toEuclideanCLM (𝕜 := ℂ) (p 1 1) x =
          x + Matrix.toEuclideanCLM (𝕜 := ℂ) (mu p) x := by
        have : p 0 0 + p 1 1 = 1 + mu p := by rw [mu]; abel
        rw [← add_apply, ← map_add, this, map_add, map_one]
        rfl
      rw [h1, inner_add_right, map_add, inner_self_eq_norm_sq, add_mul, one_mul]
      have h2 := (re_inner_le_norm (𝕜 := ℂ) x (Matrix.toEuclideanCLM (𝕜 := ℂ) (mu p) x))
      have h3 := (Matrix.toEuclideanCLM (𝕜 := ℂ) (mu p)).le_opNorm x
      rw [Matrix.l2_opNorm_toEuclideanCLM] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg x)
      nlinarith) hrank j hj
  have h := Submodule.finrank_le E
  rw [finrank_euclideanSpace, Fintype.card_fin] at h
  exact hE.trans h

lemma lower_pos {p : Matrix (Fin 2) (Fin 2) (Matrix (Fin k) (Fin k) ℂ)} (hp : IsStarProjection p) {m : ℕ}
    (hm : 0 < m) (hmk : m ≤ k) (hr : (flat p).rank = k + m) : 1 / ((k / m : ℕ) : ℝ) ≤ ‖mu p‖ := by
  have hn : (0 : ℝ) < ((k / m : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos hmk hm
  rw [div_le_iff₀ hn]
  by_contra! h
  have h1 := lower_aux hp hr (k / m) (by rwa [mul_comm] at h)
  have h3 := Nat.div_add_mod k m
  have h4 := Nat.mod_lt k hm
  nlinarith

lemma mu_one_sub {D : Type*} [Ring D] (p : Matrix (Fin 2) (Fin 2) D) : mu (1 - p) = -mu p := by
  simp only [mu, Matrix.sub_apply, Matrix.one_apply_eq]
  abel

end Lower

/-! ### Direct sums of the critical matrices -/

section Upper

lemma exists_critical' (n : ℕ) (hn : 1 ≤ n) :
    ∃ p : Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) ℂ),
      IsStarProjection p ∧ mu p = algebraMap ℂ _ ((n : ℂ)⁻¹) := by
  rcases hn.eq_or_lt with rfl | h
  · refine ⟨1, .one _, ?_⟩
    simp [mu]
  · exact exists_critical n h

lemma exists_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℕ} (hs : ∀ t, 1 ≤ s t) {k : ℕ}
    (e : (Σ t, Fin (s t)) ≃ Fin k) :
    ∃ p : Matrix (Fin 2) (Fin 2) (Matrix (Fin k) (Fin k) ℂ), IsStarProjection p ∧
      mu p = Matrix.diagonal fun x => ((s (e.symm x).1 : ℂ))⁻¹ := by
  choose P hP hμ using fun t => exists_critical' (s t) (hs t)
  refine ⟨Matrix.of fun i j => (Matrix.blockDiagonal' fun t => P t i j).submatrix e.symm e.symm, ⟨?_, ?_⟩, ?_⟩
  · refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal'_mul]
    have h : (Matrix.blockDiagonal' fun t => P t i 0 * P t 0 j) + (Matrix.blockDiagonal' fun t => P t i 1 * P t 1 j) =
        Matrix.blockDiagonal' fun t => P t i j := by
      rw [← Matrix.blockDiagonal'_add]
      congr 1
      funext t
      exact Critical.entry_eq (hP t) i j
    exact congrArg (fun M => Matrix.submatrix M e.symm e.symm) h
  · refine Matrix.ext fun i j => ?_
    rw [Matrix.star_apply, Matrix.of_apply, Matrix.of_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.blockDiagonal'_conjTranspose]
    congr 2
    funext t
    exact Critical.star_entry (hP t) j i
  · have h : (Matrix.blockDiagonal' fun t => P t 0 0) + (Matrix.blockDiagonal' fun t => P t 1 1) - 1 =
        Matrix.diagonal fun x : Σ t, Fin (s t) => ((s x.1 : ℂ))⁻¹ := by
      rw [← Matrix.blockDiagonal'_one, ← Matrix.blockDiagonal'_add, ← Matrix.blockDiagonal'_sub,
        ← Matrix.blockDiagonal'_diagonal fun t _ => ((s t : ℂ))⁻¹]
      congr 1
      funext t
      exact hμ t
    have h' := congrArg (fun M => Matrix.submatrix M e.symm e.symm) h
    simp only [Matrix.submatrix_sub, Matrix.submatrix_add, Matrix.submatrix_diagonal_equiv, Pi.sub_apply, Pi.add_apply,
      Matrix.submatrix_one_equiv] at h'
    exact h'

/-- The block sizes: `k % m` blocks of size `k / m + 1` and the other ones of size `k / m`. -/
def size (k m : ℕ) (t : Fin m) : ℕ := k / m + if (t : ℕ) < k % m then 1 else 0

lemma sum_size {k m : ℕ} (hm : 0 < m) : ∑ t, size k m t = k := by
  have h1 : ∑ t : Fin m, (if (t : ℕ) < k % m then 1 else 0) = k % m := by
    rw [Fin.sum_univ_eq_sum_range (fun t => if t < k % m then 1 else 0) m, ← Finset.card_filter]
    have : (Finset.range m).filter (· < k % m) = Finset.range (k % m) := by
      ext t
      have := Nat.mod_lt k hm
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [this, Finset.card_range]
  simp only [size]
  rw [Finset.sum_add_distrib, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.div_add_mod k m

lemma exists_attained {k m : ℕ} (hm : 0 < m) (hmk : m ≤ k) :
    ∃ p : Matrix (Fin 2) (Fin 2) (Matrix (Fin k) (Fin k) ℂ), IsStarProjection p ∧
      ‖mu p‖ = 1 / ((k / m : ℕ) : ℝ) ∧ (mu p).trace = m := by
  have hn : 0 < k / m := Nat.div_pos hmk hm
  have hs : ∀ t, k / m ≤ size k m t := fun t => Nat.le_add_right _ _
  have e : (Σ t, Fin (size k m t)) ≃ Fin k :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_sigma, Fintype.card_fin, sum_size hm])
  obtain ⟨p, hp, hμ⟩ := exists_sum (fun t => hn.trans_le (hs t)) e
  refine ⟨p, hp, ?_, ?_⟩
  · rw [hμ, Matrix.l2_opNorm_diagonal, one_div]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_) ?_
    · rw [norm_inv, Complex.norm_natCast]
      exact inv_anti₀ (by exact_mod_cast hn) (by exact_mod_cast hs _)
    · have ht : size k m ⟨m - 1, by omega⟩ = k / m := by
        have := Nat.mod_lt k hm
        rw [size, ite_eq_right (by simp only; omega), add_zero]
      have h := norm_le_pi_norm (fun x => ((size k m (e.symm x).1 : ℂ))⁻¹)
        (e ⟨⟨m - 1, by omega⟩, ⟨0, by rw [ht]; exact hn⟩⟩)
      simp only [Equiv.symm_apply_apply, norm_inv, Complex.norm_natCast, ht] at h
      exact h
  · rw [hμ, Matrix.trace_diagonal, Equiv.sum_comp e.symm fun x => ((size k m x.1 : ℂ))⁻¹, Fintype.sum_sigma]
    have h : ∀ t, ∑ _y : Fin (size k m t), ((size k m t : ℂ))⁻¹ = 1 := by
      intro t
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀]
      exact_mod_cast (hn.trans_le (hs t)).ne'
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

end Upper

end Ranks

open Ranks in
set_option linter.unusedVariables false in
/-- Among the projections `p ∈ M₂(M_k(ℂ))` of rank `k + m`, `0 < |m| ≤ k`, the minimum of `‖μ(p)‖` is `1/⌊k/|m|⌋`. The rank is that
of `p` as a `2k × 2k` matrix, and the norm is the operator norm of `k × k` matrices. -/
theorem isLeast_norm_mu {k : ℕ} (hk : 1 ≤ k) {m : ℤ} (hm : m ≠ 0) (hmk : |m| ≤ k) :
    IsLeast {r : ℝ | ∃ p : Matrix (Fin 2) (Fin 2) (Matrix (Fin k) (Fin k) ℂ), IsStarProjection p ∧
        ((Matrix.comp (Fin 2) (Fin 2) (Fin k) (Fin k) ℂ p).rank : ℤ) = k + m ∧ r = ‖mu p‖}
      (1 / ((k / m.natAbs : ℕ) : ℝ)) := by
  have hiff : ∀ {p : Matrix (Fin 2) (Fin 2) (Matrix (Fin k) (Fin k) ℂ)}, IsStarProjection p → ∀ l : ℤ,
      ((flat p).rank : ℤ) = k + l ↔ (mu p).trace = l := by
    intro p hp l
    rw [← @Int.cast_inj ℂ, Int.cast_natCast, rank_flat hp, Int.cast_add, Int.cast_natCast, add_right_inj]
  have hflip : ∀ p : Matrix (Fin 2) (Fin 2) (Matrix (Fin k) (Fin k) ℂ), ∀ l : ℤ,
      (mu p).trace = l → (mu (1 - p)).trace = ((-l : ℤ) : ℂ) := by
    intro p l h
    rw [mu_one_sub, Matrix.trace_neg, h, Int.cast_neg]
  have h0 : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have h1 : m.natAbs ≤ k := by rwa [Int.abs_eq_natAbs, Nat.cast_le] at hmk
  constructor
  · obtain ⟨p, hp, hnorm, htr⟩ := exists_attained h0 h1
    rw [← Int.cast_natCast (R := ℂ)] at htr
    rcases Int.natAbs_eq m with h | h
    · exact ⟨p, hp, (hiff hp m).mpr (by rw [htr, ← h]), hnorm.symm⟩
    · refine ⟨1 - p, hp.one_sub, (hiff hp.one_sub m).mpr ?_, by rw [mu_one_sub, norm_neg, hnorm]⟩
      rw [hflip p _ htr, ← h]
  · rintro r ⟨p, hp, hr, rfl⟩
    have htr := (hiff hp m).mp hr
    rcases Int.natAbs_eq m with h | h
    · refine lower_pos hp h0 h1 ?_
      have := (hiff hp m.natAbs).mpr (by rw [htr, ← h])
      exact_mod_cast this
    · rw [← norm_neg, ← mu_one_sub]
      refine lower_pos hp.one_sub h0 h1 ?_
      have := (hiff hp.one_sub m.natAbs).mpr (by rw [hflip p m htr]; congr 1; omega)
      exact_mod_cast this

end SoftSphere
