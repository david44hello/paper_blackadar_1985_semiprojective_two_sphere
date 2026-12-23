-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.System
import Mathlib

@[expose] public section

/-!
# Unitizations and kernels of characters
-/

namespace SoftSphere

universe u

open Filter Topology

namespace UnitizationShape

/-! ### Factoring star homomorphisms -/

section Factor

variable {B C D : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D]

/-- A star homomorphism with values in the range of an injective one factors through it. -/
theorem exists_factor_injective (φ : B →⋆ₙₐ[ℂ] D) (j : C →⋆ₙₐ[ℂ] D) (hj : Function.Injective j)
    (h : ∀ b, ∃ c, j c = φ b) : ∃ ψ : B →⋆ₙₐ[ℂ] C, ∀ b, j (ψ b) = φ b := by
  choose t ht using h
  exact ⟨{ toFun := t
           map_smul' := fun r x => hj (by simp only [ht, map_smul, MonoidHom.id_apply])
           map_zero' := hj (by simp only [ht, map_zero])
           map_add' := fun x y => hj (by simp only [ht, map_add])
           map_mul' := fun x y => hj (by simp only [ht, map_mul])
           map_star' := fun x => hj (by simp only [ht, map_star]) }, ht⟩

/-- A star homomorphism that vanishes on the kernel of a surjective one factors through it. -/
theorem exists_factor_surjective (φ : B →⋆ₙₐ[ℂ] D) (q : B →⋆ₙₐ[ℂ] C) (hq : Function.Surjective q)
    (h : ∀ b, q b = 0 → φ b = 0) : ∃ ψ : C →⋆ₙₐ[ℂ] D, ∀ b, ψ (q b) = φ b := by
  have hs : ∀ y, q (Function.surjInv hq y) = y := Function.surjInv_eq hq
  have key : ∀ {b c}, q b = q c → φ b = φ c := fun {b c} hbc => by
    rw [← sub_eq_zero, ← map_sub]
    exact h _ (by rw [map_sub, hbc, sub_self])
  exact ⟨{ toFun := fun y => φ (Function.surjInv hq y)
           map_smul' := fun r y => by
            rw [MonoidHom.id_apply, ← map_smul]
            exact key (by rw [map_smul, hs, hs])
           map_zero' := h _ (hs 0)
           map_add' := fun y z => by
            rw [← map_add]
            exact key (by rw [map_add, hs, hs, hs])
           map_mul' := fun y z => by
            rw [← map_mul]
            exact key (by rw [map_mul, hs, hs, hs])
           map_star' := fun y => by
            rw [← map_star]
            exact key (by rw [map_star, hs, hs]) }, fun b => key (hs _)⟩

end Factor

theorem continuous_starHom {B C : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C] (φ : B →⋆ₙₐ[ℂ] C) :
    Continuous φ :=
  AddMonoidHomClass.continuous_of_bound φ 1 fun b => by simpa using NonUnitalStarAlgHom.norm_apply_le φ b

/-! ### The unitization of a star homomorphism -/

theorem starLift_eq {A B : Type*} [NonUnitalCStarAlgebra A] [CStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) (x : Unitization ℂ A) :
    Unitization.starLift φ x = algebraMap ℂ B x.fst + φ x.snd := rfl

theorem starLift_inr {A B : Type*} [NonUnitalCStarAlgebra A] [CStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) (a : A) :
    Unitization.starLift φ (a : Unitization ℂ A) = φ a := by
  rw [starLift_eq, Unitization.fst_inr, Unitization.snd_inr, map_zero, zero_add]

section Unitize

variable {B C : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]

/-- The unital extension of a star homomorphism to the unitizations, `(z, b) ↦ (z, φ b)`. -/
noncomputable def plus (φ : B →⋆ₙₐ[ℂ] C) : Unitization ℂ B →⋆ₙₐ[ℂ] Unitization ℂ C :=
  (Unitization.starMap φ).toNonUnitalStarAlgHom

theorem plus_eq (φ : B →⋆ₙₐ[ℂ] C) (x : Unitization ℂ B) :
    plus φ x = Unitization.inl x.fst + Unitization.inr (φ x.snd) := by
  change Unitization.starMap φ x = _
  rw [Unitization.starMap_apply, Unitization.algebraMap_eq_inl]

@[simp]
theorem plus_fst (φ : B →⋆ₙₐ[ℂ] C) (x : Unitization ℂ B) : (plus φ x).fst = x.fst := by
  simp [plus_eq]

@[simp]
theorem plus_snd (φ : B →⋆ₙₐ[ℂ] C) (x : Unitization ℂ B) : (plus φ x).snd = φ x.snd := by
  simp [plus_eq]

theorem plus_inr (φ : B →⋆ₙₐ[ℂ] C) (b : B) : plus φ (b : Unitization ℂ B) = (φ b : Unitization ℂ C) := by
  simp [plus_eq]

theorem plus_surjective {φ : B →⋆ₙₐ[ℂ] C} (hφ : Function.Surjective φ) : Function.Surjective (plus φ) :=
  Unitization.starMap_surjective hφ

theorem plus_eq_zero {φ : B →⋆ₙₐ[ℂ] C} {x : Unitization ℂ B} :
    plus φ x = 0 ↔ ∃ b, φ b = 0 ∧ (b : Unitization ℂ B) = x := by
  constructor
  · intro h
    have h1 : x.fst = 0 := by rw [← plus_fst φ, h, Unitization.fst_zero]
    have h2 : φ x.snd = 0 := by rw [← plus_snd φ, h, Unitization.snd_zero]
    exact ⟨x.snd, h2, Unitization.ext (by simp [h1]) (by simp)⟩
  · rintro ⟨b, hb, rfl⟩
    rw [plus_inr, hb, Unitization.inr_zero]

theorem ker_plus (φ : B →⋆ₙₐ[ℂ] C) :
    {x | plus φ x = 0} = (Unitization.inr : B → Unitization ℂ B) '' {b | φ b = 0} :=
  Set.ext fun _ => plus_eq_zero

theorem isClosedEmbedding_inr : IsClosedEmbedding (Unitization.inr : B → Unitization ℂ B) :=
  (Unitization.isometry_inr (𝕜 := ℂ)).isClosedEmbedding

end Unitize

end UnitizationShape

open UnitizationShape

/-! ### New systems from old ones -/

section Systems

variable {C Q : Type u} [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra Q]
    {Qn : ℕ → Type u} [∀ n, NonUnitalCStarAlgebra (Qn n)]
    {π : C →⋆ₙₐ[ℂ] Q} {πn : ∀ n, C →⋆ₙₐ[ℂ] Qn n}

theorem IsSemiprojective.exists_lift {A : Type u} [NonUnitalCStarAlgebra A] (hA : IsSemiprojective A)
    (h : IsSystem π πn) (σ : A →⋆ₙₐ[ℂ] Q) :
    ∃ n, ∃ ψ : A →⋆ₙₐ[ℂ] Qn n, ∀ a c, πn n c = ψ a → π c = σ a :=
  hA C Q Qn π πn h.surj h.surjn h.mono h.closure_eq σ

/-- To check that maps form a system it is enough to approximate the elements of the kernel. -/
theorem IsSystem.of_approx (hs : Function.Surjective π) (hsn : ∀ n, Function.Surjective (πn n))
    (hm : ∀ n c, πn n c = 0 → πn (n + 1) c = 0) (h0 : ∀ n c, πn n c = 0 → π c = 0)
    (happ : ∀ c, π c = 0 → ∀ ε : ℝ, 0 < ε → ∃ n d, πn n d = 0 ∧ dist c d < ε) : IsSystem π πn := by
  refine ⟨hs, hsn, hm, Set.Subset.antisymm (fun c hc => ?_) (closure_minimal ?_ ?_)⟩
  · refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨n, d, hd, hcd⟩ := happ c hc ε hε
    exact ⟨d, Set.mem_iUnion.mpr ⟨n, hd⟩, hcd⟩
  · exact Set.iUnion_subset fun n c hc => h0 n c hc
  · exact isClosed_eq (continuous_starHom π) continuous_const

theorem IsSystem.exists_approx (h : IsSystem π πn) {c : C} (hc : π c = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ n d, πn n d = 0 ∧ dist c d < ε := by
  have hmem : c ∈ closure (⋃ n, {c : C | πn n c = 0}) := h.closure_eq ▸ hc
  obtain ⟨d, hd, hcd⟩ := Metric.mem_closure_iff.mp hmem ε hε
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hd
  exact ⟨n, d, hn, hcd⟩

/-- The unitizations of a system form a system. -/
theorem IsSystem.plus (h : IsSystem π πn) : IsSystem (plus π) fun n => plus (πn n) := by
  refine ⟨plus_surjective h.surj, fun n => plus_surjective (h.surjn n), fun n x hx => ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := plus_eq_zero.mp hx
    exact plus_eq_zero.mpr ⟨c, h.mono n c hc, rfl⟩
  · simp only [ker_plus]
    rw [h.closure_eq, ← isClosedEmbedding_inr.closure_image_eq, Set.image_iUnion]

/-- A system may be started at a later quotient. -/
theorem IsSystem.shift (h : IsSystem π πn) (m : ℕ) :
    ∃ (τ : Qn m →⋆ₙₐ[ℂ] Q) (τn : ∀ k, Qn m →⋆ₙₐ[ℂ] Qn (m + k)), (∀ c, τ (πn m c) = π c) ∧
      (∀ k c, τn k (πn m c) = πn (m + k) c) ∧ IsSystem (Qn := fun k => Qn (m + k)) τ τn := by
  obtain ⟨τ, hτ⟩ := h.exists_factor m
  choose τn hτn using fun k =>
    exists_factor_surjective (πn (m + k)) (πn m) (h.surjn m) fun c => h.mono_le (Nat.le_add_right m k)
  refine ⟨τ, τn, hτ, hτn, .of_approx (fun q => ?_) (fun k q => ?_) (fun k y hy => ?_) (fun k y hy => ?_)
    fun y hy ε hε => ?_⟩
  · obtain ⟨c, rfl⟩ := h.surj q
    exact ⟨_, hτ c⟩
  · obtain ⟨c, rfl⟩ := h.surjn (m + k) q
    exact ⟨_, hτn k c⟩
  · obtain ⟨c, rfl⟩ := h.surjn m y
    rw [hτn] at hy ⊢
    exact h.mono _ c hy
  · obtain ⟨c, rfl⟩ := h.surjn m y
    rw [hτn] at hy
    rw [hτ]
    exact h.map_eq_zero hy
  · obtain ⟨c, rfl⟩ := h.surjn m y
    rw [hτ] at hy
    obtain ⟨n, d, hd, hcd⟩ := h.exists_approx hy hε
    refine ⟨n, πn m d, by rw [hτn]; exact h.mono_le (Nat.le_add_left n m) hd, lt_of_le_of_lt ?_ hcd⟩
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact NonUnitalStarAlgHom.norm_apply_le (πn m) _

/-- The corners of a system by a projection form a system. -/
theorem IsSystem.corner (h : IsSystem π πn) {p : C} (hp : IsStarProjection p)
    {R R' : Type u} [NonUnitalCStarAlgebra R] [NonUnitalCStarAlgebra R']
    {Rn : ℕ → Type u} [∀ n, NonUnitalCStarAlgebra (Rn n)]
    {ι : R →⋆ₙₐ[ℂ] C} {ι' : R' →⋆ₙₐ[ℂ] Q} {ιn : ∀ n, Rn n →⋆ₙₐ[ℂ] Qn n}
    (hι : Function.Injective ι) (hι' : Function.Injective ι') (hιn : ∀ n, Function.Injective (ιn n))
    (hr : Set.range ι = {x | p * x * p = x}) (hr' : Set.range ι' = {x | π p * x * π p = x})
    (hrn : ∀ n, Set.range (ιn n) = {x | πn n p * x * πn n p = x})
    {ρ : R →⋆ₙₐ[ℂ] R'} {ρn : ∀ n, R →⋆ₙₐ[ℂ] Rn n}
    (hρ : ∀ r, ι' (ρ r) = π (ι r)) (hρn : ∀ n r, ιn n (ρn n r) = πn n (ι r)) : IsSystem ρ ρn := by
  have hcut : ∀ c, ∃ r, ι r = p * c * p := fun c => by
    have : p * c * p ∈ Set.range ι := by
      rw [hr]
      change p * (p * c * p) * p = p * c * p
      simp only [mul_assoc, hp.isIdempotentElem.eq]
      rw [← mul_assoc p p, hp.isIdempotentElem.eq]
    exact this
  have hzero : ∀ r, ρ r = 0 ↔ π (ι r) = 0 := fun r => by
    rw [← hρ, map_eq_zero_iff ι' hι']
  have hzeron : ∀ n r, ρn n r = 0 ↔ πn n (ι r) = 0 := fun n r => by
    rw [← hρn, map_eq_zero_iff (ιn n) (hιn n)]
  refine .of_approx (fun y => ?_) (fun n y => ?_) (fun n r hy => ?_) (fun n r hy => ?_) fun r hy ε hε => ?_
  · obtain ⟨c, hc⟩ := h.surj (ι' y)
    obtain ⟨r, hrc⟩ := hcut c
    refine ⟨r, hι' ?_⟩
    have hy : π p * ι' y * π p = ι' y := hr'.subset ⟨y, rfl⟩
    rw [hρ, hrc, map_mul, map_mul, hc, hy]
  · obtain ⟨c, hc⟩ := h.surjn n (ιn n y)
    obtain ⟨r, hrc⟩ := hcut c
    refine ⟨r, hιn n ?_⟩
    have hy : πn n p * ιn n y * πn n p = ιn n y := (hrn n).subset ⟨y, rfl⟩
    rw [hρn, hrc, map_mul, map_mul, hc, hy]
  · exact (hzeron _ _).mpr (h.mono _ _ ((hzeron _ _).mp hy))
  · exact (hzero _).mpr (h.map_eq_zero ((hzeron _ _).mp hy))
  · obtain ⟨n, d, hd, hrd⟩ := h.exists_approx ((hzero _).mp hy) hε
    obtain ⟨s, hs⟩ := hcut d
    refine ⟨n, s, (hzeron _ _).mpr (by rw [hs, map_mul, map_mul, hd, mul_zero, zero_mul]), lt_of_le_of_lt ?_ hrd⟩
    have hrr : p * ι r * p = ι r := hr.subset ⟨r, rfl⟩
    have e : ι (r - s) = p * (ι r - d) * p := by
      rw [map_sub, hs, mul_sub, sub_mul, hrr]
    rw [dist_eq_norm, dist_eq_norm, ← NonUnitalStarAlgHom.norm_map ι hι, e]
    have hp1 : ‖p‖ ≤ 1 := hp.norm_le
    calc ‖p * (ι r - d) * p‖ ≤ ‖p‖ * ‖ι r - d‖ * ‖p‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ 1 * ‖ι r - d‖ * 1 := by gcongr
      _ = ‖ι r - d‖ := by ring

/-- A homomorphism from a unitization lifts, if the image of the unit lifts to a projection in `C`. -/
theorem IsSystem.exists_lift_unitization (h : IsSystem π πn) {A : Type u} [NonUnitalCStarAlgebra A]
    (hA : IsSemiprojective A) (σ : Unitization ℂ A →⋆ₙₐ[ℂ] Q) {p : C} (hp : IsStarProjection p) (hpσ : π p = σ 1) :
    ∃ n, ∃ ψ : Unitization ℂ A →⋆ₙₐ[ℂ] Qn n, ∀ a c, πn n c = ψ a → π c = σ a := by
  obtain ⟨R, _, ι, hι, hι1, hr⟩ := SystemAux.exists_corner_single hp
  obtain ⟨R', _, ι', hι', hι1', hr'⟩ := SystemAux.exists_corner_single (hp.map π)
  choose Rn iRn ιn hιn hιn1 hrn using fun n => SystemAux.exists_corner_single (hp.map (πn n))
  have hιp : ∀ r, p * ι r * p = ι r := fun r => hr.subset ⟨r, rfl⟩
  obtain ⟨ρ, hρ⟩ := exists_factor_injective (π.comp ι) ι' hι' fun r => by
    have : π (ι r) ∈ Set.range ι' := by
      rw [hr']
      change π p * π (ι r) * π p = π (ι r)
      rw [← map_mul, ← map_mul, hιp]
    exact this
  choose ρn hρn using fun n => exists_factor_injective ((πn n).comp ι) (ιn n) (hιn n) fun r => by
    have : πn n (ι r) ∈ Set.range (ιn n) := by
      rw [hrn]
      change πn n p * πn n (ι r) * πn n p = πn n (ι r)
      rw [← map_mul, ← map_mul, hιp]
    exact this
  have hs : IsSystem ρ ρn := h.corner hp hι hι' hιn hr hr' hrn hρ hρn
  obtain ⟨σ', hσ'⟩ := exists_factor_injective (σ.comp (Unitization.inrNonUnitalStarAlgHom ℂ A)) ι' hι' fun a => by
    have : σ (a : Unitization ℂ A) ∈ Set.range ι' := by
      rw [hr']
      change π p * σ a * π p = σ a
      rw [hpσ, ← map_mul, ← map_mul, one_mul, mul_one]
    exact this
  obtain ⟨n, ψ, hψ⟩ := hA.exists_lift hs σ'
  refine ⟨n, (ιn n).comp (Unitization.starLift ψ).toNonUnitalStarAlgHom, fun x c hc => ?_⟩
  obtain ⟨r, hrx⟩ := hs.surjn n (ψ x.snd)
  have h1 : πn n c = πn n (x.fst • p + ι r) := by
    rw [hc]
    change ιn n (Unitization.starLift ψ x) = _
    rw [starLift_eq, map_add, map_add, map_smul, Algebra.algebraMap_eq_smul_one, map_smul, hιn1]
    congr 1
    rw [← hrx]
    exact hρn n r
  have h2 : π (ι r) = σ (x.snd : Unitization ℂ A) := by
    have h3 : ι' (σ' x.snd) = σ (x.snd : Unitization ℂ A) := hσ' x.snd
    rw [← h3, ← hψ _ _ hrx]
    exact (hρ r).symm
  rw [h.map_eq h1, map_add, map_smul, hpσ, h2, ← map_smul, ← map_add]
  congr 1
  exact Unitization.ext (by simp) (by simp)

end Systems

/-! ### Semiprojective algebras -/

section Character

variable {A B : Type*} [NonUnitalCStarAlgebra A] [CStarAlgebra B]

/-- The unitization of the kernel of a character of `B` is `B`. -/
theorem bijective_starLift (χ : B →⋆ₐ[ℂ] ℂ) (j : A →⋆ₙₐ[ℂ] B) (hj : Function.Injective j)
    (hrange : Set.range j = {b | χ b = 0}) : Function.Bijective (Unitization.starLift j) := by
  have hχ : ∀ a, χ (j a) = 0 := fun a => hrange.subset ⟨a, rfl⟩
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    rw [starLift_eq] at hx
    have h1 : x.fst = 0 := by simpa [hχ, AlgHomClass.commutes] using congrArg χ hx
    rw [h1, map_zero, zero_add] at hx
    exact Unitization.ext h1 ((map_eq_zero_iff j hj).mp hx)
  · intro b
    have hb : b - algebraMap ℂ B (χ b) ∈ Set.range j := by
      rw [hrange]
      change χ _ = 0
      simp [AlgHomClass.commutes]
    obtain ⟨a, ha⟩ := hb
    refine ⟨Unitization.inl (χ b) + (a : Unitization ℂ A), ?_⟩
    rw [map_add, starLift_inr, ha, starLift_eq, Unitization.fst_inl, Unitization.snd_inl, map_zero, add_zero,
      add_sub_cancel]

end Character

/-- The kernel of a character of a unital semiprojective algebra is semiprojective. -/
theorem IsSemiprojective.ker_character {A B : Type u} [NonUnitalCStarAlgebra A] [CStarAlgebra B]
    (hB : IsSemiprojective B) (χ : B →⋆ₐ[ℂ] ℂ) (j : A →⋆ₙₐ[ℂ] B) (hj : Function.Injective j)
    (hrange : Set.range j = {b | χ b = 0}) : IsSemiprojective A := by
  intro C Q _ _ Qn _ π πn hπ hπn hmono hcl σ
  have h : IsSystem π πn := ⟨hπ, hπn, hmono, hcl⟩
  let e : Unitization ℂ A ≃⋆ₐ[ℂ] B := StarAlgEquiv.ofBijective (Unitization.starLift j) (bijective_starLift χ j hj hrange)
  have he : ∀ a : A, e.symm (j a) = a := fun a => by
    rw [StarAlgEquiv.symm_apply_eq]
    exact (starLift_inr j a).symm
  obtain ⟨σ', hσ'⟩ : ∃ σ' : B →⋆ₙₐ[ℂ] Unitization ℂ Q, ∀ a, σ' (j a) = (σ a : Unitization ℂ Q) :=
    ⟨(plus σ).comp (StarAlgHom.ofClass e.symm).toNonUnitalStarAlgHom, fun a => by
      change plus σ (e.symm (j a)) = _
      rw [he, plus_inr]⟩
  obtain ⟨n, ψ, hψ⟩ := hB.exists_lift h.plus σ'
  obtain ⟨ψ', hψ'⟩ := exists_factor_injective (ψ.comp j) (Unitization.inrNonUnitalStarAlgHom ℂ (Qn n))
    Unitization.inr_injective fun a => by
      obtain ⟨c, hc⟩ := h.plus.surjn n (ψ (j a))
      have h1 := hψ _ _ hc
      rw [hσ'] at h1
      have h2 : c.fst = 0 := by rw [← plus_fst π, h1, Unitization.fst_inr]
      refine ⟨πn n c.snd, ?_⟩
      change ((πn n c.snd : Qn n) : Unitization ℂ (Qn n)) = ψ (j a)
      rw [← hc]
      exact Unitization.ext (by simp [h2]) (by simp)
  refine ⟨n, ψ', fun a c hc => ?_⟩
  have h1 : plus (πn n) (c : Unitization ℂ C) = ψ (j a) := by
    rw [plus_inr, hc]
    exact hψ' a
  have h2 := hψ _ _ h1
  rw [hσ', plus_inr] at h2
  exact Unitization.inr_injective h2

/-- The unitization of a semiprojective algebra is semiprojective. -/
theorem IsSemiprojective.unitization {A : Type u} [NonUnitalCStarAlgebra A] (hA : IsSemiprojective A) :
    IsSemiprojective (Unitization ℂ A) := by
  intro C Q _ _ Qn _ π πn hπ hπn hmono hcl σ
  have h : IsSystem π πn := ⟨hπ, hπn, hmono, hcl⟩
  obtain ⟨f, hf, hev⟩ := h.exists_projection ((IsStarProjection.one (Unitization ℂ A)).map σ)
  obtain ⟨m, hm⟩ := hev.exists
  obtain ⟨τ, τn, hτ, hτn, hs⟩ := h.shift m
  obtain ⟨k, ψ, hψ⟩ := hs.exists_lift_unitization hA σ hm (by rw [hτ, hf])
  refine ⟨m + k, ψ, fun a c hc => ?_⟩
  rw [← hτ]
  exact hψ a _ (by rw [hτn, hc])

/-! ### Limits of norms -/

section Norms

variable {D E : Type*} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E]
  {En : ℕ → Type*} [∀ n, NonUnitalCStarAlgebra (En n)] {π : D →⋆ₙₐ[ℂ] E} {πn : ∀ n, D →⋆ₙₐ[ℂ] En n}

open SystemAux in
theorem eventually_norm_lt_of_ker (h0 : ∀ y, π y = 0 → Tendsto (fun n => ‖πn n y‖) atTop (𝓝 0)) (x : D) {r : ℝ}
    (hr : ‖π x‖ < r) : ∀ᶠ n in atTop, ‖πn n x‖ < r := by
  have hsa : ∀ x : D, IsSelfAdjoint x → ∀ r : ℝ, ‖π x‖ < r → ∀ᶠ n in atTop, ‖πn n x‖ < r := by
    intro x hx r hr
    have hs : 0 ≤ ‖π x‖ := norm_nonneg _
    have hz : π (x - cfcₙ (trunc ‖π x‖) x) = 0 := by
      rw [map_sub, map_trunc π hs hx, trunc_of_norm_le (hx.map π) le_rfl, sub_self]
    filter_upwards [(h0 _ hz).eventually_lt_const (sub_pos.mpr hr)] with n hn
    have h1 : ‖πn n (cfcₙ (trunc ‖π x‖) x)‖ ≤ ‖π x‖ :=
      (NonUnitalStarAlgHom.norm_apply_le (πn n) _).trans (norm_trunc_le hs x)
    have e : πn n x = πn n (x - cfcₙ (trunc ‖π x‖) x) + πn n (cfcₙ (trunc ‖π x‖) x) := by
      rw [← map_add, sub_add_cancel]
    rw [e]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hr
  have h1 : ‖π (star x * x)‖ < r * r := by
    rw [map_mul, map_star, CStarRing.norm_star_mul_self]
    exact mul_self_lt_mul_self (norm_nonneg _) hr
  filter_upwards [hsa _ (IsSelfAdjoint.star_mul_self x) _ h1] with n hn
  rw [map_mul, map_star, CStarRing.norm_star_mul_self] at hn
  exact lt_of_mul_self_lt_mul_self₀ hr0.le hn

/-- If the norms tend to `0` on the kernel of `π` and are bounded below by the norm of `π`, they tend to the norm
of `π` everywhere. -/
theorem tendsto_norm_of_ker (h0 : ∀ y, π y = 0 → Tendsto (fun n => ‖πn n y‖) atTop (𝓝 0))
    (hle : ∀ n x, ‖π x‖ ≤ ‖πn n x‖) (x : D) : Tendsto (fun n => ‖πn n x‖) atTop (𝓝 ‖π x‖) :=
  tendsto_order.mpr ⟨fun _ hr => Eventually.of_forall fun n => hr.trans_le (hle n x),
    fun _ hr => eventually_norm_lt_of_ker h0 x hr⟩

end Norms

/-! ### Strong shape systems -/

section Shape

variable {B : ℕ → Type u} [∀ n, NonUnitalCStarAlgebra (B n)] {f : ∀ n, B n →⋆ₙₐ[ℂ] B (n + 1)}
  {L : Type u} [NonUnitalCStarAlgebra L] {g : ∀ n, B n →⋆ₙₐ[ℂ] L}

theorem IsCStarLimit.map_trans (h : IsCStarLimit f g) (n k : ℕ) (b : B n) : g (n + k) (trans f n k b) = g n b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    exact DFunLike.congr_fun (h.comm (n + k)) (trans f n k b)

theorem trans_plus (n k : ℕ) (x : Unitization ℂ (B n)) :
    trans (B := fun n => Unitization ℂ (B n)) (fun n => plus (f n)) n k x = plus (trans f n k) x := by
  induction k with
  | zero => exact Unitization.ext (by rw [plus_fst]; rfl) (by rw [plus_snd]; rfl)
  | succ k ih =>
    change plus (f (n + k)) (trans (B := fun n => Unitization ℂ (B n)) (fun n => plus (f n)) n k x) = _
    rw [ih]
    exact Unitization.ext (by simp) (by simp only [plus_snd]; rfl)

/-- The unitization of a limit is the limit of the unitizations. -/
theorem IsCStarLimit.plus (h : IsCStarLimit f g) :
    IsCStarLimit (B := fun n => Unitization ℂ (B n)) (fun n => plus (f n)) (fun n => plus (g n)) := by
  refine ⟨fun n => ?_, ?_, fun n x => ?_⟩
  · refine DFunLike.ext _ _ fun x => ?_
    change UnitizationShape.plus (g (n + 1)) (UnitizationShape.plus (f n) x) = _
    exact Unitization.ext (by simp) (by simpa using DFunLike.congr_fun (h.comm n) x.snd)
  · intro x
    have hx : Unitization.inl x.fst + (x.snd : Unitization ℂ L) = x := Unitization.inl_fst_add_inr_snd_eq x
    rw [← hx]
    refine map_mem_closure (f := fun a : L => Unitization.inl x.fst + (a : Unitization ℂ L))
      (continuous_const.add isClosedEmbedding_inr.continuous) (h.dense x.snd) fun a ha => ?_
    obtain ⟨n, b, rfl⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨n, Unitization.inl x.fst + (b : Unitization ℂ (B n)), by simp [plus_eq]⟩
  · simp only [trans_plus]
    refine tendsto_norm_of_ker (fun y hy => ?_) (fun k y => ?_) x
    · obtain ⟨b, hb, rfl⟩ := plus_eq_zero.mp hy
      simp only [plus_inr, Unitization.norm_inr]
      simpa [hb] using h.norm n b
    · have e : UnitizationShape.plus (g n) y =
          UnitizationShape.plus (g (n + k)) (UnitizationShape.plus (trans f n k) y) :=
        Unitization.ext (by simp) (by simp [h.map_trans])
      rw [e]
      exact NonUnitalStarAlgHom.norm_apply_le _ _

end Shape

/-- If `A` has a strong shape system, so has its unitization. -/
theorem HasStrongShapeSystem.unitization {A : Type u} [NonUnitalCStarAlgebra A] (hA : HasStrongShapeSystem A) :
    HasStrongShapeSystem (Unitization ℂ A) := by
  obtain ⟨B, _, f, g, hsep, hsemi, hlim⟩ := hA
  refine ⟨fun n => Unitization ℂ (B n), fun n => inferInstance, fun n => plus (f n), fun n => plus (g n),
    fun n => ?_, fun n => (hsemi n).unitization, hlim.plus⟩
  have := hsep n
  exact (Unitization.uniformEquivProd (𝕜 := ℂ) (A := B n)).symm.surjective.denseRange.separableSpace
    (Unitization.uniformEquivProd (𝕜 := ℂ) (A := B n)).symm.continuous

section KerCharacter

variable {D : Type*} [CStarAlgebra D]

/-- The kernel of a character. -/
def characterKer (χ : D →⋆ₐ[ℂ] ℂ) : NonUnitalStarSubalgebra ℂ D where
  carrier := {d | χ d = 0}
  zero_mem' := map_zero χ
  add_mem' {x y} hx hy := by
    change χ (x + y) = 0
    rw [map_add, hx, hy, add_zero]
  smul_mem' r x hx := by
    change χ (r • x) = 0
    rw [map_smul, hx, smul_zero]
  mul_mem' {x y} hx _ := by
    change χ (x * y) = 0
    rw [map_mul, hx, zero_mul]
  star_mem' {x} hx := by
    change χ (star x) = 0
    rw [map_star, hx, star_zero]

theorem isClosed_characterKer (χ : D →⋆ₐ[ℂ] ℂ) : IsClosed (characterKer χ : Set D) :=
  isClosed_eq (map_continuous χ) continuous_const

/-- The kernel of a character as a `C*`-algebra with its inclusion. -/
theorem exists_characterKer {D : Type u} [CStarAlgebra D] (χ : D →⋆ₐ[ℂ] ℂ) :
    ∃ (K : Type u) (_ : NonUnitalCStarAlgebra K) (i : K →⋆ₙₐ[ℂ] D),
      Function.Injective i ∧ Set.range i = {d | χ d = 0} := by
  let i1 : NonUnitalCStarAlgebra (characterKer χ) :=
    NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _ (h_closed := isClosed_characterKer χ)
  exact ⟨characterKer χ, i1,
    { toFun := Subtype.val
      map_smul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_star' := fun _ => rfl }, Subtype.val_injective, Subtype.range_val⟩

end KerCharacter

/-- A `C*`-algebra which embeds into a separable one is separable. -/
theorem separableSpace_of_injective' {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [TopologicalSpace.SeparableSpace B] (φ : A →⋆ₙₐ[ℂ] B) (hφ : Function.Injective φ) :
    TopologicalSpace.SeparableSpace A := by
  have hB : SecondCountableTopology B := UniformSpace.secondCountable_of_separable B
  have hA : SecondCountableTopology A :=
    (NonUnitalStarAlgHom.isometry φ hφ).isEmbedding.isInducing.secondCountableTopology
  infer_instance

/-- The kernel of a character of a limit of unital semiprojective algebras along unital maps has a strong shape system. -/
theorem HasStrongShapeSystem.ker_character {S : ℕ → Type u} [∀ n, CStarAlgebra (S n)] {D : Type u} [CStarAlgebra D]
    {f : ∀ n, S n →⋆ₐ[ℂ] S (n + 1)} {g : ∀ n, S n →⋆ₐ[ℂ] D}
    (hsep : ∀ n, TopologicalSpace.SeparableSpace (S n)) (hsemi : ∀ n, IsSemiprojective (S n))
    (hlim : IsCStarLimit (fun n => (f n).toNonUnitalStarAlgHom) (fun n => (g n).toNonUnitalStarAlgHom))
    {A : Type u} [NonUnitalCStarAlgebra A] (χ : D →⋆ₐ[ℂ] ℂ) (j : A →⋆ₙₐ[ℂ] D) (hj : Function.Injective j)
    (hrange : Set.range j = {d | χ d = 0}) : HasStrongShapeSystem A := by
  choose K iK i hi hir using fun n => exists_characterKer (χ.comp (g n))
  have hχi : ∀ n x, χ (g n (i n x)) = 0 := fun n x => (hir n).subset ⟨x, rfl⟩
  have hcomm : ∀ n s, g (n + 1) (f n s) = g n s := fun n s => DFunLike.congr_fun (hlim.comm n) s
  choose f' hf' using fun n => exists_factor_injective ((f n).toNonUnitalStarAlgHom.comp (i n)) (i (n + 1)) (hi _)
    fun x => by
      have : f n (i n x) ∈ Set.range (i (n + 1)) := by
        rw [hir]
        change χ (g (n + 1) (f n (i n x))) = 0
        rw [hcomm, hχi]
      exact this
  choose g' hg' using fun n => exists_factor_injective ((g n).toNonUnitalStarAlgHom.comp (i n)) j hj
    fun x => by
      have : g n (i n x) ∈ Set.range j := by
        rw [hrange]
        exact hχi n x
      exact this
  have hjn : ∀ a, ‖j a‖ = ‖a‖ := NonUnitalStarAlgHom.norm_map j hj
  have htrans : ∀ n k x, i (n + k) (trans f' n k x) =
      trans (fun n => (f n).toNonUnitalStarAlgHom) n k (i n x) := by
    intro n k x
    induction k with
    | zero => rfl
    | succ k ih =>
      change i (n + k + 1) (f' (n + k) (trans f' n k x)) = f (n + k) (trans _ n k (i n x))
      rw [← ih]
      exact hf' (n + k) _
  refine ⟨K, iK, f', g', fun n => ?_, fun n => ?_, ⟨fun n => ?_, ?_, fun n b => ?_⟩⟩
  · have := hsep n
    exact separableSpace_of_injective' (i n) (hi n)
  · exact (hsemi n).ker_character (χ.comp (g n)) (i n) (hi n) (hir n)
  · refine DFunLike.ext _ _ fun x => hj ?_
    change j (g' (n + 1) (f' n x)) = j (g' n x)
    rw [hg', hg']
    change g (n + 1) (i (n + 1) (f' n x)) = g n (i n x)
    rw [hf']
    exact hcomm n _
  · intro a
    have hc : Continuous fun d : D => d - algebraMap ℂ D (χ d) :=
      continuous_id.sub ((continuous_algebraMap ℂ D).comp (continuous_starHom χ.toNonUnitalStarAlgHom))
    have ha : χ (j a) = 0 := hrange.subset ⟨a, rfl⟩
    have hmem : j a ∈ closure (j '' ⋃ n, Set.range (g' n)) := by
      have h1 := map_mem_closure hc (hlim.dense (j a)) (t := j '' ⋃ n, Set.range (g' n)) fun d hd => by
        obtain ⟨n, s, rfl⟩ := Set.mem_iUnion.mp hd
        have hs : s - algebraMap ℂ (S n) (χ (g n s)) ∈ Set.range (i n) := by
          rw [hir]
          change χ (g n _) = 0
          simp [AlgHomClass.commutes]
        obtain ⟨x, hx⟩ := hs
        refine ⟨g' n x, Set.mem_iUnion.mpr ⟨n, x, rfl⟩, ?_⟩
        rw [hg']
        change g n (i n x) = g n s - algebraMap ℂ D (χ (g n s))
        rw [hx, map_sub, AlgHomClass.commutes]
      simpa [ha] using h1
    rw [(NonUnitalStarAlgHom.isometry j hj).isClosedEmbedding.closure_image_eq] at hmem
    obtain ⟨a', ha', haa⟩ := hmem
    rwa [← hj haa]
  · have e : ‖g' n b‖ = ‖g n (i n b)‖ := by rw [← hjn, hg']; rfl
    rw [e]
    have := hlim.norm n (i n b)
    simp only [← htrans, NonUnitalStarAlgHom.norm_map (i _) (hi _)] at this
    exact this

end SoftSphere
