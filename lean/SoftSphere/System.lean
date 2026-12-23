-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Defs
import Mathlib

@[expose] public section

/-!
# Quotients by an increasing sequence of ideals
-/

namespace SoftSphere

open scoped CStarAlgebra

universe u v

/-- The situation in the definition of semiprojectivity: `π` is the quotient map by the closure of the union of an
increasing sequence of ideals, and `πn n` is the quotient map by the `n`-th ideal. -/
structure IsSystem {C Q : Type u} [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra Q]
    {Qn : ℕ → Type u} [∀ n, NonUnitalCStarAlgebra (Qn n)]
    (π : C →⋆ₙₐ[ℂ] Q) (πn : ∀ n, C →⋆ₙₐ[ℂ] Qn n) : Prop where
  surj : Function.Surjective π
  surjn : ∀ n, Function.Surjective (πn n)
  mono : ∀ n c, πn n c = 0 → πn (n + 1) c = 0
  closure_eq : {c : C | π c = 0} = closure (⋃ n, {c : C | πn n c = 0})

namespace SystemAux

section Calculus

variable {B : Type*} [NonUnitalCStarAlgebra B]

/-- The continuous function which is `0` below `1/4`, `1` above `3/4` and linear in between. -/
noncomputable def ramp (t : ℝ) : ℝ := max 0 (min 1 (2 * t - 2⁻¹))

@[fun_prop]
theorem continuous_ramp : Continuous ramp := by
  unfold ramp; fun_prop

theorem ramp_zero : ramp 0 = 0 := by
  norm_num [ramp]

theorem ramp_one : ramp 1 = 1 := by
  norm_num [ramp]

theorem ramp_of_le {t : ℝ} (ht : t ≤ 1 / 4) : ramp t = 0 := by
  unfold ramp
  rw [max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

theorem ramp_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : ramp t = 1 := by
  unfold ramp
  rw [min_eq_left (by linarith)]
  norm_num

/-- Away from the middle interval the ramp takes only the values `0` and `1`. -/
theorem ramp_eq_zero_or_one {t : ℝ} (ht : |t * t - t| < 3 / 16) : ramp t = 0 ∨ ramp t = 1 := by
  rcases le_or_gt t (1 / 4) with h | h
  · exact Or.inl (ramp_of_le h)
  rcases le_or_gt (3 / 4) t with h' | h'
  · exact Or.inr (ramp_of_ge h')
  · have := (abs_lt.mp ht).1
    nlinarith

theorem abs_ramp_sub_le {t : ℝ} (ht : |t * t - t| < 3 / 16) : |ramp t - t| ≤ 4 * |t * t - t| := by
  have key : |t * t - t| = |t| * |t - 1| := by rw [← abs_mul]; ring_nf
  rcases le_or_gt t (1 / 4) with h | h
  · rw [ramp_of_le h, key, zero_sub, abs_neg]
    have : 3 / 4 ≤ |t - 1| := by rw [abs_of_nonpos (by linarith)]; linarith
    nlinarith [abs_nonneg t]
  rcases le_or_gt (3 / 4) t with h' | h'
  · rw [ramp_of_ge h', key, abs_sub_comm 1 t, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t)]
    nlinarith [abs_nonneg (t - 1)]
  · have := (abs_lt.mp ht).1
    nlinarith

theorem cfcₙ_mul_self_sub {y : B} (hy : IsSelfAdjoint y) :
    cfcₙ (fun t : ℝ => t * t - t) y = y * y - y := by
  rw [cfcₙ_sub (fun t : ℝ => t * t) (fun t : ℝ => t) y, cfcₙ_mul (fun t : ℝ => t) (fun t : ℝ => t) y,
    cfcₙ_id' ℝ y]

theorem abs_mul_self_sub_le {y : B} (hy : IsSelfAdjoint y) {t : ℝ} (ht : t ∈ quasispectrum ℝ y) :
    |t * t - t| ≤ ‖y * y - y‖ := by
  rw [← cfcₙ_mul_self_sub hy, ← Real.norm_eq_abs]
  exact norm_apply_le_norm_cfcₙ (fun t : ℝ => t * t - t) y ht

/-- A self-adjoint element which is almost idempotent is turned into a projection by the ramp. -/
theorem isStarProjection_ramp {y : B} (hy : IsSelfAdjoint y) (h : ‖y * y - y‖ < 3 / 16) :
    IsStarProjection (cfcₙ ramp y) := by
  refine ⟨?_, cfcₙ_predicate ramp y⟩
  change cfcₙ ramp y * cfcₙ ramp y = cfcₙ ramp y
  rw [← cfcₙ_mul ramp ramp y continuous_ramp.continuousOn ramp_zero continuous_ramp.continuousOn ramp_zero]
  refine cfcₙ_congr fun t ht => ?_
  rcases ramp_eq_zero_or_one ((abs_mul_self_sub_le hy ht).trans_lt h) with h0 | h1
  · simp [h0]
  · simp [h1]

theorem norm_ramp_sub_le {y : B} (hy : IsSelfAdjoint y) (h : ‖y * y - y‖ < 3 / 16) :
    ‖cfcₙ ramp y - y‖ ≤ 4 * ‖y * y - y‖ := by
  have e : cfcₙ ramp y - y = cfcₙ (fun t : ℝ => ramp t - t) y := by
    rw [cfcₙ_sub ramp (fun t : ℝ => t) y continuous_ramp.continuousOn ramp_zero, cfcₙ_id' ℝ y]
  rw [e]
  refine norm_cfcₙ_le fun t ht => ?_
  have h1 := abs_mul_self_sub_le hy ht
  rw [Real.norm_eq_abs]
  exact (abs_ramp_sub_le (h1.trans_lt h)).trans (by linarith)

/-- The ramp fixes projections. -/
theorem ramp_of_isStarProjection {e : B} (he : IsStarProjection e) : cfcₙ ramp e = e := by
  have hs := (isStarProjection_iff_quasispectrum_subset_and_isSelfAdjoint.mp he).1
  have hsa : IsSelfAdjoint e := he.isSelfAdjoint
  conv_rhs => rw [← cfcₙ_id' ℝ e]
  refine cfcₙ_congr fun t ht => ?_
  rcases hs ht with h0 | h1
  · rw [h0]; exact ramp_zero
  · rw [h1]; exact ramp_one

theorem map_ramp {B' : Type*} [NonUnitalCStarAlgebra B'] (φ : B →⋆ₙₐ[ℂ] B') {y : B} (hy : IsSelfAdjoint y) :
    φ (cfcₙ ramp y) = cfcₙ ramp (φ y) :=
  φ.map_cfcₙ ramp y continuous_ramp.continuousOn ramp_zero (map_continuous φ) hy (hy.map φ)

/-- Near an almost projection there is a projection with the same image under every homomorphism which maps the
given element to a projection. -/
theorem exists_isStarProjection_near {y : B} (hy : IsSelfAdjoint y) (h : ‖y * y - y‖ < 3 / 16) :
    ∃ P : B, IsStarProjection P ∧ ‖P - y‖ ≤ 4 * ‖y * y - y‖ ∧
      ∀ (B' : Type v) [NonUnitalCStarAlgebra B'] (φ : B →⋆ₙₐ[ℂ] B'), IsStarProjection (φ y) → φ P = φ y :=
  ⟨cfcₙ ramp y, isStarProjection_ramp hy h, norm_ramp_sub_le hy h, fun B' _ φ hφ => by
    rw [map_ramp φ hy, ramp_of_isStarProjection hφ]⟩

/-- Truncation of a real number at the levels `-s` and `s`. -/
noncomputable def trunc (s t : ℝ) : ℝ := max (-s) (min s t)

@[fun_prop]
theorem continuous_trunc (s : ℝ) : Continuous (trunc s) := by
  unfold trunc; fun_prop

theorem trunc_zero {s : ℝ} (hs : 0 ≤ s) : trunc s 0 = 0 := by
  simp [trunc, hs]

theorem abs_trunc_le {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : |trunc s t| ≤ s :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem trunc_of_abs_le {s t : ℝ} (h : |t| ≤ s) : trunc s t = t := by
  rw [trunc, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

theorem norm_trunc_le {s : ℝ} (hs : 0 ≤ s) (y : B) : ‖cfcₙ (trunc s) y‖ ≤ s :=
  norm_cfcₙ_le fun t _ => abs_trunc_le hs t

theorem trunc_of_norm_le {s : ℝ} {y : B} (hy : IsSelfAdjoint y) (h : ‖y‖ ≤ s) : cfcₙ (trunc s) y = y := by
  conv_rhs => rw [← cfcₙ_id' ℝ y]
  exact cfcₙ_congr fun t ht => trunc_of_abs_le ((quasispectrum.norm_le_norm_of_mem ht).trans h)

theorem map_trunc {B' : Type*} [NonUnitalCStarAlgebra B'] (φ : B →⋆ₙₐ[ℂ] B') {s : ℝ} (hs : 0 ≤ s) {y : B}
    (hy : IsSelfAdjoint y) : φ (cfcₙ (trunc s) y) = cfcₙ (trunc s) (φ y) :=
  φ.map_cfcₙ (trunc s) y (continuous_trunc s).continuousOn (trunc_zero hs) (map_continuous φ) hy (hy.map φ)

end Calculus

end SystemAux

open SystemAux

section

variable {C Q : Type u} [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra Q]
    {Qn : ℕ → Type u} [∀ n, NonUnitalCStarAlgebra (Qn n)]
    {π : C →⋆ₙₐ[ℂ] Q} {πn : ∀ n, C →⋆ₙₐ[ℂ] Qn n}

theorem IsSystem.mono_le (h : IsSystem π πn) {m n : ℕ} (hmn : m ≤ n) {c : C} (hc : πn m c = 0) :
    πn n c = 0 := by
  induction hmn with
  | refl => exact hc
  | step _ ih => exact h.mono _ _ ih

theorem IsSystem.map_eq_zero (h : IsSystem π πn) {m : ℕ} {c : C} (hc : πn m c = 0) : π c = 0 := by
  have : c ∈ {c : C | π c = 0} := by
    rw [h.closure_eq]
    exact subset_closure (Set.mem_iUnion.mpr ⟨m, hc⟩)
  exact this

theorem IsSystem.map_eq (h : IsSystem π πn) {m : ℕ} {c d : C} (hc : πn m c = πn m d) : π c = π d := by
  rw [← sub_eq_zero, ← map_sub]
  exact h.map_eq_zero (m := m) (by rw [map_sub, hc, sub_self])

/-- An element of `I` becomes small in `C/I_m` for large `m`. -/
theorem IsSystem.eventually_norm_le (h : IsSystem π πn) {c : C} (hc : π c = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in Filter.atTop, ‖πn m c‖ < ε := by
  have hmem : c ∈ closure (⋃ n, {c : C | πn n c = 0}) := h.closure_eq ▸ hc
  obtain ⟨d, hd, hcd⟩ := Metric.mem_closure_iff.mp hmem ε hε
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hd
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  have h0 : πn m d = 0 := h.mono_le hm hn
  have e : πn m c = πn m (c - d) := by rw [map_sub, h0, sub_zero]
  rw [e]
  exact (NonUnitalStarAlgHom.norm_apply_le (πn m) _).trans_lt (by rwa [← dist_eq_norm])

/-- `C/I_m → C/I`. -/
theorem IsSystem.exists_factor (h : IsSystem π πn) (m : ℕ) : ∃ τ : Qn m →⋆ₙₐ[ℂ] Q, ∀ c, τ (πn m c) = π c := by
  have hs : ∀ y, πn m (Function.surjInv (h.surjn m) y) = y := Function.surjInv_eq (h.surjn m)
  refine ⟨{ toFun := fun y => π (Function.surjInv (h.surjn m) y)
            map_smul' := fun r y => ?_
            map_zero' := ?_
            map_add' := fun y z => ?_
            map_mul' := fun y z => ?_
            map_star' := fun y => ?_ }, fun c => h.map_eq (hs _)⟩
  · rw [MonoidHom.id_apply, ← map_smul]
    exact h.map_eq (m := m) (by rw [map_smul, hs, hs])
  · exact h.map_eq_zero (hs 0)
  · rw [← map_add]
    exact h.map_eq (m := m) (by rw [map_add, hs, hs, hs])
  · rw [← map_mul]
    exact h.map_eq (m := m) (by rw [map_mul, hs, hs, hs])
  · rw [← map_star]
    exact h.map_eq (m := m) (by rw [map_star, hs, hs])

/-- The norms in the quotients `C/I_m` decrease to the norm in `C/I`, for self-adjoint elements. -/
theorem IsSystem.eventually_norm_lt_of_isSelfAdjoint (h : IsSystem π πn) {x : C} (hx : IsSelfAdjoint x) {r : ℝ}
    (hr : ‖π x‖ < r) : ∀ᶠ m in Filter.atTop, ‖πn m x‖ < r := by
  have hs : 0 ≤ ‖π x‖ := norm_nonneg _
  have h0 : π (x - cfcₙ (trunc ‖π x‖) x) = 0 := by
    rw [map_sub, map_trunc π hs hx, trunc_of_norm_le (hx.map π) le_rfl, sub_self]
  filter_upwards [h.eventually_norm_le h0 (sub_pos.mpr hr)] with m hm
  have h1 : ‖πn m (cfcₙ (trunc ‖π x‖) x)‖ ≤ ‖π x‖ :=
    (NonUnitalStarAlgHom.norm_apply_le (πn m) _).trans (norm_trunc_le hs x)
  have e : πn m x = πn m (x - cfcₙ (trunc ‖π x‖) x) + πn m (cfcₙ (trunc ‖π x‖) x) := by
    rw [← map_add, sub_add_cancel]
  rw [e]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- The norms in the quotients `C/I_m` decrease to the norm in `C/I`. -/
theorem IsSystem.eventually_norm_lt (h : IsSystem π πn) (c : C) {r : ℝ} (hr : ‖π c‖ < r) :
    ∀ᶠ m in Filter.atTop, ‖πn m c‖ < r := by
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hr
  have h1 : ‖π (star c * c)‖ < r * r := by
    rw [map_mul, map_star, CStarRing.norm_star_mul_self]
    exact mul_self_lt_mul_self (norm_nonneg _) hr
  filter_upwards [h.eventually_norm_lt_of_isSelfAdjoint (IsSelfAdjoint.star_mul_self c) h1] with m hm
  rw [map_mul, map_star, CStarRing.norm_star_mul_self] at hm
  exact lt_of_mul_self_lt_mul_self₀ hr0.le hm

theorem IsSystem.exists_isSelfAdjoint (h : IsSystem π πn) {e : Q} (he : IsSelfAdjoint e) :
    ∃ x : C, IsSelfAdjoint x ∧ π x = e := by
  obtain ⟨c, hc⟩ := h.surj e
  refine ⟨(2⁻¹ : ℝ) • (c + star c), IsSelfAdjoint.smul (IsSelfAdjoint.all _) (IsSelfAdjoint.add_star_self c), ?_⟩
  have e1 : (2⁻¹ : ℝ) • (c + star c) = (2⁻¹ : ℂ) • (c + star c) := by
    rw [← Complex.coe_smul]; norm_num
  rw [e1, map_smul, map_add, map_star, hc, he.star_eq, ← two_smul ℂ e, smul_smul]
  norm_num

/-- A projection in `C/I` lifts to a projection in `C/I_m` for all large `m`, with one lift `f` in `C`. -/
theorem IsSystem.exists_projection (h : IsSystem π πn) {e : Q} (he : IsStarProjection e) :
    ∃ f : C, π f = e ∧ ∀ᶠ m in Filter.atTop, IsStarProjection (πn m f) := by
  obtain ⟨x, hx, hxe⟩ := h.exists_isSelfAdjoint he.isSelfAdjoint
  refine ⟨cfcₙ ramp x, by rw [map_ramp π hx, hxe, ramp_of_isStarProjection he], ?_⟩
  have h0 : ‖π (x * x - x)‖ < 3 / 16 := by
    rw [map_sub, map_mul, hxe, he.isIdempotentElem.eq, sub_self, norm_zero]
    norm_num
  filter_upwards [h.eventually_norm_lt _ h0] with m hm
  rw [map_ramp (πn m) hx]
  exact isStarProjection_ramp (hx.map (πn m)) (by rwa [map_sub, map_mul] at hm)

end

namespace SystemAux

section Corner

variable {B : Type u} [NonUnitalCStarAlgebra B] {f : B}

theorem mul_eq_of_mem_corner (hf : IsStarProjection f) {x : B} (hx : f * x * f = x) : f * x = x ∧ x * f = x := by
  have h := hf.isIdempotentElem.eq
  constructor
  · rw [← hx, ← mul_assoc, ← mul_assoc, h]
  · rw [← hx, mul_assoc, h]

/-- The corner `f B f` of a projection `f`. -/
def corner (hf : IsStarProjection f) : NonUnitalStarSubalgebra ℂ B where
  carrier := {x | f * x * f = x}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change f * (x + y) * f = x + y
    rw [mul_add, add_mul, hx, hy]
  smul_mem' r x hx := by
    change f * (r • x) * f = r • x
    rw [mul_smul_comm, smul_mul_assoc, hx]
  mul_mem' {x y} hx hy := by
    change f * (x * y) * f = x * y
    rw [← mul_assoc, (mul_eq_of_mem_corner hf hx).1, mul_assoc, (mul_eq_of_mem_corner hf hy).2]
  star_mem' {x} hx := by
    change f * star x * f = star x
    conv_rhs => rw [← hx]
    rw [star_mul, star_mul, hf.isSelfAdjoint.star_eq, mul_assoc]

theorem mem_corner (hf : IsStarProjection f) {x : B} : x ∈ corner hf ↔ f * x * f = x := Iff.rfl

theorem isClosed_corner (hf : IsStarProjection f) : IsClosed (corner hf : Set B) :=
  isClosed_eq (by fun_prop) continuous_id

theorem self_mem_corner (hf : IsStarProjection f) : f ∈ corner hf := by
  rw [mem_corner, hf.isIdempotentElem.eq, hf.isIdempotentElem.eq]

/-- The corner `f B f` as a unital `C*`-algebra with its inclusion into `B`. -/
theorem exists_corner_single (hf : IsStarProjection f) :
    ∃ (R : Type u) (_ : CStarAlgebra R) (ι : R →⋆ₙₐ[ℂ] B),
      Function.Injective ι ∧ ι 1 = f ∧ Set.range ι = {x | f * x * f = x} := by
  let i1 : NonUnitalCStarAlgebra (corner hf) :=
    NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _ (h_closed := isClosed_corner hf)
  have hu : ∀ x : corner hf, (⟨f, self_mem_corner hf⟩ : corner hf) * x = x ∧
      x * (⟨f, self_mem_corner hf⟩ : corner hf) = x := fun x =>
    ⟨Subtype.ext (mul_eq_of_mem_corner hf x.2).1, Subtype.ext (mul_eq_of_mem_corner hf x.2).2⟩
  have i2 : IsUnital (corner hf) := ⟨⟨_, hu⟩⟩
  let i3 : CStarAlgebra (corner hf) := IsUnital.toCStarAlgebra
  refine ⟨corner hf, i3,
    { toFun := Subtype.val
      map_smul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_star' := fun _ => rfl }, Subtype.val_injective, ?_, Subtype.range_val⟩
  have h1 : (1 : corner hf) = ⟨f, self_mem_corner hf⟩ :=
    ((hu 1).2).symm.trans (one_mul (⟨f, self_mem_corner hf⟩ : corner hf))
  exact congrArg Subtype.val h1

end Corner

end SystemAux

/-- The corners `f B f` and `e Q e`, `e = τ f`, as unital `C*`-algebras, with the map between them. -/
theorem exists_corner {B Q : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra Q] (τ : B →⋆ₙₐ[ℂ] Q) {f : B}
    (hf : IsStarProjection f) :
    ∃ (R : Type u) (_ : CStarAlgebra R) (R' : Type u) (_ : CStarAlgebra R')
      (ι : R →⋆ₙₐ[ℂ] B) (ι' : R' →⋆ₙₐ[ℂ] Q) (τ' : R →⋆ₐ[ℂ] R'),
      Function.Injective ι ∧ Function.Injective ι' ∧ ι 1 = f ∧ ι' 1 = τ f ∧
      Set.range ι = {x | f * x * f = x} ∧ Set.range ι' = {x | τ f * x * τ f = x} ∧ ∀ x, ι' (τ' x) = τ (ι x) := by
  obtain ⟨R, _, ι, hι, hι1, hιr⟩ := exists_corner_single hf
  obtain ⟨R', _, ι', hι', hι1', hιr'⟩ := exists_corner_single (hf.map τ)
  have hex : ∀ x : R, ∃ y : R', ι' y = τ (ι x) := fun x => by
    have hx : f * ι x * f = ι x := hιr.subset ⟨x, rfl⟩
    have hy : τ (ι x) ∈ Set.range ι' := by
      rw [hιr']
      change τ f * τ (ι x) * τ f = τ (ι x)
      rw [← map_mul, ← map_mul, hx]
    exact hy
  choose t ht using hex
  refine ⟨R, _, R', _, ι, ι',
    { toFun := t
      map_one' := hι' (by rw [ht, hι1, hι1'])
      map_mul' := fun x y => hι' (by simp only [ht, map_mul])
      map_zero' := hι' (by simp only [ht, map_zero])
      map_add' := fun x y => hι' (by simp only [ht, map_add])
      commutes' := fun r => hι' (by
        simp only [ht, Algebra.algebraMap_eq_smul_one, map_smul, hι1, hι1'])
      map_star' := fun x => hι' (by simp only [ht, map_star]) },
    hι, hι', hι1, hι1', hιr, hιr', ht⟩

namespace SystemAux

section Matrices

variable {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]

/-- The norm of a matrix over a `C*`-algebra is at most the sum of the norms of its entries. -/
theorem norm_cstarMatrix_le_sum {m n : Type*} [Fintype m] [Fintype n] (M : CStarMatrix m n R) :
    ‖M‖ ≤ ∑ j, ∑ i, ‖M i j‖ := by
  rw [CStarMatrix.norm_def]
  refine (CStarMatrix.toCLM M).opNorm_le_bound (by positivity) fun v => ?_
  simp only [CStarMatrix.toCLM_apply_eq_sum, Finset.sum_mul]
  refine (WithCStarModule.pi_norm_le_sum_norm _).trans ?_
  gcongr with i _
  refine (norm_sum_le _ _).trans ?_
  gcongr with j _
  refine (norm_mul_le _ _).trans ?_
  rw [mul_comm]
  gcongr
  exact WithCStarModule.norm_apply_le_norm v j

theorem norm_cstarMatrix_two_le {M : CStarMatrix (Fin 2) (Fin 2) R} {η : ℝ} (h : ∀ i j, ‖M i j‖ ≤ η) :
    ‖M‖ ≤ 4 * η := by
  refine (norm_cstarMatrix_le_sum M).trans ?_
  simp only [Fin.sum_univ_two]
  linarith [h 0 0, h 0 1, h 1 0, h 1 1]

end Matrices

end SystemAux

/-- An almost projection in `M₂(R)` is near a projection, and near it stays when its image is a projection. -/
theorem exists_projection_near {ε : ℝ} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧
    ∀ (R R' : Type u) [CStarAlgebra R] [CStarAlgebra R'] (τ : R →⋆ₐ[ℂ] R') (x : Matrix (Fin 2) (Fin 2) R),
      star x = x → (∀ i j, ‖(x * x - x) i j‖ ≤ η) → IsStarProjection (x.map τ) →
      ∃ p : Matrix (Fin 2) (Fin 2) R, IsStarProjection p ∧ p.map τ = x.map τ ∧ ∀ i j, ‖p i j - x i j‖ ≤ ε := by
  refine ⟨min (ε / 16) (1 / 32), by positivity, fun R R' _ _ τ x hx hη hτ => ?_⟩
  let _ := CStarAlgebra.spectralOrder R
  have := CStarAlgebra.spectralOrderedRing R
  let _ := CStarAlgebra.spectralOrder R'
  have := CStarAlgebra.spectralOrderedRing R'
  let X : CStarMatrix (Fin 2) (Fin 2) R := CStarMatrix.ofMatrix x
  have hX : IsSelfAdjoint X := hx
  have hX1 : ‖X * X - X‖ ≤ 4 * min (ε / 16) (1 / 32) := norm_cstarMatrix_two_le hη
  have hX2 : ‖X * X - X‖ < 3 / 16 :=
    hX1.trans_lt (by linarith [min_le_right (ε / 16) (1 / 32 : ℝ)])
  obtain ⟨P, hP, hPX, hPφ⟩ := exists_isStarProjection_near.{u, u} hX hX2
  have hm : CStarMatrix.mapₙₐ τ.toNonUnitalStarAlgHom P = CStarMatrix.mapₙₐ τ.toNonUnitalStarAlgHom X :=
    hPφ _ (CStarMatrix.mapₙₐ τ.toNonUnitalStarAlgHom) ⟨hτ.1, hτ.2⟩
  refine ⟨CStarMatrix.ofMatrix.symm P, ⟨hP.1, hP.2⟩, hm, fun i j => ?_⟩
  have h1 : ‖(P - X) i j‖ ≤ ‖P - X‖ := CStarMatrix.norm_entry_le_norm
  have h3 := min_le_left (ε / 16) (1 / 32 : ℝ)
  exact h1.trans (by linarith)

end SoftSphere
