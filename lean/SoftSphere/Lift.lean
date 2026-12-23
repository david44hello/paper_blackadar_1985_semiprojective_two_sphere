-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Representation
public import SoftSphere.Monotone
public import SoftSphere.Quasicentral
import Mathlib

@[expose] public section

/-!
# Uniform decrease, the one-step lemma and the lifting theorem
-/

namespace SoftSphere

open scoped InnerProductSpace

universe u v

/-! ### Small facts on `μ` and the excess -/

theorem mu_map {D : Type u} {E : Type v} [CStarAlgebra D] [CStarAlgebra E] (π : D →⋆ₐ[ℂ] E)
    (p : Matrix (Fin 2) (Fin 2) D) : mu (p.map π) = π (mu p) := by
  simp [mu]

theorem isSelfAdjoint_mu {D : Type u} [CStarAlgebra D] {p : Matrix (Fin 2) (Fin 2) D} (hp : IsStarProjection p) :
    IsSelfAdjoint (mu p) := by
  have h : ∀ i, star (p i i) = p i i := fun i => congrFun (congrFun hp.isSelfAdjoint.star_eq i) i
  simp [IsSelfAdjoint, mu, h]

theorem map_isStarProjection {D : Type u} {E : Type v} [CStarAlgebra D] [CStarAlgebra E] (π : D →⋆ₐ[ℂ] E)
    {p : Matrix (Fin 2) (Fin 2) D} (hp : IsStarProjection p) : IsStarProjection (p.map π) := by
  refine ⟨?_, ?_⟩
  · have h := congrArg (fun m : Matrix (Fin 2) (Fin 2) D => m.map π) hp.isIdempotentElem.eq
    ext i j
    have h' := congrFun (congrFun h i) j
    simpa [Matrix.mul_apply] using h'
  · have h := congrArg (fun m : Matrix (Fin 2) (Fin 2) D => m.map π) hp.isSelfAdjoint.star_eq
    ext i j
    have h' := congrFun (congrFun h i) j
    simpa [Matrix.star_apply, ← map_star] using h'

theorem continuous_starAlgHom {D : Type u} {E : Type v} [CStarAlgebra D] [CStarAlgebra E] (π : D →⋆ₐ[ℂ] E) :
    Continuous π :=
  AddMonoidHomClass.continuous_of_bound π 1 fun x => by
    simpa using NonUnitalStarAlgHom.norm_apply_le π x

theorem continuous_cut (δ : ℝ) : Continuous fun t : ℝ => max (|t| - δ) 0 := by fun_prop

theorem excess_map {D : Type u} {E : Type v} [CStarAlgebra D] [CStarAlgebra E] (π : D →⋆ₐ[ℂ] E) (δ : ℝ) {x : D}
    (hx : IsSelfAdjoint x) : π (excess δ x) = excess δ (π x) := by
  have hπx : IsSelfAdjoint (π x) := hx.map π
  exact (π.restrictScalars ℝ).map_cfc (fun t : ℝ => max (|t| - δ) 0) x (continuous_cut δ).continuousOn
    (continuous_starAlgHom π) hx hπx

theorem abs_le_norm {D : Type u} [CStarAlgebra D] {x : D} {t : ℝ} (ht : t ∈ spectrum ℝ x) : |t| ≤ ‖x‖ := by
  rcases subsingleton_or_nontrivial D with h | h
  · simp [spectrum.of_subsingleton] at ht
  · simpa using spectrum.norm_le_norm_of_mem ht

theorem excess_eq_zero {D : Type u} [CStarAlgebra D] {δ : ℝ} {x : D} (h : ‖x‖ ≤ δ) : excess δ x = 0 := by
  have : (spectrum ℝ x).EqOn (fun t : ℝ => max (|t| - δ) 0) 0 := fun t ht => by
    have := abs_le_norm ht
    simp only [Pi.zero_apply]
    exact max_eq_right (by linarith)
  rw [excess, cfc_congr this]
  exact cfc_zero ℝ x

theorem norm_le_of_excess_eq_zero {D : Type u} [CStarAlgebra D] {δ : ℝ} (h0 : 0 ≤ δ) {x : D} (hx : IsSelfAdjoint x)
    (h : excess δ x = 0) : ‖x‖ ≤ δ := by
  rcases subsingleton_or_nontrivial D with hD | hD
  · simpa [Subsingleton.elim x 0] using h0
  have h1 : (spectrum ℝ x).EqOn (fun t : ℝ => max (|t| - δ) 0) 0 := by
    refine eqOn_of_cfc_eq_cfc (a := x) ?_ (continuous_cut δ).continuousOn continuousOn_const hx
    rw [show cfc (fun t : ℝ => max (|t| - δ) 0) x = 0 from h]
    exact (cfc_zero ℝ x).symm
  have h2 : ∀ t ∈ spectrum ℝ x, |t| ≤ δ := fun t ht => by
    have h3 : max (|t| - δ) 0 = 0 := h1 ht
    have := le_max_left (|t| - δ) 0
    linarith
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum x hx with h | h
  · simpa using h2 _ h
  · simpa using h2 _ h

/-! ### Uniform decrease -/

/-- The flow with scalar speed `r` brings every projection from the level `δ + κ` to the level `δ - κ`. -/
def Decreases (δ r κ : ℝ) : Prop :=
  ∀ (D : Type u) [CStarAlgebra D] (p : Matrix (Fin 2) (Fin 2) D) (q : ℝ → Matrix (Fin 2) (Fin 2) D),
    IsStarProjection p → IsFlow (algebraMap ℂ D r) p q → ‖mu p‖ ≤ δ + κ → ‖mu (q 1)‖ ≤ δ - κ

/-- The flow exists for all self-adjoint speeds `τ` of norm at most `r`. -/
def HasFlow (r : ℝ) : Prop :=
  ∀ (D : Type u) [CStarAlgebra D] (τ : D) (p : Matrix (Fin 2) (Fin 2) D),
    IsSelfAdjoint τ → ‖τ‖ ≤ r → IsStarProjection p → ∃ q : ℝ → Matrix (Fin 2) (Fin 2) D, IsFlow τ p q

theorem Decreases.mono {δ r κ κ' : ℝ} (h : Decreases.{u} δ r κ) (hκ : κ' ≤ κ) : Decreases.{u} δ r κ' :=
  fun D _ p q hp hq hle => (h D p q hp hq (by linarith)).trans (by linarith)

theorem HasFlow.mono {r r' : ℝ} (h : HasFlow.{u} r) (hr : r' ≤ r) : HasFlow.{u} r' :=
  fun D _ τ p hτ hle hp => h D τ p hτ (hle.trans hr) hp

theorem isSelfAdjoint_algebraMap_ofReal (D : Type u) [CStarAlgebra D] (r : ℝ) :
    IsSelfAdjoint (algebraMap ℂ D r) := by
  rw [IsSelfAdjoint, ← algebraMap_star_comm]
  simp

theorem norm_algebraMap_ofReal_le (D : Type u) [CStarAlgebra D] {r : ℝ} (hr : 0 ≤ r) :
    ‖algebraMap ℂ D r‖ ≤ r := by
  rcases subsingleton_or_nontrivial D with h | h
  · simpa [Subsingleton.elim (algebraMap ℂ D r) 0] using hr
  · simp [abs_of_nonneg hr]

/-- The data of a limit of projections `p j` over `D j`: one algebra `A` that carries the sequence, and a
representation of `A` with a unit vector. -/
theorem exists_limit_projection (D : ℕ → Type u) [∀ j, CStarAlgebra (D j)] [∀ j, Nontrivial (D j)]
    (φ : ∀ j, D j →ₗ[ℂ] ℂ) (hφ : ∀ j, IsState (φ j)) (p : ∀ j, Matrix (Fin 2) (Fin 2) (D j))
    (hp : ∀ j, IsStarProjection (p j)) (e : ∀ j, D j) (he : ∀ j, IsSelfAdjoint (e j)) (he1 : ∀ j, ‖e j‖ ≤ 1) :
    ∃ (A : Type u) (_ : CStarAlgebra A) (ev : ∀ j, A →⋆ₐ[ℂ] D j)
      (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (P : Matrix (Fin 2) (Fin 2) A) (E : A),
      IsStarProjection P ∧ (∀ j, P.map (ev j) = p j) ∧ IsSelfAdjoint E ∧ ‖E‖ ≤ 1 ∧ (∀ j, ev j E = e j) ∧ ‖ξ‖ = 1 ∧
      (∀ a : A, Filter.Tendsto (fun j => φ j (ev j a)) (Filter.hyperfilter ℕ : Filter ℕ) (nhds ⟪ξ, ρ a ξ⟫_ℂ)) ∧
      ∀ (a : A) (r : ℝ), 0 ≤ r → (∀ ε > 0, ∀ᶠ j in Filter.atTop, ‖ev j a‖ ≤ r + ε) → ‖ρ a‖ ≤ r := by
  obtain ⟨A, iA, ev, H, i1, i2, i3, ρ, ξ, hex, hnorm, hξ, hlim, hbd⟩ := exists_limit_representation D φ hφ
  have hext : ∀ a b : A, (∀ j, ev j a = ev j b) → a = b := fun a b h => by
    have := hnorm (a - b) 0 fun j => by simp [h j]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa using this))
  choose P hP using fun i j => hex (fun k => p k i j) ⟨1, fun k => norm_entry_le_one (hp k) i j⟩
  obtain ⟨E, hE⟩ := hex e ⟨1, he1⟩
  refine ⟨A, iA, ev, H, i1, i2, i3, ρ, ξ, Matrix.of P, E, ⟨?_, ?_⟩, ?_, ?_, ?_, hE, hξ, hlim, hbd⟩
  · ext i j
    refine hext _ _ fun k => ?_
    have h := congrFun (congrFun (hp k).isIdempotentElem.eq i) j
    simpa [Matrix.mul_apply, hP] using h
  · ext i j
    refine hext _ _ fun k => ?_
    have h := congrFun (congrFun (hp k).isSelfAdjoint.star_eq i) j
    simpa [Matrix.star_apply, map_star, hP] using h
  · intro j
    ext i k
    simp [hP]
  · refine hext _ _ fun k => ?_
    rw [map_star, hE, (he k).star_eq]
  · simpa using hnorm E 1 fun j => by simpa [hE] using he1 j

/-- Uniform decrease. -/
theorem exists_decreases {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (hc : ∀ n : ℕ, (n : ℝ) * δ ≠ 1) {r : ℝ} (hr : 0 < r)
    (hex : HasFlow.{u} r) : ∃ κ : ℝ, 0 < κ ∧ Decreases.{u} δ r κ := by
  by_contra hno
  have hk : ∀ j : ℕ, 0 < δ / ((j : ℝ) + 2) := fun j => by positivity
  have hkδ : ∀ j : ℕ, δ / ((j : ℝ) + 2) < δ := fun j => by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have key : ∀ j : ℕ, ∃ (D : Type u) (_ : CStarAlgebra D) (_ : Nontrivial D) (p : Matrix (Fin 2) (Fin 2) D)
      (q : ℝ → Matrix (Fin 2) (Fin 2) D) (φ : D →ₗ[ℂ] ℂ), IsStarProjection p ∧ IsFlow (algebraMap ℂ D r) p q ∧
      ‖mu p‖ ≤ δ + δ / ((j : ℝ) + 2) ∧ δ - δ / ((j : ℝ) + 2) < ‖mu (q 1)‖ ∧ IsState φ ∧
      (φ (mu (q 1)) = (‖mu (q 1)‖ : ℂ) ∨ φ (mu (q 1)) = -(‖mu (q 1)‖ : ℂ)) := by
    intro j
    have hj : ¬ Decreases.{u} δ r (δ / ((j : ℝ) + 2)) := fun h => hno ⟨_, hk j, h⟩
    unfold Decreases at hj
    push Not at hj
    obtain ⟨D, iD, p, q, hp, hq, hle, hlt⟩ := hj
    have hpos : 0 < ‖mu (q 1)‖ := lt_trans (by linarith [hkδ j]) hlt
    have hnt : Nontrivial D := ⟨mu (q 1), 0, norm_pos_iff.1 hpos⟩
    have hsa : IsSelfAdjoint (mu (q 1)) :=
      isSelfAdjoint_mu (hq.isStarProjection (isSelfAdjoint_algebraMap_ofReal D r) hp ⟨zero_le_one, le_rfl⟩)
    obtain ⟨φ, hφ, hφn⟩ := exists_norming_state hsa
    exact ⟨D, iD, hnt, p, q, φ, hp, hq, hle, hlt, hφ, hφn⟩
  choose D iC iN p q φ hp hq hle hgt hφ hφn using key
  obtain ⟨A, iA, ev, H, i1, i2, i3, ρ, ξ, P, -, hP, hPp, -, -, -, hξ, hlim, hbd⟩ :=
    exists_limit_projection D φ hφ p hp (fun _ => 0) (fun _ => IsSelfAdjoint.zero _) (fun _ => by simp)
  obtain ⟨X, hX⟩ := hex A (algebraMap ℂ A r) P (isSelfAdjoint_algebraMap_ofReal A r)
    (norm_algebraMap_ofReal_le A hr.le) hP
  have hXq : ∀ j, (X 1).map (ev j) = q j 1 := fun j => by
    have h := hX.map (ev j)
    rw [hPp j, AlgHomClass.commutes] at h
    exact h.unique (hq j) ⟨zero_le_one, le_rfl⟩
  have hup : ∀ j, ‖mu (q j 1)‖ ≤ δ + δ / ((j : ℝ) + 2) := fun j =>
    ((hq j).norm_mu_le hr.le (hp j) ⟨zero_le_one, le_rfl⟩).trans (hle j)
  have hk0 : Filter.Tendsto (fun j : ℕ => δ / ((j : ℝ) + 2)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hnorm : Filter.Tendsto (fun j => ‖mu (q j 1)‖) Filter.atTop (nhds δ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun j : ℕ => δ - δ / ((j : ℝ) + 2))
      (h := fun j : ℕ => δ + δ / ((j : ℝ) + 2)) ?_ ?_ (fun j => (hgt j).le) hup
    · simpa using tendsto_const_nhds.sub hk0
    · simpa using tendsto_const_nhds.add hk0
  have hnormU : Filter.Tendsto (fun j => (‖mu (q j 1)‖ : ℂ)) (Filter.hyperfilter ℕ : Filter ℕ) (nhds (δ : ℂ)) :=
    (Complex.continuous_ofReal.tendsto δ).comp (hnorm.mono_left Nat.hyperfilter_le_atTop)
  have hevX : ∀ j, ev j (mu (X 1)) = mu (q j 1) := fun j => by rw [← hXq j, mu_map]
  have hlimX := hlim (mu (X 1))
  simp only [hevX] at hlimX
  have hatt : ⟪ξ, mu ((X 1).map ρ) ξ⟫_ℂ = δ ∨ ⟪ξ, mu ((X 1).map ρ) ξ⟫_ℂ = -δ := by
    rw [mu_map]
    rcases (Filter.hyperfilter ℕ).eventually_or.1 (Filter.Eventually.of_forall hφn) with h | h
    · exact Or.inl (tendsto_nhds_unique hlimX (hnormU.congr' (h.mono fun j hj => hj.symm)))
    · exact Or.inr (tendsto_nhds_unique hlimX (hnormU.neg.congr' (h.mono fun j hj => hj.symm)))
  have hμ : ‖mu (P.map ρ)‖ ≤ δ := by
    rw [mu_map]
    refine hbd _ δ h0.le fun ε hε => ?_
    filter_upwards [hk0.eventually (gt_mem_nhds hε)] with j hj
    rw [← mu_map, hPp j]
    linarith [hle j]
  have hXρ := hX.map ρ
  rw [AlgHomClass.commutes] at hXρ
  obtain ⟨n, hn⟩ := hXρ.critical_of_attained hr (map_isStarProjection ρ hP) h0 h1 hμ hξ hatt
  exact hc n hn

/-! ### One step -/

theorem norm_smul_ofReal_le {D : Type u} [CStarAlgebra D] {r : ℝ} (hr : 0 ≤ r) {e : D} (he : ‖e‖ ≤ 1) :
    ‖(r : ℂ) • e‖ ≤ r := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]
  nlinarith

theorem isSelfAdjoint_smul_ofReal {D : Type u} [CStarAlgebra D] (r : ℝ) {e : D} (he : IsSelfAdjoint e) :
    IsSelfAdjoint ((r : ℂ) • e) := by
  simp [IsSelfAdjoint, star_smul, he.star_eq]

theorem norm_le_one_of_symm {D : Type u} [CStarAlgebra D] {e : D} (he : ‖2 • e - 1‖ ≤ 1) : ‖e‖ ≤ 1 := by
  have h1 : ‖(1 : D)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial D with h | h
    · simp [Subsingleton.elim (1 : D) 0]
    · simp
  have h2 : ‖(2 : ℂ) • e‖ ≤ 2 := by
    have : (2 : ℂ) • e = (2 • e - 1) + 1 := by simp [two_smul]
    rw [this]
    exact (norm_add_le _ _).trans (by linarith)
  rw [norm_smul] at h2
  norm_num at h2
  linarith

/-- The one-step estimate when `e` commutes with the entries of `p` exactly. -/
theorem central_step {δ : ℝ} (h0 : 0 < δ) {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) (hdec : Decreases.{u} δ r κ)
    (hex : HasFlow.{u} r) {D : Type u} [CStarAlgebra D] {e : D} {p : Matrix (Fin 2) (Fin 2) D}
    {q : ℝ → Matrix (Fin 2) (Fin 2) D} (hp : IsStarProjection p) (he : IsSelfAdjoint e) (he1 : ‖2 • e - 1‖ ≤ 1)
    (hcomm : ∀ i j, e * p i j = p i j * e) (hz : (1 - e) * excess δ (mu p) = 0) (hle : ‖mu p‖ ≤ δ + κ)
    (hq : IsFlow ((r : ℂ) • e) p q) : ‖mu (q 1)‖ ≤ δ := by
  let A : StarSubalgebra ℂ D := StarSubalgebra.centralizer ℂ {e}
  have hmem : ∀ x : D, x ∈ A ↔ e * x = x * e := fun x => by
    simp [A, StarSubalgebra.mem_centralizer_iff, he.star_eq]
  have hclosed : IsClosed (A : Set D) := by
    have : (A : Set D) = {x | e * x = x * e} := Set.ext hmem
    rw [this]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  let _ : CStarAlgebra A := StarSubalgebra.cstarAlgebra A (h_closed := hclosed)
  let inc : A →⋆ₐ[ℂ] D := A.subtype
  have hinc : Function.Injective inc := Subtype.val_injective
  let e₀ : A := ⟨e, (hmem e).2 rfl⟩
  let p₀ : Matrix (Fin 2) (Fin 2) A := Matrix.of fun i j => ⟨p i j, (hmem _).2 (hcomm i j)⟩
  have hp₀p : p₀.map inc = p := by ext i j; rfl
  have hp₀ : IsStarProjection p₀ := by
    refine ⟨?_, ?_⟩
    · ext i j
      have h := congrFun (congrFun hp.isIdempotentElem.eq i) j
      simpa [Matrix.mul_apply, p₀] using h
    · ext i j
      have h := congrFun (congrFun hp.isSelfAdjoint.star_eq i) j
      simpa [Matrix.star_apply, p₀] using h
  have he₀ : IsSelfAdjoint e₀ := Subtype.ext he.star_eq
  have he₀n : ‖e₀‖ ≤ 1 := norm_le_one_of_symm he1
  obtain ⟨X, hX⟩ := hex A ((r : ℂ) • e₀) p₀ (isSelfAdjoint_smul_ofReal r he₀) (norm_smul_ofReal_le hr.le he₀n) hp₀
  have hXq : (X 1).map inc = q 1 := by
    have h := hX.map inc
    rw [hp₀p, map_smul] at h
    exact h.unique hq ⟨zero_le_one, le_rfl⟩
  have hnorm : ‖mu (q 1)‖ = ‖mu (X 1)‖ := by
    rw [← hXq, mu_map]
    rfl
  rw [hnorm]
  rcases subsingleton_or_nontrivial A with hA | hA
  · simpa [Subsingleton.elim (mu (X 1)) 0] using h0.le
  have hXp := hX.isStarProjection (isSelfAdjoint_smul_ofReal r he₀) hp₀ (s := 1) ⟨zero_le_one, le_rfl⟩
  have hcen : ∀ a : A, e₀ * a = a * e₀ := fun a => Subtype.ext ((hmem _).1 a.2)
  obtain ⟨φ, l, hφ, hφn, hφl⟩ := exists_joint_state (isSelfAdjoint_mu hXp) he₀ (hcen (mu (X 1))).symm
  obtain ⟨H, i1, i2, i3, ρ, ξ, hξ, hvec, hscal⟩ := exists_representation hφ
  have hρe : ρ e₀ = algebraMap ℂ (H →L[ℂ] H) l := by
    have h := hscal (e₀ - algebraMap ℂ A l)
      (fun a => by rw [sub_mul, mul_sub, hcen a, Algebra.commutes]) hφl
    rwa [map_sub, AlgHomClass.commutes, sub_eq_zero] at h
  have hnt : Nontrivial (H →L[ℂ] H) := by
    have hξ0 : ξ ≠ 0 := fun h => by simp [h] at hξ
    have : Nontrivial H := ⟨ξ, 0, hξ0⟩
    infer_instance
  have hl : |2 * l - 1| ≤ 1 := by
    have h1 : ‖ρ (2 • e₀ - 1)‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le ρ _).trans he1
    have h2 : ρ (2 • e₀ - 1) = algebraMap ℂ (H →L[ℂ] H) ((2 * l - 1 : ℝ) : ℂ) := by
      rw [map_sub, map_nsmul, hρe, map_one, Complex.ofReal_sub, Complex.ofReal_one, map_sub, map_one, two_mul,
        Complex.ofReal_add, map_add, two_smul]
    rw [h2, norm_algebraMap', Complex.norm_real] at h1
    exact h1
  have hl0 : 0 ≤ l := by linarith [(abs_le.1 hl).1]
  have hl1 : l ≤ 1 := by linarith [(abs_le.1 hl).2]
  have hflow : IsFlow (algebraMap ℂ (H →L[ℂ] H) ((r * l : ℝ) : ℂ)) (p₀.map ρ) (fun s => (X s).map ρ) := by
    have h := hX.map ρ
    rwa [map_smul, hρe, Algebra.smul_def, ← map_mul, ← Complex.ofReal_mul] at h
  have hpρ : IsStarProjection (p₀.map ρ) := map_isStarProjection ρ hp₀
  have hge : ‖mu (X 1)‖ ≤ ‖mu ((X 1).map ρ)‖ := by
    have h1 : ‖φ (mu (X 1))‖ = ‖mu (X 1)‖ := by rcases hφn with h | h <;> simp [h]
    rw [← h1, ← hvec, mu_map]
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans ?_
    simp [hξ]
  refine hge.trans ?_
  have hle₀ : ‖mu (p₀.map ρ)‖ ≤ δ + κ := by
    rw [mu_map]
    refine (NonUnitalStarAlgHom.norm_apply_le ρ _).trans ?_
    have : ‖mu p₀‖ = ‖mu p‖ := by rw [← hp₀p, mu_map]; rfl
    rw [this]
    exact hle
  rcases hl1.eq_or_lt with h | h
  · rw [h, mul_one] at hflow
    exact (hdec _ _ _ hpρ hflow hle₀).trans (by linarith)
  · have hz₀ : (1 - e₀) * excess δ (mu p₀) = 0 := by
      refine hinc ?_
      rw [map_mul, excess_map inc δ (isSelfAdjoint_mu hp₀), ← mu_map, hp₀p, map_sub, map_one, map_zero]
      exact hz
    have h1 := congrArg ρ hz₀
    rw [map_mul, excess_map ρ δ (isSelfAdjoint_mu hp₀), ← mu_map, map_sub, map_one, map_zero, hρe,
      ← map_one (algebraMap ℂ (H →L[ℂ] H)), ← map_sub, ← Algebra.smul_def] at h1
    have h2 : (1 : ℂ) - l ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
      linarith
    have h3 := (smul_eq_zero.1 h1).resolve_left h2
    have h4 := norm_le_of_excess_eq_zero h0.le (isSelfAdjoint_mu hpρ) h3
    exact (hflow.norm_mu_le (mul_nonneg hr.le hl0) hpρ ⟨zero_le_one, le_rfl⟩).trans h4

/-- The one-step estimate when `e` almost commutes with the entries of `p`, uniformly over all algebras. -/
theorem exists_step_bound {δ : ℝ} (h0 : 0 < δ) {r κ κ' : ℝ} (hr : 0 < r) (hκ : 0 < κ) (hκ' : 0 < κ')
    (hdec : Decreases.{u} δ r κ) (hex : HasFlow.{u} r) :
    ∃ η : ℝ, 0 < η ∧ ∀ (D : Type u) [CStarAlgebra D] (e : D) (p : Matrix (Fin 2) (Fin 2) D)
      (q : ℝ → Matrix (Fin 2) (Fin 2) D), IsStarProjection p → IsSelfAdjoint e → ‖2 • e - 1‖ ≤ 1 →
      (∀ i j, ‖e * p i j - p i j * e‖ ≤ η) → ‖(1 - e) * excess δ (mu p)‖ ≤ η → ‖mu p‖ ≤ δ + κ →
      IsFlow ((r : ℂ) • e) p q → ‖mu (q 1)‖ ≤ δ + κ' := by
  by_contra hno
  have hk : ∀ j : ℕ, 0 < 1 / ((j : ℝ) + 1) := fun j => by positivity
  have key : ∀ j : ℕ, ∃ (D : Type u) (_ : CStarAlgebra D) (_ : Nontrivial D) (e : D) (p : Matrix (Fin 2) (Fin 2) D)
      (q : ℝ → Matrix (Fin 2) (Fin 2) D) (φ : D →ₗ[ℂ] ℂ), IsStarProjection p ∧ IsSelfAdjoint e ∧ ‖2 • e - 1‖ ≤ 1 ∧
      (∀ i k, ‖e * p i k - p i k * e‖ ≤ 1 / ((j : ℝ) + 1)) ∧ ‖(1 - e) * excess δ (mu p)‖ ≤ 1 / ((j : ℝ) + 1) ∧
      ‖mu p‖ ≤ δ + κ ∧ IsFlow ((r : ℂ) • e) p q ∧ δ + κ' < ‖mu (q 1)‖ ∧ IsState φ ∧
      ‖φ (mu (q 1))‖ = ‖mu (q 1)‖ := by
    intro j
    by_contra hj
    refine hno ⟨_, hk j, fun D iD e p q hp he he1 hcomm hz hle hq => ?_⟩
    by_contra hlt
    push Not at hlt
    have hnt : Nontrivial D := ⟨mu (q 1), 0, norm_pos_iff.1 (by linarith)⟩
    have hsa : IsSelfAdjoint (mu (q 1)) :=
      isSelfAdjoint_mu (hq.isStarProjection (isSelfAdjoint_smul_ofReal r he) hp ⟨zero_le_one, le_rfl⟩)
    obtain ⟨φ, hφ, hφn⟩ := exists_norming_state hsa
    exact hj ⟨D, iD, hnt, e, p, q, φ, hp, he, he1, hcomm, hz, hle, hq, hlt, hφ, by rcases hφn with h | h <;> simp [h]⟩
  choose D iC iN e p q φ hp he he1 hcomm hz hle hq hgt hφ hφn using key
  obtain ⟨A, iA, ev, H, i1, i2, i3, ρ, ξ, P, E, hP, hPp, hE, hE1, hEe, hξ, hlim, hbd⟩ :=
    exists_limit_projection D φ hφ p hp e he (fun j => norm_le_one_of_symm (he1 j))
  obtain ⟨X, hX⟩ := hex A ((r : ℂ) • E) P (isSelfAdjoint_smul_ofReal r hE) (norm_smul_ofReal_le hr.le hE1) hP
  have hXq : ∀ j, (X 1).map (ev j) = q j 1 := fun j => by
    have h := hX.map (ev j)
    rw [hPp j, map_smul, hEe] at h
    exact h.unique (hq j) ⟨zero_le_one, le_rfl⟩
  have hPij : ∀ j i k, ev j (P i k) = p j i k := fun j i k => congrFun (congrFun (hPp j) i) k
  have hk0 : Filter.Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hnull : ∀ a : A, (∀ j, ‖ev j a‖ ≤ 1 / ((j : ℝ) + 1)) → ρ a = 0 := fun a ha => by
    refine norm_le_zero_iff.1 (hbd a 0 le_rfl fun ε hε => ?_)
    filter_upwards [hk0.eventually (gt_mem_nhds hε)] with j hj
    linarith [ha j]
  have hρX := hX.map ρ
  rw [map_smul] at hρX
  have he1ρ : ‖2 • ρ E - 1‖ ≤ 1 := by
    have h : ρ (2 • E - 1) = 2 • ρ E - 1 := by rw [map_sub, map_nsmul, map_one]
    rw [← h]
    refine hbd _ 1 zero_le_one fun ε hε => Filter.Eventually.of_forall fun j => ?_
    rw [map_sub, map_nsmul, map_one, hEe]
    linarith [he1 j]
  have hcommρ : ∀ i k, ρ E * P.map ρ i k = P.map ρ i k * ρ E := fun i k => by
    have h := hnull (E * P i k - P i k * E) fun j => by
      rw [map_sub, map_mul, map_mul, hEe, hPij]
      exact hcomm j i k
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at h
    exact h
  have hzρ : (1 - ρ E) * excess δ (mu (P.map ρ)) = 0 := by
    have h := hnull ((1 - E) * excess δ (mu P)) fun j => by
      rw [map_mul, map_sub, map_one, hEe, excess_map (ev j) δ (isSelfAdjoint_mu hP), ← mu_map, hPp j]
      exact hz j
    rw [map_mul, map_sub, map_one, excess_map ρ δ (isSelfAdjoint_mu hP), ← mu_map] at h
    exact h
  have hleρ : ‖mu (P.map ρ)‖ ≤ δ + κ := by
    rw [mu_map]
    refine hbd _ _ (by linarith) fun ε hε => Filter.Eventually.of_forall fun j => ?_
    rw [← mu_map, hPp j]
    linarith [hle j]
  have hfin : ‖mu ((X 1).map ρ)‖ ≤ δ :=
    central_step (D := H →L[ℂ] H) (e := ρ E) (p := P.map ρ) (q := fun s => (X s).map ρ) h0 hr hκ hdec hex
      (map_isStarProjection ρ hP) (hE.map ρ) he1ρ hcommρ hzρ hleρ hρX
  have hlimX := (hlim (mu (X 1))).norm
  have h1 : δ + κ' ≤ ‖⟪ξ, ρ (mu (X 1)) ξ⟫_ℂ‖ := by
    refine ge_of_tendsto hlimX (Filter.Eventually.of_forall fun j => ?_)
    simp only [← mu_map, hXq j]
    rw [hφn j]
    exact (hgt j).le
  have h2 : ‖⟪ξ, ρ (mu (X 1)) ξ⟫_ℂ‖ ≤ ‖mu ((X 1).map ρ)‖ := by
    rw [mu_map]
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans ?_
    simp [hξ]
  linarith

/-- One step. The ideal is the kernel of `π`. -/
theorem one_step {δ : ℝ} (h0 : 0 < δ) {r κ κ' : ℝ} (hr : 0 < r) (hκ : 0 < κ) (hκ' : 0 < κ')
    (hdec : Decreases.{u} δ r κ) (hex : HasFlow.{u} r)
    {C Q : Type u} [CStarAlgebra C] [CStarAlgebra Q] (π : C →⋆ₐ[ℂ] Q) {p : Matrix (Fin 2) (Fin 2) C}
    (hp : IsStarProjection p) (hle : ‖mu p‖ ≤ δ + κ) (hπ : ‖mu (p.map π)‖ ≤ δ) :
    ∃ p' : Matrix (Fin 2) (Fin 2) C, IsStarProjection p' ∧ p'.map π = p.map π ∧
      (∀ i j, ‖p' i j - p i j‖ ≤ 100 * r) ∧ ‖mu p'‖ ≤ δ + κ' := by
  obtain ⟨η, hη, hstep⟩ := exists_step_bound h0 hr hκ hκ' hdec hex
  have hz : π (excess δ (mu p)) = 0 := by
    rw [excess_map π δ (isSelfAdjoint_mu hp), ← mu_map]
    exact excess_eq_zero hπ
  obtain ⟨e, he, he1, hπe, hcomm, hunit⟩ :=
    exists_quasicentral π (fun ij : Fin 2 × Fin 2 => p ij.1 ij.2) hz hη
  have hτ := isSelfAdjoint_smul_ofReal r he
  have hτn := norm_smul_ofReal_le hr.le (norm_le_one_of_symm he1)
  obtain ⟨q, hq⟩ := hex C ((r : ℂ) • e) p hτ hτn hp
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨q 1, hq.isStarProjection hτ hp h1, ?_, fun i j => (hq.norm_sub_le hτ hp h1 i j).trans (by linarith),
    hstep C e p q hp he he1 (fun i j => hcomm (i, j)) hunit hle hq⟩
  have h := hq.map π
  rw [map_smul, hπe, smul_zero] at h
  exact h.unique (isFlow_zero _) h1

/-! ### The lifting theorem -/

/-- The lifting theorem. -/
theorem exists_lift {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (hc : ∀ n : ℕ, (n : ℝ) * δ ≠ 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (C Q : Type u) [CStarAlgebra C] [CStarAlgebra Q] (π : C →⋆ₐ[ℂ] Q)
      (p : Matrix (Fin 2) (Fin 2) C), IsStarProjection p → ‖mu p‖ ≤ δ + κ → ‖mu (p.map π)‖ ≤ δ →
      ∃ p' : Matrix (Fin 2) (Fin 2) C, IsStarProjection p' ∧ p'.map π = p.map π ∧ ‖mu p'‖ ≤ δ := by
  obtain ⟨c, hc0, hcex⟩ := exists_isFlow.{u}
  have hflow : HasFlow.{u} c := fun D _ τ p hτ hle hp => hcex D τ p hτ hle hp
  have hr : ∀ k : ℕ, 0 < c / 2 ^ k := fun k => by positivity
  have hrc : ∀ k : ℕ, c / 2 ^ k ≤ c := fun k => div_le_self hc0.le (one_le_pow₀ one_le_two)
  have hex : ∀ k : ℕ, HasFlow.{u} (c / 2 ^ k) := fun k => hflow.mono (hrc k)
  choose K hK0 hKdec using fun k : ℕ => exists_decreases h0 h1 hc (hr k) (hex k)
  let κ : ℕ → ℝ := fun k => min (K k) (1 / 2 ^ k)
  have hκ0 : ∀ k, 0 < κ k := fun k => lt_min (hK0 k) (by positivity)
  have hκdec : ∀ k, Decreases.{u} δ (c / 2 ^ k) (κ k) := fun k => (hKdec k).mono (min_le_left _ _)
  have hκle : ∀ k, κ k ≤ (1 / 2) ^ k := fun k => (min_le_right _ _).trans (by simp)
  refine ⟨κ 0, hκ0 0, fun C Q _ _ π p hp hle hπ => ?_⟩
  let Good : ℕ → Matrix (Fin 2) (Fin 2) C → Prop := fun k x =>
    IsStarProjection x ∧ x.map π = p.map π ∧ ‖mu x‖ ≤ δ + κ k
  have hstep : ∀ k (x : {x // Good k x}), ∃ y : {y // Good (k + 1) y},
      ∀ i j, ‖y.1 i j - x.1 i j‖ ≤ 100 * (c / 2 ^ k) := fun k x => by
    obtain ⟨y, hy, hyπ, hyx, hyn⟩ := one_step h0 (hr k) (hκ0 k) (hκ0 (k + 1)) (hκdec k) (hex k) π x.2.1 x.2.2.2
      (by rw [x.2.2.1]; exact hπ)
    exact ⟨⟨y, hy, hyπ.trans x.2.2.1, hyn⟩, hyx⟩
  choose next hnext using hstep
  let X : ∀ k, {x // Good k x} := fun k => Nat.rec ⟨p, hp, rfl, hle⟩ (fun k x => next k x) k
  have hX : ∀ k i j, ‖(X (k + 1)).1 i j - (X k).1 i j‖ ≤ 100 * (c / 2 ^ k) := fun k => hnext k (X k)
  have hcau : ∀ i j, CauchySeq fun k => (X k).1 i j := fun i j =>
    cauchySeq_of_le_geometric_two (C := 200 * c) fun k => by
      rw [dist_comm, dist_eq_norm]
      refine (hX k i j).trans (le_of_eq ?_)
      ring
  choose L hL using fun i j => cauchySeq_tendsto_of_complete (hcau i j)
  refine ⟨Matrix.of L, ⟨?_, ?_⟩, ?_, ?_⟩
  · ext i j
    have h1 : Filter.Tendsto (fun k => ((X k).1 * (X k).1) i j) Filter.atTop
        (nhds ((Matrix.of L * Matrix.of L) i j)) := by
      simp only [Matrix.mul_apply, Matrix.of_apply]
      exact tendsto_finsetSum _ fun k _ => (hL i k).mul (hL k j)
    refine tendsto_nhds_unique h1 ((hL i j).congr fun k => ?_)
    rw [(X k).2.1.isIdempotentElem.eq]
  · ext i j
    have h1 : Filter.Tendsto (fun k => (star (X k).1) i j) Filter.atTop (nhds ((star (Matrix.of L)) i j)) := by
      simp only [Matrix.star_apply, Matrix.of_apply]
      exact (hL j i).star
    refine tendsto_nhds_unique h1 ((hL i j).congr fun k => ?_)
    rw [(X k).2.1.isSelfAdjoint.star_eq]
  · ext i j
    have h1 : Filter.Tendsto (fun k => π ((X k).1 i j)) Filter.atTop (nhds (π (L i j))) :=
      ((continuous_starAlgHom π).tendsto _).comp (hL i j)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k => ?_)
    exact (congrFun (congrFun (X k).2.2.1 i) j).symm
  · have h1 : Filter.Tendsto (fun k => ‖mu (X k).1‖) Filter.atTop (nhds ‖mu (Matrix.of L)‖) := by
      refine Filter.Tendsto.norm ?_
      simp only [mu, Matrix.of_apply]
      exact ((hL 0 0).add (hL 1 1)).sub tendsto_const_nhds
    have h2 : Filter.Tendsto (fun k : ℕ => δ + (1 / 2 : ℝ) ^ k) Filter.atTop (nhds δ) := by
      simpa using tendsto_const_nhds.add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    exact le_of_tendsto_of_tendsto' h1 h2 fun k => (X k).2.2.2.trans (by linarith [hκle k])

end SoftSphere
