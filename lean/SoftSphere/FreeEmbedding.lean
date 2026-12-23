-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Range
import Mathlib

@[expose] public section

/-!
# The full `C*`-algebra of the free group inside `M₂(S_δ)`
-/

namespace SoftSphere

universe u

/-! ### Unitary dilations of contractions -/

section Dilation

variable {S : Type u} [CStarAlgebra S] [PartialOrder S] [StarOrderedRing S]

/-- What commutes with the square of a positive element commutes with the element. -/
theorem commute_of_commute_sq {a x : S} (ha : 0 ≤ a) (h : Commute (a * a) x) : Commute a x := by
  have := h.cfcₙ_nnreal NNReal.sqrt
  rwa [← CFC.sqrt, CFC.sqrt_mul_self a ha] at this

/-- If `b` intertwines `d²` and `c²` for positive `c` and `d`, then it intertwines `d` and `c`. -/
theorem mul_eq_mul_of_sq {b c d : S} (hc : 0 ≤ c) (hd : 0 ≤ d) (h : b * (d * d) = c * c * b) : b * d = c * b := by
  let T : CStarMatrix (Fin 2) (Fin 2) S := CStarMatrix.ofMatrix !![0, b; 0, 0]
  let E : CStarMatrix (Fin 2) (Fin 2) S := CStarMatrix.ofMatrix !![c, 0; 0, d]
  let R : CStarMatrix (Fin 2) (Fin 2) S := CStarMatrix.ofMatrix !![CFC.sqrt c, 0; 0, CFC.sqrt d]
  have hR : E = star R * R := by
    have h1 := CFC.sqrt_mul_sqrt_self c hc
    have h2 := CFC.sqrt_mul_sqrt_self d hd
    have h3 : star (CFC.sqrt c) = CFC.sqrt c := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg c)).star_eq
    have h4 : star (CFC.sqrt d) = CFC.sqrt d := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg d)).star_eq
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, R, CStarMatrix.mul_apply, CStarMatrix.star_apply, h1, h2, h3, h4]
  have hE : 0 ≤ E := hR ▸ star_mul_self_nonneg R
  have hcomm : Commute (E * E) T := by
    show E * E * T = T * (E * E)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, T, CStarMatrix.mul_apply, h]
  have := congrArg (fun X : CStarMatrix (Fin 2) (Fin 2) S => X 0 1) (commute_of_commute_sq hE hcomm).eq
  simpa [E, T, CStarMatrix.mul_apply] using this.symm

/-- The defect of a contraction. -/
theorem exists_defect {b : S} (hb : ‖b‖ ≤ 1) : ∃ c : S, 0 ≤ c ∧ c * c = 1 - b * star b := by
  have h : 0 ≤ 1 - b * star b := by
    rw [sub_nonneg, ← CStarAlgebra.norm_le_one_iff_of_nonneg _ (mul_star_self_nonneg b), CStarRing.norm_self_mul_star]
    nlinarith [norm_nonneg b]
  exact ⟨CFC.sqrt (1 - b * star b), CFC.sqrt_nonneg _, CFC.sqrt_mul_sqrt_self _ h⟩

/-- A contraction `b` is the upper left corner of a unitary over `S`, and every `*`-homomorphism that maps `b` to a
unitary kills the off-diagonal entries. -/
theorem exists_unitary_dilation {b : S} (hb : ‖b‖ ≤ 1) :
    ∃ V : unitary (CStarMatrix (Fin 2) (Fin 2) S), (V : CStarMatrix (Fin 2) (Fin 2) S) 0 0 = b ∧
      ∀ (D : Type u) [CStarAlgebra D] (ρ : S →⋆ₐ[ℂ] D), ρ b ∈ unitary D →
        ρ ((V : CStarMatrix (Fin 2) (Fin 2) S) 0 1) = 0 ∧ ρ ((V : CStarMatrix (Fin 2) (Fin 2) S) 1 0) = 0 := by
  obtain ⟨c, hc0, hc⟩ := exists_defect hb
  obtain ⟨d, hd0, hd⟩ := exists_defect (b := star b) (by rwa [norm_star])
  rw [star_star] at hd
  have hcs : star c = c := (IsSelfAdjoint.of_nonneg hc0).star_eq
  have hds : star d = d := (IsSelfAdjoint.of_nonneg hd0).star_eq
  have h1 : b * d = c * b := mul_eq_mul_of_sq hc0 hd0 (by rw [hc, hd]; noncomm_ring)
  have h2 : d * star b = star b * c := by
    have := congrArg star h1
    rwa [star_mul, star_mul, hcs, hds] at this
  let V : CStarMatrix (Fin 2) (Fin 2) S := CStarMatrix.ofMatrix !![b, c; d, -star b]
  have hV : V ∈ unitary (CStarMatrix (Fin 2) (Fin 2) S) := by
    rw [Unitary.mem_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [V, CStarMatrix.mul_apply, CStarMatrix.star_apply, hcs, hds, hc, hd, h1, h2]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [V, CStarMatrix.mul_apply, CStarMatrix.star_apply, hcs, hds, hc, hd, h1, h2]
  refine ⟨⟨V, hV⟩, rfl, fun D _ ρ hρ => ⟨?_, ?_⟩⟩
  · show ρ c = 0
    have : star (ρ c) * ρ c = 0 := by
      rw [← map_star, hcs, ← map_mul, hc, map_sub, map_mul, map_star, map_one, Unitary.mul_star_self_of_mem hρ, sub_self]
    exact star_mul_self_eq_zero.1 this
  · show ρ d = 0
    have : star (ρ d) * ρ d = 0 := by
      rw [← map_star, hds, ← map_mul, hd, map_sub, map_mul, map_star, map_one, Unitary.star_mul_self_of_mem hρ, sub_self]
    exact star_mul_self_eq_zero.1 this

end Dilation

/-! ### A symmetry and a unitary in a quotient of the soft sphere -/

/-- The matrix `(1 + u)/2` with `u = [[ε s, γ w], [γ w*, -ε w* s w]]`. It is a projection under the conditions of
`isStarProjection_symmProj`. -/
noncomputable def symmProj {D : Type*} [CStarAlgebra D] (ε γ : ℝ) (s w : D) : Matrix (Fin 2) (Fin 2) D :=
  !![(2⁻¹ : ℝ) • (1 + ε • s), (2⁻¹ : ℝ) • (γ • w); (2⁻¹ : ℝ) • (γ • star w), (2⁻¹ : ℝ) • (1 - ε • (star w * s * w))]

theorem isStarProjection_symmProj {D : Type*} [CStarAlgebra D] {ε γ : ℝ} (h : ε * ε + γ * γ = 1) {s w : D}
    (hs : star s = s) (hs2 : s * s = 1) (hw : w ∈ unitary D) : IsStarProjection (symmProj ε γ s w) := by
  have h1 : star w * w = 1 := Unitary.star_mul_self_of_mem hw
  have h2 : w * star w = 1 := Unitary.mul_star_self_of_mem hw
  have h3 : w * (star w * s * w) = s * w := by rw [mul_assoc, ← mul_assoc, h2, one_mul]
  have h4 : star w * s * w * star w = star w * s := by rw [mul_assoc, h2, mul_one]
  have h5 : star w * s * w * (star w * s * w) = 1 := by
    rw [mul_assoc (star w * s), h3, mul_assoc, ← mul_assoc s, hs2, one_mul, h1]
  have hk : (ε * ε) • (1 : D) + (γ * γ) • (1 : D) = 1 := by rw [← add_smul, h, one_smul]
  refine ⟨?_, ?_⟩
  · show symmProj ε γ s w * symmProj ε γ s w = symmProj ε γ s w
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [symmProj, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_add, add_mul,
        mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_sub, smul_smul,
        h1, h2, h3, h4, h5, hs2]
    · linear_combination (norm := module) (4⁻¹ : ℝ) • hk
    · module
    · module
    · linear_combination (norm := module) (4⁻¹ : ℝ) • hk
  · show star (symmProj ε γ s w) = symmProj ε γ s w
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symmProj, Matrix.star_apply, hs, mul_assoc]

theorem norm_le_one_of_mem_unitary {D : Type*} [CStarAlgebra D] {v : D} (hv : v ∈ unitary D) : ‖v‖ ≤ 1 := by
  nontriviality D
  exact (CStarRing.norm_of_mem_unitary hv).le

theorem norm_mu_symmProj_le {D : Type*} [CStarAlgebra D] {ε γ : ℝ} (hε : 0 ≤ ε) {s w : D} (hs : s ∈ unitary D)
    (hw : w ∈ unitary D) : ‖mu (symmProj ε γ s w)‖ ≤ ε := by
  have h1 : mu (symmProj ε γ s w) = (2⁻¹ * ε) • (s - star w * s * w) := by
    simp only [mu, symmProj, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    module
  have h2 : star w * s * w ∈ unitary D := mul_mem (mul_mem (Unitary.star_mem hw) hs) hw
  have h3 : ‖s - star w * s * w‖ ≤ 2 := by
    linarith [norm_sub_le s (star w * s * w), norm_le_one_of_mem_unitary hs, norm_le_one_of_mem_unitary h2]
  rw [h1, norm_smul, Real.norm_of_nonneg (by positivity)]
  nlinarith

/-- For `δ > 0` every symmetry `s` and every unitary `w` of a `C*`-algebra lie in the range of one
`*`-homomorphism on `S_δ`. -/
theorem exists_symmetry_unitary_mem_range {δ : ℝ} (h0 : 0 < δ) {S : Type u} [CStarAlgebra S]
    {p : Matrix (Fin 2) (Fin 2) S} (hS : IsSoftSphere δ S p) {D : Type u} [CStarAlgebra D] {s w : D}
    (hs : star s = s) (hs2 : s * s = 1) (hw : w ∈ unitary D) :
    ∃ ρ : S →⋆ₐ[ℂ] D, (∃ x, ρ x = s) ∧ ∃ y, ρ y = w := by
  obtain ⟨ε, hε0, hε1, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε ≤ δ :=
    ⟨min δ 2⁻¹, lt_min h0 (by norm_num), (min_le_right _ _).trans_lt (by norm_num), min_le_left _ _⟩
  have hpos : 0 < 1 - ε * ε := by nlinarith
  set γ : ℝ := √(1 - ε * ε) with hγ
  have hγ0 : 0 < γ := Real.sqrt_pos.2 hpos
  have hsum : ε * ε + γ * γ = 1 := by rw [hγ, Real.mul_self_sqrt hpos.le]; ring
  have hsu : s ∈ unitary D := by rw [Unitary.mem_iff, hs]; exact ⟨hs2, hs2⟩
  obtain ⟨ρ, hρ⟩ := hS.lift D (symmProj ε γ s w) (isStarProjection_symmProj hsum hs hs2 hw)
    ((norm_mu_symmProj_le hε0.le hsu hw).trans hεδ)
  have hreal : ∀ (r : ℝ) (x : S), ρ (r • x) = r • ρ x := fun r x => by
    rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
  refine ⟨ρ, ⟨ε⁻¹ • ((2 : ℝ) • p 0 0 - 1), ?_⟩, ⟨γ⁻¹ • ((2 : ℝ) • p 0 1), ?_⟩⟩
  · rw [hreal, map_sub, hreal, hρ, map_one]
    simp only [symmProj, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, smul_smul]
    norm_num
    rw [smul_smul, inv_mul_cancel₀ hε0.ne', one_smul]
  · rw [hreal, hreal, hρ]
    simp only [symmProj, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_smul]
    rw [show γ⁻¹ * (2 * (2⁻¹ * γ)) = 1 by field_simp, one_smul]

/-! ### Corners of `2 × 2` matrices over `2 × 2` matrices -/

section Corner

variable {S B : Type u} [CStarAlgebra S] [CStarAlgebra B]

/-- Applying `ρ` to the entries of `X` gives a diagonal matrix, its upper left entry is a diagonal matrix, and the
upper left entry of the latter is `b`. -/
structure IsCorner (ρ : S →⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) B) (X : CStarMatrix (Fin 2) (Fin 2) S) (b : B) :
    Prop where
  h01 : ρ (X 0 1) = 0
  h10 : ρ (X 1 0) = 0
  k01 : ρ (X 0 0) 0 1 = 0
  k10 : ρ (X 0 0) 1 0 = 0
  k00 : ρ (X 0 0) 0 0 = b

variable {ρ : S →⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) B} {X Y : CStarMatrix (Fin 2) (Fin 2) S} {b c : B}

theorem isCorner_algebraMap (r : ℂ) : IsCorner ρ (algebraMap ℂ _ r) (algebraMap ℂ B r) := by
  have h (i j : Fin 2) : (algebraMap ℂ (CStarMatrix (Fin 2) (Fin 2) S) r) i j =
      if i = j then algebraMap ℂ S r else 0 := CStarMatrix.algebraMap_apply
  have h' (i j : Fin 2) : (algebraMap ℂ (CStarMatrix (Fin 2) (Fin 2) B) r) i j =
      if i = j then algebraMap ℂ B r else 0 := CStarMatrix.algebraMap_apply
  constructor <;> rw [h] <;> simp [AlgHomClass.commutes, h']

theorem IsCorner.add (hX : IsCorner ρ X b) (hY : IsCorner ρ Y c) : IsCorner ρ (X + Y) (b + c) := by
  constructor <;> simp [CStarMatrix.add_apply, map_add, hX.h01, hX.h10, hX.k01, hX.k10, hX.k00, hY.h01, hY.h10,
    hY.k01, hY.k10, hY.k00]

theorem IsCorner.mul (hX : IsCorner ρ X b) (hY : IsCorner ρ Y c) : IsCorner ρ (X * Y) (b * c) := by
  constructor <;> simp [CStarMatrix.mul_apply, map_add, map_mul, hX.h01, hX.h10, hX.k01, hX.k10, hX.k00, hY.h01,
    hY.h10, hY.k01, hY.k10, hY.k00]

theorem IsCorner.star (hX : IsCorner ρ X b) : IsCorner ρ (star X) (star b) := by
  constructor <;> simp [CStarMatrix.star_apply, map_star, hX.h01, hX.h10, hX.k01, hX.k10, hX.k00]

theorem continuous_entry {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] (i j : Fin 2) :
    Continuous fun X : CStarMatrix (Fin 2) (Fin 2) D => X i j :=
  (continuous_apply j).comp (continuous_apply i)

/-- If the generators of `B` are corners of their images under `j`, then `j` is injective. -/
theorem injective_of_isCorner [PartialOrder S] [StarOrderedRing S] [PartialOrder B] [StarOrderedRing B]
    (ρ : S →⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) B) (j : B →⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) S) {s : Set B} (hs : Dense (StarAlgebra.adjoin ℂ s : Set B))
    (h : ∀ b ∈ s, IsCorner ρ (j b) b) : Function.Injective j := by
  have hj : Continuous j := map_continuous j
  have hρ : Continuous ρ := map_continuous ρ
  have hc (i k : Fin 2) : Continuous fun b => ρ (j b i k) := hρ.comp ((continuous_entry i k).comp hj)
  have hclosed : IsClosed {b | ρ (j b 0 0) 0 0 = b} :=
    isClosed_eq ((continuous_entry 0 0).comp (hc 0 0)) continuous_id
  have hadj : ∀ b ∈ StarAlgebra.adjoin ℂ s, IsCorner ρ (j b) b := fun b hb => by
    induction hb using StarAlgebra.adjoin_induction with
    | mem x hx => exact h x hx
    | algebraMap r => rw [AlgHomClass.commutes]; exact isCorner_algebraMap r
    | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
    | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy
    | star x _ hx => rw [map_star]; exact hx.star
  have hall : ∀ b, ρ (j b 0 0) 0 0 = b := fun b =>
    hclosed.closure_subset_iff.2 (fun x hx => (hadj x hx).k00) (hs b)
  exact Function.LeftInverse.injective (g := fun X : CStarMatrix (Fin 2) (Fin 2) S => ρ (X 0 0) 0 0) hall

end Corner

/-- For `δ > 0` the algebra `C*(F₂)` embeds into `M₂(S_δ)`. The order on `S` is only needed for the norm of `M₂(S)`
in Mathlib. -/
theorem exists_embedding {δ : ℝ} (h0 : 0 < δ) {S : Type u} [CStarAlgebra S] [PartialOrder S] [StarOrderedRing S]
    {p : Matrix (Fin 2) (Fin 2) S} (hS : IsSoftSphere δ S p) {B : Type u} [CStarAlgebra B]
    {w : FreeGroup (Fin 2) →* unitary B} (hB : IsGroupCStarAlgebra (FreeGroup (Fin 2)) B w) :
    ∃ j : B →⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) S, Function.Injective j := by
  let _ := CStarAlgebra.spectralOrder B
  have _ := CStarAlgebra.spectralOrderedRing B
  have hu (i : Fin 2) : star (w (FreeGroup.of i) : B) * w (FreeGroup.of i) = 1 :=
    Unitary.star_mul_self_of_mem (w (FreeGroup.of i)).2
  have hu' (i : Fin 2) : (w (FreeGroup.of i) : B) * star (w (FreeGroup.of i) : B) = 1 :=
    Unitary.mul_star_self_of_mem (w (FreeGroup.of i)).2
  let f : CStarMatrix (Fin 2) (Fin 2) B := CStarMatrix.ofMatrix !![0, 1; 1, 0]
  let g : CStarMatrix (Fin 2) (Fin 2) B :=
    CStarMatrix.ofMatrix !![(w (FreeGroup.of 0) : B), 0; 0, (w (FreeGroup.of 1) : B)]
  have hf : star f = f := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f, CStarMatrix.star_apply]
  have hf2 : f * f = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f, CStarMatrix.mul_apply]
  have hfu : f ∈ unitary (CStarMatrix (Fin 2) (Fin 2) B) := by rw [Unitary.mem_iff, hf]; exact ⟨hf2, hf2⟩
  have hg : g ∈ unitary (CStarMatrix (Fin 2) (Fin 2) B) := by
    rw [Unitary.mem_iff]
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [g, CStarMatrix.star_apply, CStarMatrix.mul_apply, hu, hu']
  obtain ⟨ρ, ⟨x, hx⟩, y, hy⟩ := exists_symmetry_unitary_mem_range h0 hS hf hf2 hg
  obtain ⟨x', hx', hxn⟩ := exists_preimage_norm_le ρ x
  obtain ⟨y', hy', hyn⟩ := exists_preimage_norm_le ρ y
  rw [hx] at hx' hxn
  rw [hy] at hy' hyn
  obtain ⟨X, hX, hXρ⟩ := exists_unitary_dilation (hxn.trans (norm_le_one_of_mem_unitary hfu))
  obtain ⟨Y, hY, hYρ⟩ := exists_unitary_dilation (hyn.trans (norm_le_one_of_mem_unitary hg))
  obtain ⟨hX01, hX10⟩ := hXρ _ ρ (by rwa [hx'])
  obtain ⟨hY01, hY10⟩ := hYρ _ ρ (by rwa [hy'])
  rw [← hX] at hx'
  rw [← hY] at hy'
  obtain ⟨j, hj⟩ := hB.lift _ (FreeGroup.lift ![Y, X * Y * star X])
  refine ⟨j, injective_of_isCorner ρ j hB.dense ?_⟩
  rintro _ ⟨a, rfl⟩
  have hof : ∀ i, IsCorner ρ (j (w (FreeGroup.of i))) (w (FreeGroup.of i)) := by
    intro i
    rw [hj, FreeGroup.lift_apply_of]
    fin_cases i
    · constructor <;> simp [hY01, hY10, hy', g]
    · constructor <;>
        simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, map_star, hX01, hX10, hx', hY01, hY10, hy', f, g]
  induction a using FreeGroup.induction_on with
  | one => simpa using isCorner_algebraMap (ρ := ρ) 1
  | of i => exact hof i
  | inv_of i _ =>
    beta_reduce
    rw [map_inv, ← Unitary.star_eq_inv, Unitary.coe_star, map_star]
    exact (hof i).star
  | mul a b ha hb => simpa using ha.mul hb

end SoftSphere
