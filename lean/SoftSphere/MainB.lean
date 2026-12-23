-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Representation
public import SoftSphere.MainA
public import SoftSphere.Universal
public import SoftSphere.Sphere
public import SoftSphere.Range
import Mathlib

@[expose] public section

/-!
# `C(S²)` is an inductive limit of semiprojective `C*`-algebras
-/

namespace SoftSphere

open scoped ComplexOrder InnerProductSpace

universe u

/-! ### Homomorphisms on a soft sphere -/

section Hom

variable {δ : ℝ} {S : Type} [CStarAlgebra S] {p : Matrix (Fin 2) (Fin 2) S}

/-- A star subalgebra that contains the entries of `p` is dense. -/
theorem IsSoftSphere.dense_of_mem (hS : IsSoftSphere δ S p) (T : StarSubalgebra ℂ S) (hT : ∀ i j, p i j ∈ T) :
    Dense (T : Set S) := by
  refine hS.dense.mono ?_
  have hle : StarAlgebra.adjoin ℂ (Set.range fun ij : Fin 2 × Fin 2 => p ij.1 ij.2) ≤ T := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ ⟨ij, rfl⟩
    exact hT ij.1 ij.2
  exact hle

/-- Unital `*`-homomorphisms on a soft sphere are determined by the images of the generators. -/
theorem IsSoftSphere.hom_ext (hS : IsSoftSphere δ S p) {D : Type*} [CStarAlgebra D] {φ ψ : S →⋆ₐ[ℂ] D}
    (h : ∀ i j, φ (p i j) = ψ (p i j)) : φ = ψ := by
  have hdense : Dense (StarAlgHom.equalizer φ ψ : Set S) := hS.dense_of_mem _ h
  have hφ : Continuous φ := continuous_starAlgHom φ
  have hψ : Continuous ψ := continuous_starAlgHom ψ
  have hclosed : IsClosed {a : S | φ a = ψ a} := isClosed_eq hφ hψ
  refine StarAlgHom.ext fun a => ?_
  have ha : a ∈ closure (StarAlgHom.equalizer φ ψ : Set S) := hdense a
  exact hclosed.closure_subset_iff.2 (fun _ hb => hb) ha

/-- A unital `*`-homomorphism between soft spheres that maps generators to generators is surjective. -/
theorem IsSoftSphere.surjective {δ' : ℝ} {S' : Type} [CStarAlgebra S'] {p' : Matrix (Fin 2) (Fin 2) S'}
    (hS' : IsSoftSphere δ' S' p') (φ : S →⋆ₐ[ℂ] S') (h : ∀ i j, φ (p i j) = p' i j) :
    Function.Surjective φ := by
  refine surjective_of_denseRange φ ?_
  have hdense := hS'.dense_of_mem φ.range fun i j => ⟨p i j, h i j⟩
  exact hdense

end Hom

theorem norm_map_star_mul_self {A D : Type*} [CStarAlgebra A] [CStarAlgebra D] (φ : A →⋆ₐ[ℂ] D) (a : A) :
    ‖φ (star a * a)‖ = ‖φ a‖ ^ 2 := by
  rw [map_mul, map_star, CStarRing.norm_star_mul_self, sq]

theorem isStarProjection_map {A D : Type*} [CStarAlgebra A] [CStarAlgebra D] (φ : A →⋆ₐ[ℂ] D)
    {p : Matrix (Fin 2) (Fin 2) A} (hp : IsStarProjection p) : IsStarProjection (p.map φ) := by
  refine ⟨?_, ?_⟩
  · have h := congrArg (fun q : Matrix (Fin 2) (Fin 2) A => q.map φ) hp.isIdempotentElem.eq
    ext i j
    have hij := congrFun (congrFun h i) j
    simpa [Matrix.mul_apply] using hij
  · ext i j
    have hij := congrFun (congrFun hp.isSelfAdjoint.star_eq i) j
    simp only [Matrix.star_apply, Matrix.map_apply] at hij ⊢
    rw [← map_star, hij]

/-- `S_δ ≠ 0`. -/
theorem IsSoftSphere.nontrivial {δ : ℝ} (hδ : 0 ≤ δ) {S : Type u} [CStarAlgebra S] {p : Matrix (Fin 2) (Fin 2) S}
    (hS : IsSoftSphere δ S p) : Nontrivial S := by
  obtain ⟨φ, -⟩ := hS.lift C(PUnit.{u + 1}, ℂ) !![1, 0; 0, 0]
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]⟩ (by simpa [mu] using hδ)
  exact ⟨0, 1, fun h => zero_ne_one (α := C(PUnit.{u + 1}, ℂ)) (by simpa using congrArg φ h)⟩

/-- `‖x‖²` is the value of a state at `x* x`. -/
theorem exists_state_norm_sq {D : Type} [CStarAlgebra D] [Nontrivial D] (x : D) :
    ∃ φ : D →ₗ[ℂ] ℂ, IsState φ ∧ φ (star x * x) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨φ, hφ, h⟩ := exists_norming_state (IsSelfAdjoint.star_mul_self x)
  have hnorm : ‖star x * x‖ = ‖x‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]
  rw [hnorm] at h
  refine ⟨φ, hφ, h.elim id fun hneg => ?_⟩
  have h0 := hφ.nonneg x
  rw [hneg, ← Complex.ofReal_neg, Complex.zero_le_real] at h0
  have hz : ‖x‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  rw [hneg, hz]
  simp

/-! ### The sequence of soft spheres -/

section Sequence

variable {S : ℕ → Type} [∀ n, CStarAlgebra (S n)]

/-- The unital form of `trans`. -/
def transHom (f : ∀ n, S n →⋆ₐ[ℂ] S (n + 1)) (n : ℕ) : ∀ k, S n →⋆ₐ[ℂ] S (n + k)
  | 0 => StarAlgHom.id ℂ _
  | k + 1 => (f (n + k)).comp (transHom f n k)

theorem trans_eq_transHom (f : ∀ n, S n →⋆ₐ[ℂ] S (n + 1)) (n k : ℕ) (b : S n) :
    trans (fun n => (f n).toNonUnitalStarAlgHom) n k b = transHom f n k b := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (f (n + k)) ih

theorem transHom_gen {f : ∀ n, S n →⋆ₐ[ℂ] S (n + 1)} {p : ∀ n, Matrix (Fin 2) (Fin 2) (S n)}
    (hf : ∀ n i j, f n (p n i j) = p (n + 1) i j) (n k : ℕ) (i j : Fin 2) :
    transHom f n k (p n i j) = p (n + k) i j := by
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg (f (n + k)) ih).trans (hf (n + k) i j)

theorem comp_transHom {D : Type*} [CStarAlgebra D] {f : ∀ n, S n →⋆ₐ[ℂ] S (n + 1)} {g : ∀ n, S n →⋆ₐ[ℂ] D}
    (hg : ∀ n b, g (n + 1) (f n b) = g n b) (n k : ℕ) (b : S n) : g (n + k) (transHom f n k b) = g n b := by
  induction k with
  | zero => rfl
  | succ k ih => exact (hg (n + k) _).trans ih

theorem norm_transHom_antitone (f : ∀ n, S n →⋆ₐ[ℂ] S (n + 1)) (n : ℕ) (b : S n) :
    Antitone fun k => ‖transHom f n k b‖ :=
  antitone_nat_of_succ_le fun k => NonUnitalStarAlgHom.norm_apply_le (f (n + k)) (transHom f n k b)

/-- The limit of the norms along the sequence is at most the norm in `C(S²)`. -/
theorem le_norm_of_tendsto {δ : ℕ → ℝ} (hanti : Antitone δ) (hlim : Filter.Tendsto δ Filter.atTop (nhds 0))
    {p : ∀ n, Matrix (Fin 2) (Fin 2) (S n)} (hS : ∀ n, IsSoftSphere (δ n) (S n) (p n))
    {f : ∀ n, S n →⋆ₐ[ℂ] S (n + 1)} (hf : ∀ n i j, f n (p n i j) = p (n + 1) i j)
    {g : ∀ n, S n →⋆ₐ[ℂ] C(TwoSphere, ℂ)} (hg : ∀ n i j, g n (p n i j) = bott i j)
    (n : ℕ) (b : S n) {c : ℝ}
    (hc : Filter.Tendsto (fun k => ‖transHom f n k b‖) Filter.atTop (nhds c)) : c ≤ ‖g n b‖ := by
  have hδ : ∀ n, 0 ≤ δ n := fun n => hanti.le_of_tendsto hlim n
  have : ∀ k, Nontrivial (S (n + k)) := fun k => (hS (n + k)).nontrivial (hδ _)
  choose φ hφ hφb using fun k => exists_state_norm_sq (transHom f n k b)
  obtain ⟨A, _, ev, H, _, _, _, ρ, ξ, hex, hle, hξ, hten, hρ⟩ :=
    exists_limit_representation (fun k => S (n + k)) φ hφ
  -- elements of `A` are determined by their coordinates
  have hinj : ∀ x y : A, (∀ k, ev k x = ev k y) → x = y := fun x y hxy => by
    have h0 := hle (x - y) 0 fun k => by rw [map_sub, hxy k, sub_self, norm_zero]
    rw [max_self] at h0
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
  -- the sequence of the generators
  have hP : ∀ i j, ∃ a : A, ∀ k, ev k a = p (n + k) i j := fun i j =>
    hex (fun k => p (n + k) i j) ⟨‖p n i j‖, fun k => by
      rw [← transHom_gen hf n k i j]
      exact NonUnitalStarAlgHom.norm_apply_le (transHom f n k) (p n i j)⟩
  choose P hP using hP
  have hPev : ∀ k, (Matrix.of P).map (ev k) = p (n + k) := fun k => by
    ext i j
    exact hP i j k
  have hPproj : IsStarProjection (Matrix.of P) := by
    refine ⟨?_, ?_⟩
    · ext i j
      refine hinj _ _ fun k => ?_
      have hij := congrFun (congrFun (hS (n + k)).proj.isIdempotentElem.eq i) j
      simpa [Matrix.mul_apply, hP] using hij
    · ext i j
      refine hinj _ _ fun k => ?_
      have hij := congrFun (congrFun (hS (n + k)).proj.isSelfAdjoint.star_eq i) j
      simpa [Matrix.star_apply, hP, map_star] using hij
  have hmu : ∀ k, ‖ev k (mu (Matrix.of P))‖ ≤ δ (n + k) := fun k => by
    have h := mu_map (ev k) (Matrix.of P)
    have h' : ev k (mu (Matrix.of P)) = mu (p (n + k)) := by
      rw [← hPev k]
      exact h.symm
    rw [h']
    exact (hS (n + k)).norm_le
  -- the homomorphism `b ↦ (f_{n,k} b)_k`
  obtain ⟨Φ, hΦ⟩ := (hS n).lift A (Matrix.of P) hPproj
    ((hle _ (δ n) fun k => (hmu k).trans (hanti (Nat.le_add_right n k))).trans (max_eq_left (hδ n)).le)
  have hevΦ : ∀ k x, ev k (Φ x) = transHom f n k x := fun k x => by
    have h : (ev k).comp Φ = transHom f n k := (hS n).hom_ext fun i j => by
      rw [StarAlgHom.comp_apply, hΦ, transHom_gen hf]
      exact hP i j k
    exact DFunLike.congr_fun h x
  -- in the representation the relation at level zero holds
  have hρmu : ρ (mu (Matrix.of P)) = 0 := by
    refine norm_le_zero_iff.1 (hρ _ 0 le_rfl fun ε hε => ?_)
    have hshift : Filter.Tendsto (fun k => δ (n + k)) Filter.atTop (nhds 0) :=
      hlim.comp (Filter.tendsto_atTop_mono (fun k => Nat.le_add_left k n) Filter.tendsto_id)
    filter_upwards [hshift.eventually_lt_const hε] with k hk
    rw [zero_add]
    exact (hmu k).trans hk.le
  obtain ⟨θ, hθ⟩ := isSoftSphere_bott.lift (H →L[ℂ] H) ((Matrix.of P).map ρ) (isStarProjection_map ρ hPproj) (by
    have h := mu_map ρ (Matrix.of P)
    have h' : mu ((Matrix.of P).map ρ) = 0 := h.trans hρmu
    rw [h', norm_zero])
  have hθg : ∀ x, ρ (Φ x) = θ (g n x) := fun x => by
    have h : ρ.comp Φ = θ.comp (g n) := (hS n).hom_ext fun i j => by
      rw [StarAlgHom.comp_apply, StarAlgHom.comp_apply, hΦ, hg, hθ, Matrix.map_apply]
    exact DFunLike.congr_fun h x
  -- compare the two limits of `‖f_{n,k} b‖²`
  have hlim1 : Filter.Tendsto (fun k => ((‖transHom f n k b‖ ^ 2 : ℝ) : ℂ))
      (Filter.hyperfilter ℕ : Filter ℕ) (nhds ⟪ξ, ρ (Φ (star b * b)) ξ⟫_ℂ) := by
    refine (hten (Φ (star b * b))).congr fun k => ?_
    rw [hevΦ, map_mul, map_star, hφb]
  have hlim2 : Filter.Tendsto (fun k => ((‖transHom f n k b‖ ^ 2 : ℝ) : ℂ))
      (Filter.hyperfilter ℕ : Filter ℕ) (nhds ((c ^ 2 : ℝ) : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto _).comp (hc.pow 2)).mono_left Nat.hyperfilter_le_atTop
  have heq : ⟪ξ, ρ (Φ (star b * b)) ξ⟫_ℂ = ((c ^ 2 : ℝ) : ℂ) := tendsto_nhds_unique hlim1 hlim2
  have hnorm : c ^ 2 ≤ ‖g n b‖ ^ 2 := by
    calc c ^ 2 = ‖⟪ξ, ρ (Φ (star b * b)) ξ⟫_ℂ‖ := by
          rw [heq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg c)]
      _ ≤ ‖ξ‖ * ‖ρ (Φ (star b * b)) ξ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ξ‖ * (‖ρ (Φ (star b * b))‖ * ‖ξ‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖θ (g n (star b * b))‖ := by rw [hξ, one_mul, mul_one, hθg]
      _ ≤ ‖g n (star b * b)‖ := NonUnitalStarAlgHom.norm_apply_le θ _
      _ = ‖g n b‖ ^ 2 := norm_map_star_mul_self (g n) b
  exact le_of_sq_le_sq hnorm (norm_nonneg _)

theorem tendsto_norm_transHom {δ : ℕ → ℝ} (hanti : Antitone δ) (hlim : Filter.Tendsto δ Filter.atTop (nhds 0))
    {p : ∀ n, Matrix (Fin 2) (Fin 2) (S n)} (hS : ∀ n, IsSoftSphere (δ n) (S n) (p n))
    {f : ∀ n, S n →⋆ₐ[ℂ] S (n + 1)} (hf : ∀ n i j, f n (p n i j) = p (n + 1) i j)
    {g : ∀ n, S n →⋆ₐ[ℂ] C(TwoSphere, ℂ)} (hg : ∀ n i j, g n (p n i j) = bott i j)
    (hcomm : ∀ n b, g (n + 1) (f n b) = g n b) (n : ℕ) (b : S n) :
    Filter.Tendsto (fun k => ‖transHom f n k b‖) Filter.atTop (nhds ‖g n b‖) := by
  have hge : ∀ k, ‖g n b‖ ≤ ‖transHom f n k b‖ := fun k => by
    rw [← comp_transHom hcomm n k b]
    exact NonUnitalStarAlgHom.norm_apply_le (g (n + k)) _
  have hbdd : BddBelow (Set.range fun k => ‖transHom f n k b‖) := ⟨‖g n b‖, by rintro _ ⟨k, rfl⟩; exact hge k⟩
  have hinf := tendsto_atTop_ciInf (norm_transHom_antitone f n b) hbdd
  have hgec : ‖g n b‖ ≤ ⨅ k, ‖transHom f n k b‖ := le_ciInf hge
  have hle := le_norm_of_tendsto hanti hlim hS hf hg n b hinf
  rwa [le_antisymm hle hgec] at hinf

end Sequence

/-- Soft spheres whose levels do not increase and tend to zero have the limit `C(S²)`, along the canonical maps, which are surjective. -/
theorem exists_isCStarLimit {δ : ℕ → ℝ} (hanti : Antitone δ) (hlim : Filter.Tendsto δ Filter.atTop (nhds 0))
    (S : ℕ → Type) [∀ n, CStarAlgebra (S n)] (p : ∀ n, Matrix (Fin 2) (Fin 2) (S n))
    (hS : ∀ n, IsSoftSphere (δ n) (S n) (p n)) :
    ∃ (f : ∀ n, S n →⋆ₐ[ℂ] S (n + 1)) (g : ∀ n, S n →⋆ₐ[ℂ] C(TwoSphere, ℂ)),
      (∀ n i j, f n (p n i j) = p (n + 1) i j) ∧ (∀ n i j, g n (p n i j) = bott i j) ∧
      (∀ n, Function.Surjective (f n)) ∧ (∀ n, Function.Surjective (g n)) ∧
      IsCStarLimit (fun n => (f n).toNonUnitalStarAlgHom) (fun n => (g n).toNonUnitalStarAlgHom) := by
  have hδ : ∀ n, 0 ≤ δ n := fun n => hanti.le_of_tendsto hlim n
  choose f hf using fun n => (hS n).lift (S (n + 1)) (p (n + 1)) (hS (n + 1)).proj
    ((hS (n + 1)).norm_le.trans (hanti n.le_succ))
  choose g hg using fun n => (hS n).lift C(TwoSphere, ℂ) bott isSoftSphere_bott.proj
    (isSoftSphere_bott.norm_le.trans (hδ n))
  have hcomm : ∀ n b, g (n + 1) (f n b) = g n b := fun n b => by
    have h : (g (n + 1)).comp (f n) = g n := (hS n).hom_ext fun i j => by
      rw [StarAlgHom.comp_apply, hf, hg, hg]
    exact DFunLike.congr_fun h b
  have hgsurj : ∀ n, Function.Surjective (g n) := fun n => isSoftSphere_bott.surjective (g n) (hg n)
  refine ⟨f, g, hf, hg, fun n => (hS (n + 1)).surjective (f n) (hf n), hgsurj, ?_, ?_, ?_⟩
  · intro n
    ext b : 1
    exact hcomm n b
  · refine dense_univ.mono fun x _ => Set.mem_iUnion.2 ⟨0, ?_⟩
    exact hgsurj 0 x
  · intro n b
    simp only [trans_eq_transHom]
    exact tendsto_norm_transHom hanti hlim hS hf hg hcomm n b

end SoftSphere
