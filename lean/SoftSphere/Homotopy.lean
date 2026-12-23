-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Lift
public import SoftSphere.MainA
public import SoftSphere.Range
public import SoftSphere.Defs
import Mathlib

@[expose] public section

/-!
# Nothing happens between critical levels

Between two neighbouring critical levels the flow lowers `‖μ‖` by a fixed amount in each run. So every projection at the
upper level is joined to a projection at the lower level by a path of projections, and along this path the norm of `μ`
never grows, not even after a homomorphism is applied.
-/

namespace SoftSphere

universe u

open Set Topology

/-! ### Uniform decrease on a compact set of noncritical levels -/

/-- No level strictly between `1/(n+1)` and `1/n` is of the form `1/m`. -/
theorem mul_ne_one_of_between {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (h1 : 1 / ((n : ℝ) + 1) < x) (h2 : x < 1 / (n : ℝ)) (m : ℕ) :
    (m : ℝ) * x ≠ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : 0 < x := lt_trans (by positivity) h1
  rw [div_lt_iff₀ (by positivity)] at h1
  rw [lt_div_iff₀ hn0] at h2
  intro h
  rcases Nat.lt_or_ge n m with hm | hm
  · have hm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hm
    nlinarith
  · have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
    nlinarith

/-- On a compact set of noncritical levels one run of the flow lowers the norm of `μ` by a fixed amount. -/
theorem exists_uniform_decrease {K : Set ℝ} (hK : IsCompact K)
    (hcrit : ∀ x ∈ K, 0 < x ∧ x < 1 ∧ ∀ n : ℕ, (n : ℝ) * x ≠ 1) {r : ℝ} (hr : 0 < r) (hex : HasFlow.{u} r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (D : Type u) [CStarAlgebra D] (p : Matrix (Fin 2) (Fin 2) D)
      (q : ℝ → Matrix (Fin 2) (Fin 2) D), IsStarProjection p → IsFlow (algebraMap ℂ D r) p q → ‖mu p‖ ∈ K →
        ‖mu (q 1)‖ ≤ ‖mu p‖ - ε := by
  refine hK.induction_on (p := fun K => ∃ ε : ℝ, 0 < ε ∧ ∀ (D : Type u) [CStarAlgebra D]
    (p : Matrix (Fin 2) (Fin 2) D) (q : ℝ → Matrix (Fin 2) (Fin 2) D), IsStarProjection p →
      IsFlow (algebraMap ℂ D r) p q → ‖mu p‖ ∈ K → ‖mu (q 1)‖ ≤ ‖mu p‖ - ε) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun D _ p q _ _ h => h.elim⟩
  · rintro s t hst ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun D _ p q hp hq hs => h D p q hp hq (hst hs)⟩
  · rintro s t ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩
    refine ⟨min ε ε', lt_min hε hε', fun D _ p q hp hq hst => ?_⟩
    rcases hst with hs | ht
    · linarith [h D p q hp hq hs, min_le_left ε ε']
    · linarith [h' D p q hp hq ht, min_le_right ε ε']
  · intro x hx
    obtain ⟨h0, h1, hc⟩ := hcrit x hx
    obtain ⟨κ, hκ, hdec⟩ := exists_decreases h0 h1 hc hr hex
    refine ⟨Ioo (x - κ / 2) (x + κ / 2), mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)),
      κ / 2, by positivity, fun D _ p q hp hq hm => ?_⟩
    linarith [hdec D p q hp hq (by linarith [hm.2]), hm.1]

/-! ### Paths of projections -/

/-- The projections over `D` at level `δ`. -/
def level (δ : ℝ) (D : Type u) [CStarAlgebra D] : Set (Matrix (Fin 2) (Fin 2) D) :=
  {q | IsStarProjection q ∧ ‖mu q‖ ≤ δ}

/-- The projections `q` over `D` with `‖μ(q)‖ ≤ ‖μ(p)‖`, also after any unital homomorphism is applied to `q` and `p`. -/
def below {D : Type u} [CStarAlgebra D] (p : Matrix (Fin 2) (Fin 2) D) : Set (Matrix (Fin 2) (Fin 2) D) :=
  {q | IsStarProjection q ∧ ∀ (E : Type u) [CStarAlgebra E] (π : D →⋆ₐ[ℂ] E), ‖mu (q.map π)‖ ≤ ‖mu (p.map π)‖}

theorem self_mem_below {D : Type u} [CStarAlgebra D] {p : Matrix (Fin 2) (Fin 2) D} (hp : IsStarProjection p) :
    p ∈ below p :=
  ⟨hp, fun _ _ _ => le_rfl⟩

theorem below_subset {D : Type u} [CStarAlgebra D] {p q : Matrix (Fin 2) (Fin 2) D} (hq : q ∈ below p) :
    below q ⊆ below p :=
  fun _ hx => ⟨hx.1, fun E _ π => (hx.2 E π).trans (hq.2 E π)⟩

/-- A homomorphism maps the projections below `p` into the level of the image of `p`. -/
theorem map_mem_level {D E : Type u} [CStarAlgebra D] [CStarAlgebra E] {p q : Matrix (Fin 2) (Fin 2) D}
    (hq : q ∈ below p) (π : D →⋆ₐ[ℂ] E) {δ : ℝ} (hδ : ‖mu (p.map π)‖ ≤ δ) : q.map π ∈ level δ E :=
  ⟨map_isStarProjection π hq.1, (hq.2 E π).trans hδ⟩

theorem norm_mu_le_of_mem_below {D : Type u} [CStarAlgebra D] {p q : Matrix (Fin 2) (Fin 2) D} (hq : q ∈ below p) :
    ‖mu q‖ ≤ ‖mu p‖ :=
  hq.2 D (StarAlgHom.id ℂ D)

theorem below_subset_level {D : Type u} [CStarAlgebra D] {p : Matrix (Fin 2) (Fin 2) D} {δ : ℝ} (hδ : ‖mu p‖ ≤ δ) :
    below p ⊆ level δ D :=
  fun _ hq => ⟨hq.1, (norm_mu_le_of_mem_below hq).trans hδ⟩

/-- The flow with constant speed stays below its starting point. -/
theorem IsFlow.mem_below {D : Type u} [CStarAlgebra D] {r : ℝ} (hr : 0 ≤ r) {p : Matrix (Fin 2) (Fin 2) D}
    (hp : IsStarProjection p) {q : ℝ → Matrix (Fin 2) (Fin 2) D} (hq : IsFlow (algebraMap ℂ D r) p q) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : q s ∈ below p := by
  refine ⟨hq.isStarProjection (isSelfAdjoint_algebraMap_ofReal D r) hp hs, fun E _ π => ?_⟩
  have h := hq.map π
  rw [AlgHomClass.commutes π] at h
  exact h.norm_mu_le hr (map_isStarProjection π hp) hs

/-- One run of the flow is a path of projections below the starting point. -/
theorem IsFlow.joinedIn {D : Type u} [CStarAlgebra D] {r : ℝ} (hr : 0 ≤ r) {p : Matrix (Fin 2) (Fin 2) D}
    (hp : IsStarProjection p) {q : ℝ → Matrix (Fin 2) (Fin 2) D} (hq : IsFlow (algebraMap ℂ D r) p q) :
    JoinedIn (below p) p (q 1) := by
  refine JoinedIn.ofLine (f := q) ?_ hq.init rfl ?_
  · exact continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => fun s hs => (hq.deriv s hs i j).continuousWithinAt
  · rintro _ ⟨s, hs, rfl⟩
    exact hq.mem_below hr hp hs

/-- Between neighbouring critical levels every projection is joined to a projection at the lower level, by a path of
projections below it. -/
theorem exists_joinedIn {δ δ' : ℝ} (hcrit : ∀ x ∈ Icc δ' δ, 0 < x ∧ x < 1 ∧ ∀ n : ℕ, (n : ℝ) * x ≠ 1) (D : Type u)
    [CStarAlgebra D] {p : Matrix (Fin 2) (Fin 2) D} (hp : p ∈ level δ D) :
    ∃ p', JoinedIn (below p) p p' ∧ ‖mu p'‖ ≤ δ' := by
  obtain ⟨r, hr, hflow⟩ := exists_isFlow.{u}
  have hex : HasFlow.{u} r := hflow
  obtain ⟨ε, hε, hdec⟩ := exists_uniform_decrease isCompact_Icc hcrit hr hex
  have key : ∀ (k : ℕ) (p : Matrix (Fin 2) (Fin 2) D), p ∈ level δ D → ‖mu p‖ ≤ δ' + k * ε →
      ∃ p', JoinedIn (below p) p p' ∧ ‖mu p'‖ ≤ δ' := by
    intro k
    induction k with
    | zero => exact fun p hp h => ⟨p, JoinedIn.refl (self_mem_below hp.1), by simpa using h⟩
    | succ k ih =>
      intro p hp h
      rcases le_or_gt ‖mu p‖ δ' with hle | hgt
      · exact ⟨p, JoinedIn.refl (self_mem_below hp.1), hle⟩
      · obtain ⟨q, hq⟩ := hex D _ p (isSelfAdjoint_algebraMap_ofReal D r) (norm_algebraMap_ofReal_le D hr.le) hp.1
        have hpath := hq.joinedIn hr.le hp.1
        have hdrop := hdec D p q hp.1 hq ⟨hgt.le, hp.2⟩
        push_cast at h
        obtain ⟨p', hp', hle⟩ := ih (q 1) (below_subset_level hp.2 hpath.target_mem) (by linarith)
        exact ⟨p', hpath.trans (hp'.mono (below_subset hpath.target_mem)), hle⟩
  obtain ⟨k, hk⟩ := exists_nat_ge ((δ - δ') / ε)
  rw [div_le_iff₀ hε] at hk
  exact key k p hp (by linarith [hp.2])

/-! ### From paths of projections to homotopies -/

/-- A path of projections at level `δ` is one projection at level `δ` over the paths in `D`. -/
theorem exists_level_of_joinedIn {D : Type u} [CStarAlgebra D] {δ : ℝ} {p q : Matrix (Fin 2) (Fin 2) D}
    (h : JoinedIn (level δ D) p q) :
    ∃ P ∈ level δ C(unitInterval, D), (∀ i j, P i j 0 = p i j) ∧ ∀ i j, P i j 1 = q i j := by
  let γ := h.somePath
  have hγ : ∀ t, γ t ∈ level δ D := h.somePath_mem
  let P : Matrix (Fin 2) (Fin 2) C(unitInterval, D) := Matrix.of fun i j =>
    ⟨fun t => γ t i j, γ.continuous.matrix_elem i j⟩
  refine ⟨P, ⟨⟨?_, ?_⟩, ?_⟩, fun i j => ?_, fun i j => ?_⟩
  · ext i j t
    have ht := congrFun (congrFun (hγ t).1.isIdempotentElem.eq i) j
    rw [Matrix.mul_apply, Fin.sum_univ_two] at ht ⊢
    exact ht
  · ext i j t
    exact congrFun (congrFun (hγ t).1.isSelfAdjoint.star_eq i) j
  · exact (ContinuousMap.norm_le_of_nonempty _).2 fun t => (hγ t).2
  · exact congrFun (congrFun γ.source i) j
  · exact congrFun (congrFun γ.target i) j

/-- Evaluation of a path in `D` at the time `t`. -/
def evalPath {D : Type u} [CStarAlgebra D] (t : unitInterval) : C(unitInterval, D) →⋆ₙₐ[ℂ] D where
  toFun f := f t
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

/-- Two unital homomorphisms on a soft sphere are homotopic when the images of the generating projection are joined by a
path of projections at the same level. -/
theorem IsSoftSphere.homotopic {δ : ℝ} {S D : Type u} [CStarAlgebra S] [CStarAlgebra D] {p : Matrix (Fin 2) (Fin 2) S}
    (hS : IsSoftSphere δ S p) (φ ψ : S →⋆ₐ[ℂ] D) (h : JoinedIn (level δ D) (p.map φ) (p.map ψ)) :
    Homotopic φ.toNonUnitalStarAlgHom ψ.toNonUnitalStarAlgHom := by
  obtain ⟨P, hP, h0, h1⟩ := exists_level_of_joinedIn h
  obtain ⟨H, hH⟩ := hS.lift C(unitInterval, D) P hP.1 hP.2
  have hend : ∀ (t : unitInterval) (χ : S →⋆ₐ[ℂ] D), (∀ i j, P i j t = χ (p i j)) → ∀ a, H a t = χ a := by
    intro t χ hχ
    refine hS.nonUnitalHom_ext (φ := (evalPath t).comp H.toNonUnitalStarAlgHom) (ψ := χ.toNonUnitalStarAlgHom)
      ?_ fun i j => ?_
    · change H 1 t = χ 1
      rw [map_one, map_one, ContinuousMap.one_apply]
    · change H (p i j) t = χ (p i j)
      rw [hH, hχ]
  exact ⟨H.toNonUnitalStarAlgHom, hend 0 φ h0, hend 1 ψ h1⟩

/-- A unital homomorphism that maps the entries of `p` to the generators of a soft sphere is onto. -/
theorem IsSoftSphere.surjective_of_map {δ : ℝ} {S S' : Type u} [CStarAlgebra S] [CStarAlgebra S']
    {p : Matrix (Fin 2) (Fin 2) S} {p' : Matrix (Fin 2) (Fin 2) S'} (hS' : IsSoftSphere δ S' p') (φ : S →⋆ₐ[ℂ] S')
    (h : ∀ i j, φ (p i j) = p' i j) : Function.Surjective φ := by
  refine surjective_of_denseRange φ (hS'.dense.mono ?_)
  have hle : StarAlgebra.adjoin ℂ (Set.range fun ij : Fin 2 × Fin 2 => p' ij.1 ij.2) ≤ φ.range := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ ⟨ij, rfl⟩
    exact ⟨p ij.1 ij.2, h ij.1 ij.2⟩
  exact hle

/-- Between two neighbouring critical levels the canonical surjection `S_δ → S_δ'` is a homotopy equivalence. -/
theorem homotopyEquivalence_between_levels {n : ℕ} (hn : 1 ≤ n) {δ δ' : ℝ} (h1 : 1 / ((n : ℝ) + 1) < δ') (h2 : δ' < δ)
    (h3 : δ < 1 / (n : ℝ)) {S S' : Type u} [CStarAlgebra S] [CStarAlgebra S'] {p : Matrix (Fin 2) (Fin 2) S}
    {p' : Matrix (Fin 2) (Fin 2) S'} (hS : IsSoftSphere δ S p) (hS' : IsSoftSphere δ' S' p') :
    ∃ (φ : S →⋆ₐ[ℂ] S') (β : S' →⋆ₐ[ℂ] S), (∀ i j, φ (p i j) = p' i j) ∧ Function.Surjective φ ∧
      Homotopic (β.comp φ).toNonUnitalStarAlgHom (NonUnitalStarAlgHom.id ℂ S) ∧
      Homotopic (φ.comp β).toNonUnitalStarAlgHom (NonUnitalStarAlgHom.id ℂ S') := by
  have hcrit : ∀ x ∈ Icc δ' δ, 0 < x ∧ x < 1 ∧ ∀ m : ℕ, (m : ℝ) * x ≠ 1 := fun x hx => by
    have hl := h1.trans_le hx.1
    have hu := hx.2.trans_lt h3
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨lt_trans (by positivity) hl, hu.trans_le (div_le_self zero_le_one hn1), mul_ne_one_of_between hn hl hu⟩
  obtain ⟨φ, hφ⟩ := hS.lift S' p' hS'.proj (hS'.norm_le.trans h2.le)
  have hφp : p.map φ = p' := Matrix.ext hφ
  obtain ⟨q, hpq, hqδ⟩ := exists_joinedIn hcrit S (p := p) ⟨hS.proj, hS.norm_le⟩
  obtain ⟨β, hβ⟩ := hS'.lift S q hpq.target_mem.1 hqδ
  have hβp : p'.map β = q := Matrix.ext hβ
  refine ⟨φ, β, hφ, hS'.surjective_of_map φ hφ, ?_, ?_⟩
  · refine hS.homotopic (β.comp φ) (StarAlgHom.id ℂ S) ?_
    have e1 : p.map (β.comp φ) = q := by rw [← hβp, ← hφp]; rfl
    have e2 : p.map (StarAlgHom.id ℂ S) = p := rfl
    rw [e1, e2]
    exact (hpq.mono (below_subset_level hS.norm_le)).symm
  · refine hS'.homotopic (φ.comp β) (StarAlgHom.id ℂ S') ?_
    have e1 : p'.map (φ.comp β) = q.map φ := by rw [← hβp]; rfl
    have e2 : p'.map (StarAlgHom.id ℂ S') = p.map φ := hφp.symm
    rw [e1, e2]
    have hcont : Continuous fun x : Matrix (Fin 2) (Fin 2) S => x.map φ :=
      continuous_id.matrix_map (continuous_starAlgHom φ)
    refine ((hpq.map hcont.continuousOn).mono ?_).symm
    rintro _ ⟨x, hx, rfl⟩
    exact map_mem_level hx φ (by rw [hφp]; exact hS'.norm_le)

end SoftSphere
