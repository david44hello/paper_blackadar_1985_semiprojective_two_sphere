-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SoftSphere.Defs
import Mathlib

@[expose] public section

/-!
# The free group is residually finite

Left multiplication by a generator is a partial injection of the finite ball of radius `N`. Extend it to a
permutation of the ball. The resulting action moves `1` to `g` for every `g` in the ball.
-/

namespace SoftSphere

/-- Left multiplication by `a`, where it stays in a finite set `S`, extends to a permutation of `S`. -/
theorem exists_perm_extending_mul {G : Type*} [Group G] (S : Set G) [Finite S] (a : G) :
    ∃ σ : Equiv.Perm S, ∀ (x y : S), (y : G) = a * x → σ x = y := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun x : {x : S // a * (x : G) ∈ S} => (x : S)) (fun x => ⟨a * ((x : S) : G), x.2⟩)
    Subtype.val_injective
    (fun x y h => Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val h))))
  refine ⟨σ, fun x y h => ?_⟩
  exact (hσ ⟨x, h ▸ y.2⟩).trans (Subtype.ext h.symm)

/-- Balls of the free group on two generators are finite. -/
theorem finite_ball (N : ℕ) : {x : FreeGroup (Fin 2) | x.norm ≤ N}.Finite :=
  (List.finite_length_le (Fin 2 × Bool) N).preimage FreeGroup.toWord_injective.injOn

/-- If `σ i` extends the left multiplication by the generator `i` on the ball of radius `N`, then the word `L` of
length at most `N` moves `1` to the element that it spells. -/
theorem lift_apply_one {N : ℕ} (σ : Fin 2 → Equiv.Perm {x : FreeGroup (Fin 2) | x.norm ≤ N})
    (hσ : ∀ (i : Fin 2) (x y : {x : FreeGroup (Fin 2) | x.norm ≤ N}),
      (y : FreeGroup (Fin 2)) = FreeGroup.of i * x → σ i x = y)
    (L : List (Fin 2 × Bool)) (hL : L.length ≤ N) :
    FreeGroup.lift σ (FreeGroup.mk L) ⟨1, by simp⟩ = ⟨FreeGroup.mk L, FreeGroup.norm_mk_le.trans hL⟩ := by
  induction L with
  | nil => exact congrFun (congrArg DFunLike.coe (map_one (FreeGroup.lift σ))) _
  | cons s L ih =>
    obtain ⟨i, b⟩ := s
    have hL' : L.length ≤ N := (Nat.le_succ _).trans hL
    have hmul : FreeGroup.mk ((i, b) :: L) = FreeGroup.mk [(i, b)] * FreeGroup.mk L := by
      rw [FreeGroup.mul_mk]; rfl
    have key : FreeGroup.lift σ (FreeGroup.mk ((i, b) :: L)) ⟨1, by simp⟩ =
        FreeGroup.lift σ (FreeGroup.mk [(i, b)]) ⟨FreeGroup.mk L, FreeGroup.norm_mk_le.trans hL'⟩ := by
      rw [hmul, map_mul, Equiv.Perm.mul_apply, ih hL']
    rw [key]
    cases b with
    | true =>
      have h1 : FreeGroup.lift σ (FreeGroup.mk [(i, true)]) = σ i := FreeGroup.lift_apply_of
      rw [h1]
      exact hσ i _ _ hmul
    | false =>
      have h0 : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
      rw [h0, map_inv, FreeGroup.lift_apply_of, Equiv.Perm.inv_eq_iff_eq]
      refine (hσ i _ _ ?_).symm
      change FreeGroup.mk L = FreeGroup.of i * FreeGroup.mk ((i, false) :: L)
      rw [hmul, h0, mul_inv_cancel_left]

/-- The free group on two generators is residually finite: a finite quotient separates finitely many elements from 1. -/
theorem exists_finite_quotient (F : Finset (FreeGroup (Fin 2))) :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Finite Γ) (q : FreeGroup (Fin 2) →* Γ), ∀ g ∈ F, q g = 1 → g = 1 := by
  let N : ℕ := F.sup FreeGroup.norm
  have : Finite {x : FreeGroup (Fin 2) | x.norm ≤ N} := (finite_ball N).to_subtype
  choose σ hσ using fun i : Fin 2 =>
    exists_perm_extending_mul {x : FreeGroup (Fin 2) | x.norm ≤ N} (FreeGroup.of i)
  refine ⟨Equiv.Perm {x : FreeGroup (Fin 2) | x.norm ≤ N}, inferInstance, inferInstance,
    FreeGroup.lift σ, fun g hg h => ?_⟩
  have hN : g.toWord.length ≤ N := Finset.le_sup (f := FreeGroup.norm) hg
  have h1 := congrArg Subtype.val (lift_apply_one σ hσ g.toWord hN)
  simp only [FreeGroup.mk_toWord, h, Equiv.Perm.one_apply] at h1
  exact h1.symm

end SoftSphere
