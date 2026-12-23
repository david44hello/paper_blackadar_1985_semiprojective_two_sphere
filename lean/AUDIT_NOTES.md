# Notes on scope

## Results of others

`main_theorem_c`, `main_theorem_c_simplyConnected`, `section_5_free_fundamental_group` and `corollary_5_1` have results of others as hypotheses. They are theorem parameters, not custom axioms. [WHAT_TO_READ.md](WHAT_TO_READ.md) lists them with their sources. All other theorems in `Paper/` have no such hypothesis.

- `homotopy` is Theorem 4.9(4) of Thiel for homotopy equivalences. The paper cites it as two results: homotopy equivalent separable algebras are shape equivalent, and a strong shape system passes along a shape equivalence. Shape equivalence itself is not defined in the files.
- `wall` covers more than the simply connected case. A simply connected complex has trivial fundamental group, which is free.

## Conventions

- `IsSoftSphere δ S p` is a property of a pair `(S, p)`. `soft_sphere_exists` proves that such a pair exists for every `δ ≥ 0`. Two pairs with the property are isomorphic, by the universal property.
- `1/δ` not an integer is written `∀ n : ℤ, 1 / δ ≠ n`, together with `0 < δ`.
- In `main_theorem_b_limit` Lean's `n = 0, 1, 2, …` stands for the paper's `n + 1`.
- `IsGroupCStarAlgebra G B w` is the universal property of the full group algebra. `exists_isGroupCStarAlgebra` proves that such an algebra exists for every group.
- $C(S^2)$ is `C(TwoSphere, ℂ)` for the unit sphere of the three-dimensional Euclidean space. The Bott projection `bott` is the image of the universal projection.
- A CW complex is a compact Hausdorff space with a finite cell structure on the whole space (`Topology.CWComplex`). "Two-dimensional" is read as dimension at most two.
- "Homotopy equivalent" for spaces is `ContinuousMap.HomotopyEquiv`. For algebras it is `HomotopyEquivalent`, with homotopies given by homomorphisms into the paths `C([0,1], B)`.

## Exactness

`IsExact A` says: for every surjection `π : B → Q` and every `x` in the algebraic tensor product `A ⊗ B`, the distance of `x` to the kernel of `id ⊗ π` is at most the minimal norm of the image of `x` in `A ⊗ Q`. This is the exactness of the sequence of minimal tensor products with `ker π`, `B` and `Q`, written on the dense algebraic tensor products.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
