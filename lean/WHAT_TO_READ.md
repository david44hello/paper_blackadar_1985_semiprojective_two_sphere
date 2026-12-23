# What to read

This guide explains what the Lean files prove about *Blackadar's (1985) Semiprojective Limit Question Solved for the Two-Sphere* and where to look.

## The short version

1. The Main Theorem is in `SoftSphere/Paper/Statements.lean`. The definitions it uses are in `SoftSphere/Defs/Main.lean`. To trust the result, read these two files. Lean checks the rest.
2. Parts (a), (b) and (d) use no outside result. The soft spheres are constructed, not assumed.
3. Part (c) is deduced from two published theorems of others. These are hypotheses of the Lean theorems, written out in full. The table below lists them. For wedges of circles and two-spheres they are not needed.

## The main theorems

| Paper | Lean, in `Paper/Statements.lean` | Results of others that it uses |
| --- | --- | --- |
| Main Theorem (a) | `main_theorem_a`, with `soft_sphere_exists` | none |
| Main Theorem (b) | `main_theorem_b_limit`, `main_theorem_b_strongShapeSystem` | none |
| Main Theorem (c), for finite wedges | `finite_wedge_strongShapeSystem` | none |
| Main Theorem (c), first sentence | `main_theorem_c` | `homotopy` |
| Main Theorem (c), second sentence | `main_theorem_c_simplyConnected` | `homotopy`, `wall` |
| Main Theorem (d) | `main_theorem_d`, with `freeGroup_not_exact` | none |
| Critical levels (abstract, Lemma 2.2) | `critical_levels`, `critical_levels_attained` | none |

Lemma 2.1, Theorem 4.2 and Propositions 4.3 and 4.4 are in `Paper/Lemmas.lean`. They use no outside result. The same file has two consequences from Section 5: `section_5_free_fundamental_group`, with the hypotheses `homotopy` and `wall`, and `corollary_5_1`, with Theorem A of J. R. Carrión and C. Schafhauser (arXiv:2311.06677) as its hypothesis. The lifting property in Corollary 5.1 is defined in `Defs/Lifting.lean`, after Definitions 1.1, 1.3 and 5.1 of that paper. `CLAIM_MAP.tsv` lists the claims above with their Lean names.

## The results of others

| Hypothesis | Statement | Source |
| --- | --- | --- |
| `homotopy` | If two separable $C^\ast$-algebras are homotopy equivalent and one has a strong shape system, so has the other. | H. Thiel, *Inductive limits of semiprojective $C^\ast$-algebras*, Adv. Math. 347 (2019), Theorem 4.9(4), or, as the paper cites it, Corollary 4.5 with B. Blackadar, *Shape theory for $C^\ast$-algebras*, Math. Scand. 56 (1985), Corollary 4.11 |
| `wall` | A finite connected CW complex of dimension at most two with free fundamental group is homotopy equivalent to a finite wedge of circles and two-spheres. | C. T. C. Wall, *Finiteness conditions for CW-complexes*, Ann. of Math. 81 (1965), Proposition 3.3, p. 67. A finite connected complex of dimension at most two satisfies its conditions D2 and F2, by dimension and by Theorem A there |

For simply connected complexes the paper also argues the conclusion of `wall` directly, from the theorems of Hurewicz and Whitehead. Mathlib does not contain these two theorems. The Lean proof uses the theorem of Wall, which the paper cites for free fundamental groups. This topological step is assumed, not proved.

Several results that the paper cites or uses without proof are proved here, so they are not hypotheses:

- the functions on the circle form a semiprojective algebra (Loring), in `Circle`;
- strong shape systems pass to unitizations and direct sums (Thiel, Proposition 4.1 and Theorem 4.9(1)), in `UnitizationShape` and `DirectSum`, in the cases that are used;
- $C^\ast(F_2)$ is not exact (Wassermann), in `Wassermann`;
- exactness passes to $2 \times 2$ matrices and to subalgebras, and nuclear $C^\ast$-algebras are exact, in `Permanence`, `PermanenceMatrix` and `PermanenceNuclear`.

## The definitions

- **Soft sphere** (`IsSoftSphere`). The universal property: the entries of the projection $p$ satisfy the relations and generate the algebra, and every solution in a unital $C^\ast$-algebra is the image of $p$.
- **Semiprojective** (`IsSemiprojective`). A quotient $C/I$ is presented by a surjective $\ast$-homomorphism with kernel $I$. Nothing is assumed to be unital. Separability is stated separately.
- **Inductive limit** (`IsCStarLimit`). Compatible maps with dense union of ranges, where the norm of an element in the limit is the limit of the norms.
- **Exact** and **nuclear** (`IsExact`, `IsNuclear`). Written with the minimal and the maximal norm on the algebraic tensor product. The two norms are suprema over representations. `minNorm_isLUB` and `maxNorm_isLUB` show that these suprema are genuine.
- **Finite wedge** (`Wedge k l`). The one-point compactification of $k$ open arcs and $l$ open discs, as in the paper's proof of (c).

Algebras are taken in one universe level. This is the usual reading of "every $C^\ast$-algebra" in Lean. Parts (a) and (d) and the critical levels hold at every universe level. Parts (b) and (c) are stated at the lowest one, where $C(S^2)$ and $C(X)$ live.

## How the proof is organized

| Step | Files |
| --- | --- |
| Critical levels: if $\mu(p) = p_{11} + p_{22} - 1$ is a scalar $c$, $0 < c < 1$, in a nonzero algebra, then $1/c$ is an integer | `Critical` |
| The flow on projections, and that $\Vert \mu(p) \Vert$ does not increase along it | `Flow`, `Monotone` |
| States, and limits of representations | `Representation` |
| Uniform decrease, one step, and the lifting theorem | `Quasicentral`, `Lift` |
| Quotients by increasing ideals, corners, and part (a) | `System`, `MainA` |
| The soft spheres exist, $S_0 = C(S^2)$, and the limit in (b) | `Universal`, `Sphere`, `Range`, `MainB`, `Levels` |
| Part (c) | `Transfer`, `Circle`, `UnitizationShape`, `DirectSum`, `Wedges`, `WedgeSeparable`, `Complexes` |
| Part (d): the embedding of $C^\ast(F_2)$ into $M_2(S_\delta)$ and permanence of exactness | `FreeEmbedding`, `GroupAlgebra`, `Permanence`, `PermanenceMatrix`, `PermanenceNuclear` |
| Part (d): $C^\ast(F_2)$ is not exact | `Regular`, `FreeGroupFacts`, `PingPong`, `Wassermann` |
| Propositions 4.3 and 4.4 | `Homotopy`, `Ranks` |

## Where the Lean proof differs from the paper

1. **Uniform decrease (Proposition 3.3).** The paper writes the flow by variation of constants and iterates integrals. The Lean proof looks only at the end of the flow. If $\Vert \mu \Vert \le \delta$ along the flow and a vector attains $\delta$ at the end, then the kernel of $\delta - \mu(p_t)$ is invariant under the entries of $p_t$, because a nonnegative function that vanishes at the end has a derivative that is at most zero there. On this kernel $\mu(p_t) = \delta$, and Lemma 2.2 applies.
2. **Monotonicity (Lemma 3.2).** The norm bound comes from one step of length $h$: the map $b \mapsto (1 - hG) b (1 - hG) + 2h \Psi(b)$ is positive and sends 1 to $1 + h^2 G^2$.
3. **Sequence algebras.** The paper divides bounded sequences by null sequences. The Lean proof uses a representation of the bounded sequences that is a limit of the representations given by states. No quotient of $C^\ast$-algebras is formed.
4. **Lemma 4.1.** Instead of irreducible representations, a state that is sharp on the central element $e$ makes $e$ a scalar.
5. **Quasicentral elements.** They are averages of approximate units, chosen one after the other. No separation theorem is used.
6. **Flow time.** The flow is needed only for short times, so the Lean files solve it on $[0, 1]$ for small speeds.
7. **Part (d).** The paper embeds the group algebra of $(\mathbb{Z}/2) \ast \mathbb{Z}$ and then finds $F_2$ inside. The Lean proof embeds $C^\ast(F_2)$ into $M_2(S_\delta)$ directly, with the same formulas.
8. **Wassermann's theorem.** The functional $g \otimes h \mapsto [g = h]$ is bounded for the minimal norm on $C^\ast(F_2) \otimes C^\ast(F_2)$, because $F_2$ is residually finite, and it vanishes on the ideal given by the kernel of the regular representation. On a sum $\sum_i s_i \otimes s_i$ of nine suitable elements it is 9, while the norm of the image over the reduced algebra is at most 6. If $C^\ast(F_2)$ were exact, these two facts would contradict each other.

None of these changes a statement of the Main Theorem.

## What is not here

The remarks on the torus, on Enders' dimension theorem and on the $SU(2)$ picture of the fuzzy sphere are not formalized. Lemmas 3.1, 3.2 and 4.1 and Proposition 3.3 are proved in the form that the main theorems need, for short times.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
