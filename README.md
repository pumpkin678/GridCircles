# Circles determined by a two-row grid | OEIS A384700

English · [简体中文](README.zh-CN.md)

This Lean 4 project proves the conjectured formula in [OEIS A384700](https://oeis.org/A384700), contributed by Scott R. Shannon and N. J. A. Sloane. The sequence counts distinct circles through non-collinear triples of vertices of a 2 × n grid. The two rows are aligned, with columns numbered from 0 to n − 1.

The main theorem, [`GridCircles.a384700_geometric`](A384700.lean#L468), proves that the set of circles is finite and that its cardinality a(n) satisfies

$$
4a(n) + n^2 + 4n = 2n^3 + 3(n \\bmod 2).
$$

The theorem holds for every natural number n, including the empty grid. The even and odd corollaries give the two closed forms in the OEIS entry. The proof was developed with assistance from OpenAI Codex.

## Verify the proof

Install Git and Lean with Lake. The project pins Lean 4.19.0 and Mathlib v4.19.0. The first run needs network access to fetch dependencies. Run these commands from the repository root.

```sh
lake exe cache get
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true A384700.lean
```

The second command checks the source directly. Its five axiom reports should match [`axioms.txt`](axioms.txt) and list only `propext`, `Classical.choice`, and `Quot.sound`. In an existing project using the same Lean and Mathlib versions, copy `A384700.lean` into that project and run the second command there.

To verify that the result can also be imported from another module, run

```sh
lake build A384700
lake env lean Audit.lean
```

[`Audit.lean`](Audit.lean) checks the theorem statements and derives the values for n = 1, 2, 5, and 50 from the formula.

## Read the proof

All declarations are in the `GridCircles` namespace.

| Declaration | Role in the proof |
| --- | --- |
| `Circle`, `On` | Represent a circle by its real center and squared radius, and express point incidence. |
| `Triple`, `Determined`, `unique_circle` | Cover both orientations of a non-collinear triple and show that each triple determines a unique circle. |
| `throughThree`, `throughThree_eq` | Count positive-radius circles containing at least three grid points and identify them with the circles determined by triples. |
| `key_eq` | For a center with horizontal coordinate s/2, two columns give the same row parameter exactly when they coincide or sum to s. |
| `card_singles`, `card_doubles` | If r column pairs sum to s, then n − r row parameters meet at least one grid point and r meet two. |
| `card_sections` | Count the union of the cases with two hits in the lower row or two hits in the upper row. The result for that axis is 2nr − 3r². |
| `circles_eq`, `decode_injective` | Show that the finite set of codes covers every circle exactly once. |
| `first_moment`, `second_moment` | Evaluate the sums of r and r² over all axes by reflection and induction. |
| `a384700_geometric`, `a384700_even`, `a384700_odd` | Establish finiteness and the counting identity, then derive the two closed forms. |
