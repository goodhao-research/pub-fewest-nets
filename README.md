# An F/274 lower bound for edge unfoldings of convex polyhedra

**Cyril Regner, Goodhao Research** · Preprint v2.0 · 17 December 2026

[Read the paper (PDF)](english/Fewest_Nets_v2.0_EN.pdf) · [LaTeX source](english/Fewest_Nets_v2.0_EN.tex) · [Česky](czech/Fewest_Nets_v2.0_CZ.pdf) · [中文](chinese/凸多面体沿棱展开的线性分块下界_Fewest_Nets_v2.0_ZH.pdf)

How many connected pieces can a convex polyhedron force when its surface is cut only along edges and laid flat? This is the *Fewest Nets* problem, Problem 22.1 in Demaine and O’Rourke's *Geometric Folding Algorithms*.

For every positive integer **m**, we construct a convex polyhedron with rational vertices and **F = 548m²** triangular faces. Any such unfolding requires **at least 2m² = F/274 pieces**. For instance, the member with m = 4 has 8,768 faces and needs at least 32 pieces.

A tetrahedral grid is covered by 4m² copies of a cap from [Robert D. Barish](https://github.com/RBarish-UTokyo/Durer-Counterexample-Lean4/tree/02aa6aaba14b1159a0e1bb9f40023bb4fba7ea71). Each cap forces a split. There are only 6m² seams where components can reconnect. The proof shows how to make every triangle an actual facet of the convex hull while keeping every obstruction.

## Comparison and dates

[Arseniy Akopyan’s Anti-Dürer theorem](https://github.com/akopjan/anti-duerer/blob/119f9dbc40a0bc3602e61f377d191ccace132bb1/AntiDurer/PatchBound.lean#L155-L198) already implies linear growth. For every positive integer r it supplies an example with at most 4393r + 1 vertices and at least 24r + 1 pieces. Euler’s inequality gives a lower coefficient of 12/4393 in the face budget. Section 1 compares this guarantee with 1/274. The ratio of these two lower coefficients is 4393/3288. The optimal coefficient and the exact minima remain open here.

The author’s private archive records the stereographic proof of Proposition 4 on 7 December 2026. It gives F/275 and a limiting lower ratio of 1/274. The tetrahedral proof of Theorem 1, dated 17 December 2026, gives F/274 for every member of its family. The private date makes no claim to public priority. This preprint has not undergone journal peer review.

## Checking the proofs

The [main theorem](lean/Transfer.lean) and the [bound for every sufficiently large face budget](lean/WorstCase.lean) use the same definition of a piece as the [stereographic proofs](lean/FewestNets.lean). See also the [counterexample to reversing the parameter choices](lean/RoofControl.lean). The identifier `open_problem_22_1_sharp_slope_274` in the original development quantifies over lower slopes strictly less than 1/274. It provides no matching upper bound.

Use Lean 4.35.0-rc2 via elan and the pinned Mathlib revision in `lake-manifest.json`. Extract to a short path on Windows. From this directory, with Git and access to the public dependencies, run

```sh
lake exe cache get
lake build +Check
lake env lean --root=lean lean/Check.lean
```

The first command downloads precompiled Mathlib artifacts. The build can take substantial time and memory. [Check.lean](lean/Check.lean) reports the hypotheses and axioms of the key results. For an optional replay in a fresh Lean kernel, run `lake env leanchecker --fresh -v Check` after building.

The comparison with Akopyan, the corollary for the vertex budget, and the real-limit interpretation of the integer inequalities are explained in the paper. The formal statements concern connected edge unfoldings of whole faces with disjoint interiors. They allow boundary contact. A simple polygon net satisfies these conditions.

## Sources and attribution

The [upstream directory](upstream/) contains 146 unmodified Lean sources from [Robert D. Barish's revision 02aa6aa](https://github.com/RBarish-UTokyo/Durer-Counterexample-Lean4/tree/02aa6aaba14b1159a0e1bb9f40023bb4fba7ea71). The [32 parametric modules](lean/FewestNets/Parametric/) adapt the corresponding files in [FlatDurer/AllAxes](upstream/FlatDurer/AllAxes/). The graph arguments in [MultiNet](lean/FewestNets/MultiNet.lean) and [NoExterior](lean/NoExterior.lean) draw on Barish’s counting proof. [AxSolidBound](lean/FewestNets/AxSolidBound.lean) and [InfiniteFamily](lean/FewestNets/InfiniteFamily.lean) use his protected-cell arguments. Each adapted module identifies its source and changes.

Upstream and adapted material retains the [Apache 2.0 license](upstream/LICENSE). See the [project permission notice](LICENSE) for the original contribution. No Mathlib build products are included.

The English paper is self-contained and can be typeset with XeLaTeX or Tectonic. The Czech and Chinese editions are translations. Please cite the English preprint and its version.
