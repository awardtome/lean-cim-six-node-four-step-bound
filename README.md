# A Four-Step Upper Bound for the Six-Node Characteristic Imset Polytope (六节点特征 imset 多面体的四步直径上界)

**Zuan Fan (范祖桉), Hainan Normal University (海南师范大学)**

## Result

Let $V=[6]$ and let $c_G$ be the characteristic imset of a DAG $G$ on $V$:
$c_G(S)=1$ exactly when there is a vertex $v\in S$ with $S\setminus\{v\}\subseteq\operatorname{pa}_G(v)$, for each $S\subseteq V$ of size at least two. Define $P_6=\operatorname{conv}\{c_G:G\text{ is a DAG on }V\}$.

The Lean theorem `CIM24.diameter_CIM6_le_four` proves that **any two vertices of $P_6$ can be connected by at most four edges of $P_6$**. Formally, its walks have four steps in the reflexive closure of the geometric edge relation. Deleting self-steps gives a walk of length at most four. Intermediate points are vertices, not just arbitrary points in the polytope. `CIM24.points_eq_vertices` identifies the model's generating points with the extreme points of the convex hull.

This result is an **upper bound**, not a claim that the exact diameter is four. The [separate empty-to-complete result](https://github.com/awardtome/lean-cim-empty-complete-distance) supplies a distance-three pair; distinguishing three from four remains open in this project. No claim of priority is made.
For comparison, [Restadh, *Diameters of the Characteristic Imset Polytopes*, Proposition 2.14](https://arxiv.org/abs/2302.03647) proves the general upper bound $2n-2$, which specializes to 10 for $n=6$. Our bound only concerns $n=6$.

## Proof outline

1. **Enumerate without omitting a DAG.** An injective topological ranking puts any DAG into an order with 15 candidate forward arcs. Compute its 57 binary coordinates and apply all six-label permutations. The proof establishes both directions between the generated vectors and DAG imsets. The enumeration contains 1,067,825 distinct binary vectors.
2. **Certify actual edges.** For endpoints $a,b$, restrict the convex hull to the face on which all coordinates shared by $a,b$ keep their common values. On that face check an integer score $s(x)=\sum_i w_i\mathbf{1}[x_i\ne a_i]$ with $s(a)=s(b)=0$ and $s(x)<0$ for every other generating point on the face. For binary points this score agrees with the affine expression $\sum_i w_i[(1-2a_i)x_i+a_i]$. Maximizing this affine expression on the agreement face gives exactly $[a,b]$. The checker uses finite integer arithmetic; Lean proves the lift to real convex geometry and proves invariance under label permutations.
3. **Connect via hubs.** The 15 designated hubs form a clique. Every vertex is a relabeling of a source with a one-step route to a hub, a certified two-step path to one or more hubs, or is itself a hub. The finite test checks that every pair of reachable hub sets for relabeled two-step sources shares a hub. Two two-step sources therefore meet in at most four steps. A one-step source connects to a two-step source via the hub clique in at most $1+1+2=4$ steps; two one-step sources need no more than three.
4. **Restrict to vertices.** The proof shows the convex hull lies in the unit cube and every binary point in it is extreme. This ensures the actual path can be taken in the vertex set.

## Reproduce

Install Lean 4.24.0 via elan, with the accompanying native toolchain (`lean`, `leanc`, and `lake`). From this directory:

```bash
lake exe cache get
EXTRA=$(lake env printenv LEAN_PATH | tr ':' '\n' | sed "s|^\./|$PWD/|" | paste -sd:)
LEAN_PATH="$EXTRA" bash verify-checkpoint.sh --mathlib
sha256sum -c SHA256SUMS
```

`verify-checkpoint.sh --mathlib` builds in a fresh temporary directory, treats warnings as errors, builds the finite Lean checkers with Lean's native compiler and loads those modules via Lean's `--plugin` flag. The final theorem's axiom report uses only `propext`, `Classical.choice`, `Quot.sound` and the standard `native_decide` trust boundary (`Lean.ofReduceBool` and `Lean.trustCompiler`); no `sorryAx` or project-specific axioms. See `verification.log`.

## Files to start with

- `VertexProof.lean`: final theorem and proof that its points are exactly the vertices.
- `FourSteps.lean`, `HubRoutes.lean`, `RouteWitness.lean`: assembly of routes and hub intersection.
- `GeoEdge.lean`, `GeoScore.lean`, `GeoRelabel.lean`, `GenericCut.lean`: edge geometry and invariance.
- `GeneratedDAG.lean`: exact correspondence between the enumeration and DAGs.
- The four `*.txt` files contain the integer supporting cuts and path records checked by Lean.

## 中文摘要

对六个节点上的所有 DAG 取特征 imset，再取它们的凸包。该凸包的任意两个顶点在其边图上**最多相距四步**。证明不把未找到菱形见证当作相邻，而是逐条核查整数支撑证书，并在 Lean 中证明这些证书确实暴露出原多面体的边。整个证明覆盖全部 1,067,825 个不同的顶点。这里仅证明上界；并未证明有哪两个顶点必须走四步。
