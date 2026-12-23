# Disproof of a Jia–Song conjecture on remoteness and the second distance eigenvalue

This repository contains a counterexample — and an infinite counterexample family — to a
published conjecture in spectral graph theory, together with a machine-checked proof in
**Lean 4 / mathlib**.

**Status:** The disproof is fully formalized in [`lean/`](lean/), including the whole infinite
family and the correction to the equality case. See [The Lean proof](#4-the-lean-proof).

> ⚠️ **Verify before publicizing.** The "open" status comes from a January 2024 survey; this
> is November 2026. Before claiming novelty, check Google Scholar for citations of the
> Jia–Song paper and of arXiv:2310.12777 (2024–2026) in case this was already settled. See *Before you publish*
> at the end.

---

## 1. The conjecture

Due to **H. Jia and H. Song**, *Remoteness and distance, distance (signless) Laplacian
eigenvalues of a graph*, J. Inequal. Appl. **2018**:69, Conjecture 3.8. Restated as **Conjecture 1** in the
survey **M. Aouchiche and B. A. Rather**, *Proximity and Remoteness in Graphs: a survey*,
arXiv:2310.12777v2 (22 Jan 2024), where it is listed as **open**.

For a connected graph $G$ of order $n$:
- $d(u,v)$ is the shortest-path distance; $D(G)$ is the $n\times n$ distance matrix.
- $\partial_1 \ge \partial_2 \ge \cdots \ge \partial_n$ are the eigenvalues of $D(G)$ (the
  *distance spectrum*).
- The **remoteness** is $\rho(G) = \max_{v}\frac{1}{n-1}\sum_{u} d(u,v)$ (the largest average
  distance from a vertex to all others).

> **Conjecture (Jia–Song).** Let $G \not\cong K_n,\, K_n - e$ be a connected graph of order
> $n \ge 4$. Then
> $$\rho + \partial_2 \;\ge\; \frac{n}{n-1} + \frac{\,n-1-\sqrt{(n-1)^2+8}\,}{2},$$
> with equality if and only if $G \cong K_n - 2e$ (two independent edges deleted).

Write $B(n) = \dfrac{n}{n-1} + \dfrac{n-1-\sqrt{(n-1)^2+8}}{2}$ for the claimed bound.

**The conjecture is false.**

---

## 2. The result

### 2a. A preliminary defect: the stated equality case is wrong

Independently of any counterexample, the equality clause does not hold as printed.

- $K_n - e$ satisfies $\rho + \partial_2 = B(n)$ **exactly**, for every $n \ge 4$.
- $K_n - 2e$ — the *claimed* extremal graph — gives $\rho + \partial_2 = \frac{n}{n-1}$,
  which is **strictly larger** than $B(n)$. In fact $K_n - me$ gives $\frac{n}{n-1}$ for every $m \ge 2$, so
  no matching-deleted complete graph is extremal.

So the bound $B(n)$ is the value of the *excluded* graph $K_n-e$, while the graph named as
extremal sits well above it. The likely cause is a transcription slip from the companion
$\partial_1$ results in the same paper, where radicand $(n-1)^2+8$ pairs with $K_n-e$ and
$(n-1)^2+16$ pairs with $K_n-2e$.

Under the natural repair (exclude only $K_n$; equality at $K_n-e$) the inequality is **still
false**, as follows.

### 2b. The counterexample family

For $s \ge 2$, let
$$G_s \;=\; K_1 \vee \big(2K_s\big)$$
— the **cone over two disjoint cliques**: one *apex* vertex joined to every vertex of two
vertex-disjoint copies of $K_s$. Then $n = 2s+1$ and $\operatorname{diam}(G_s)=2$.

**Theorem (values).** For every $s \ge 2$,
$$\rho(G_s) = \tfrac{3}{2}, \qquad
  \partial_2(G_s) = \frac{3s-1-\sqrt{9s^2+2s+1}}{2}, \qquad
  \rho+\partial_2 = \frac{3s}{2}+1-\frac{\sqrt{9s^2+2s+1}}{2}.$$

**Theorem (violation).** Every $G_s$ ($s\ge2$) violates the Jia–Song inequality, and
$$\lim_{s\to\infty}(\rho+\partial_2)(G_s) = \tfrac{5}{6}, \qquad
  \lim_{s\to\infty} B(2s+1) = 1,$$
so the deficit does not shrink — it **grows to $\tfrac16$**. The conjecture fails by a
constant margin, not marginally.

*Proof sketch.* $\rho=\tfrac32$: the apex has average distance $1$; each clique vertex is at
distance $1$ from the apex and its $s-1$ clique-mates and distance $2$ from the $s$ opposite
vertices, giving transmission $3s$ and average $3s/(2s)=\tfrac32$. The spectrum of $D(G_s)$ is
$-1$ (multiplicity $2s-2$), $-(s+1)$, and the two roots of $x^2-(3s-1)x-2s$; the smaller root lies in
$(-1,0)$, so it is $\partial_2$. For the violation:
$\rho+\partial_2 < \tfrac56$ reduces to $\sqrt{9s^2+2s+1} > 3s+\tfrac13$, i.e.
$(9s^2+2s+1)-(3s+\tfrac13)^2 = \tfrac89 > 0$ — true for all $s$; and $B(2s+1) > \tfrac56$ for
$s\ge3$ with the $s=2$ case checked exactly. ∎

| $s$ | $n$ | $\rho+\partial_2$ (exact) | value | $B(n)$ | deficit |
|----:|----:|---|------:|------:|--------:|
| 2 | 5 | $4-\sqrt{41}/2$ | 0.7984379 | 0.8005103 | −0.00207 |
| 3 | 7 | $11/2-\sqrt{22}$ | 0.8095842 | 0.8500419 | −0.04046 |
| 4 | 9 | $7-3\sqrt{17}/2$ | 0.8153416 | 0.8823593 | −0.06702 |
| 5 | 11 | $17/2-\sqrt{59}$ | 0.8188543 | 0.9038476 | −0.08499 |
| 6 | 13 | $10-\sqrt{337}/2$ | 0.8212201 | 0.9189193 | −0.09770 |
| ∞ | — | $\to 5/6$ | 0.83333… | $\to 1$ | $\to -1/6$ |

### 2c. The smallest counterexample — checkable by hand

$$G_2 = K_1 \vee 2K_2 \quad (n=5,\ \text{the \textbf{bowtie}/butterfly graph, graph6 } \texttt{DQ\{})$$

Vertices $\{c, a_1, a_2, b_1, b_2\}$; edges $ca_1, ca_2, cb_1, cb_2, a_1a_2, b_1b_2$.
Distance matrix (order $c, a_1, a_2, b_1, b_2$):

$$D = \begin{pmatrix}
0&1&1&1&1\\
1&0&1&2&2\\
1&1&0&2&2\\
1&2&2&0&1\\
1&2&2&1&0
\end{pmatrix}$$

- Row sums $4,6,6,6,6$, so $\rho = 6/4 = 3/2$.
- Characteristic polynomial factors so that $\partial_2 = \dfrac{5-\sqrt{41}}{2} \approx -0.7015621$.
- Hence $\rho+\partial_2 = 4-\dfrac{\sqrt{41}}{2} \approx 0.7984379$, strictly below
  $B(5) = \dfrac{13}{4}-\sqrt{6} \approx 0.8005103$.

A $5\times5$ eigenvalue computation — seconds in any CAS, and the exact comparison
$4-\tfrac{\sqrt{41}}{2} < \tfrac{13}{4}-\sqrt6$ is elementary (square to compare $\sqrt{41}$
and $\sqrt6$ terms).

---

## 3. How it was found

Exhaustive sweep of all connected graphs by order (nauty `geng`); distance spectra screened in
floating point (`numpy`), every candidate re-verified in exact radicals (`sympy`). At $n\le8$
the only sub-bound graphs are the excluded $K_n$ plus **two genuine violators**: `DQ{` ($n=5$)
and `FQhVw` ($n=7$). Recognizing these as $K_1 \vee 2K_2$ and $K_1 \vee 2K_3$ produced the
family. All counterexamples found have odd order $n=2s+1$ and diameter $2$ — "wide and shallow" —
which is plausibly why sampling/testing missed them.

Companion families confirm the construction is specific: $K_1 \vee tK_s$ satisfied the
inequality in every case checked with $t\ge3$ (suggesting *two* cliques is essential), and $K_n-me$ gives
$\frac{n}{n-1} > B(n)$ for all $m\ge2$.

---

## 4. The Lean proof

```bash
cd lean
lake exe cache get Mathlib.Analysis.Matrix.Spectrum Mathlib.Combinatorics.SimpleGraph.Metric Mathlib.Tactic
lake build
```

This needs [elan](https://github.com/leanprover/elan); the Lean and mathlib versions are pinned
(v4.37.1). The build prints the axioms behind each main theorem, which should be only Lean's
standard three: `propext`, `Classical.choice` and `Quot.sound`.

Nothing about the graphs is assumed. In [`Basic.lean`](lean/JiaSong/Basic.lean) the distance matrix
comes from `SimpleGraph.dist`, `remoteness` is the largest average distance, and `secondEig` is the
second entry of the decreasingly sorted spectrum of that matrix.

| Theorem | Statement |
|---|---|
| `not_jiaSongInequality` | The inequality is false (witness: the bowtie). |
| `not_jiaSongConjecture` | The conjecture with its equality clause is false. |
| `cone_counterexample` | For every $s \ge 2$, $K_1 \vee 2K_s$ meets the hypotheses and violates the inequality. |
| `remoteness_cone`, `secondEig_cone` | The formulas for $\rho(G_s)$ and $\partial_2(G_s)$. |
| `coneValue_lt`, `tendsto_coneValue`, `tendsto_bound` | $\rho+\partial_2 < 5/6$ on the family; the limits $5/6$ and $1$. |
| `value_KnMinusE` | $K_n - e$ attains $B(n)$ for every $n \ge 4$. |
| `value_matchingDeleted`, `value_KnMinus2E` | $\rho+\partial_2 = n/(n-1)$ for $K_n - me$, $m \ge 2$. |
| `bound_lt_KnMinus2E` | $K_n - 2e$ is strictly above $B(n)$. |

Not formalized: the exhaustive sweep in §3 and the remark there about $K_1 \vee tK_s$, $t \ge 3$.

---

## 5. Repository contents

| File | What it is |
|------|------------|
| [`README.md`](README.md) | This file. |
| [`disproof.md`](disproof.md) | Full write-up: theorems, proofs, equality-case correction, sweep table, references. |
| [`original-conjecture.pdf`](original-conjecture.pdf) | The original Jia–Song paper (J. Inequal. Appl. 2018:69). |
| [`lean/`](lean/) | The Lean 4 / mathlib formalization. |

The survey (arXiv:2310.12777) is not included.

---

## 6. Before you publish

1. **Re-check "open."** Search Google Scholar for citations of Jia–Song 2018 and of
   arXiv:2310.12777 in 2025–2026; confirm no one has already published this family or a
   correction. This project twice found a result was settled weeks before — don't skip it.
2. **Independently verify** the bowtie: build $D$ in Mathematica/Sage/your CAS of choice,
   confirm $\partial_2 = (5-\sqrt{41})/2$, and the strict inequality. Ten minutes; do not take
   one tool's word for it.
3. **Email the authors** (Jia; Song; and Aouchiche, `mustapha.aouchiche@polymtl.ca`): a short,
   plain note — "here is a graph that appears to violate Conjecture 1, with exact values; am I
   reading the statement correctly?" The equality-case discrepancy (§2a) makes "am I reading
   it right" a genuine question worth asking, not just courtesy.
4. **Then** write it up (a 3–5 page note: counterexample, family, closed form, equality-case
   correction) for arXiv (math.CO) and a journal such as *Discrete Applied Mathematics* or the
   original venue. A tweet, if you want one, goes *after* steps 1–3, not before.

## 7. Reproducibility of the non-Lean computations

- Enumeration: `nauty` (`geng -c n`).
- Distances: BFS, integer arithmetic. Screening spectra: `numpy.linalg.eigvalsh`.
- Reported values: exact radicals in `sympy`. The violations are proved in Lean; the claim that there
  are no others for $n \le 8$ rests on the floating-point sweep.
