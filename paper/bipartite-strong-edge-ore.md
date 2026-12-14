# Strong Edge Coloring of Side-Degree-Bounded Bipartite Graphs with Restricted Ore-Degree

**Author:** Lucas Daniel Flowers (Purdue University, West Lafayette, Indiana, USA; `flower58@purdue.edu`)  
**Date:** December 13, 2026  
**2020 Mathematics Subject Classification:** Primary 05C15; Secondary 05C70, 05C35, 68V20  
**Keywords:** strong edge coloring, strong chromatic index, bipartite graphs, Ore-degree, structural graph theory, Lean 4, formal verification

## Abstract

In a strong edge coloring of a graph G, distinct edges that share an endpoint or are joined by a third edge receive distinct colors, so each color class is an induced matching. Writing θ(G) = max_{uv ∈ E(G)}(d_G(u) + d_G(v)) for the Ore-degree, Adnan and Wang (`arXiv:2612.15484`, 2026) conjectured that every finite simple bipartite graph G satisfies χ'_s(G) ≤ ⌊θ(G)² / 4⌋. Tseng (`doi:10.5281/zenodo.25090395`, 2026) proved this bound when one part has maximum degree at most 2 or has maximum degree 3 with θ(G) ≥ 9, leaving min(Δ_A, Δ_B) = 3 with θ(G) ∈ {7, 8} open as Question 1(1). We resolve both open values θ(G) ∈ {7, 8} and formalize four theorems in Lean 4 (`v4.36.0`, Mathlib `v4.36.0`) without external graph-coloring assumptions: (1) Conjecture 1.1 for all bipartite graphs with min(Δ_A, Δ_B) ≤ 2 via a 1-swap B-singular decomposition; (2) Conjecture 1.1 for min(Δ_A, Δ_B) ≤ 3 across all θ(G) ∉ {5, 9, 10, 11} (including θ(G) ∈ {6, 7, 8} and θ(G) ≥ 12); (3) an unconditional core reduction for general bipartite graphs with θ(G) ≤ 7 to induced subgraphs satisfying 2 ≤ d_H(w) ≤ 4 for all w, complemented by a 36-vertex girth-6 obstruction; and (4) attainment of ⌊θ² / 4⌋ on K_{⌊θ/2⌋, ⌈θ/2⌉} for all θ ≥ 2.

## 1. Introduction

For a finite simple undirected graph G = (V, E), two distinct edges e₁, e₂ ∈ E conflict if they share an endpoint or if an edge of G joins an endpoint of e₁ to an endpoint of e₂. A strong k-edge-coloring assigns colors in {0, …, k − 1} to E so conflicting edges receive distinct colors; equivalently, each color class is an induced matching and the coloring properly vertex-colors L(G)². The least such k is the strong chromatic index χ'_s(G), which models the shortest two-hop interference-free link schedule in wireless networks (Barrett et al., 2006).

For bipartite graphs with parts (A, B) and partwise maximum degrees (Δ_A, Δ_B), Faudree, Gyárfás, Schelp, and Tuza (*Discrete Math.* 78 (1989), 83–87) conjectured χ'_s(G) ≤ Δ(G)², and Brualdi and Quinn Massey (*Discrete Math.* 122 (1993), 51–58) conjectured χ'_s(G) ≤ Δ_A Δ_B, proved for min(Δ_A, Δ_B) ≤ 2 by Nakprasit (*Discrete Math.* 308 (2008), 3726–3728) and for min(Δ_A, Δ_B) = 3 by Huang, Yu, and Zhou (*Discrete Math.* 340 (2017), no. 5, 1143–1149; `arXiv:1806.07017v1`), following the 4Δ_B bound of Bensmail, Lagoutte, and Valicov (*Discrete Math.* 339 (2016), no. 1, 391–398).

Eshal Adnan and Runze Wang (`arXiv:2612.15484v1`, December 9, 2026, Conjecture 1.1) conjectured the Ore-degree bound χ'_s(G) ≤ ⌊θ(G)² / 4⌋ for every bipartite graph G, proving it fractionally, asymptotically within O(θ^{7/4} √(log θ)) (adapting Luo, Yu, and Zhou, `arXiv:2611.10883`), for S_{1,1,3}-free bipartite graphs, and for θ(G) ≤ 6 via Wu and Lin (*Discrete Math.* 308 (2008), 6254–6261) and Nakprasit and Nakprasit (*Ars Combin.* 118 (2015), 373–380). I-Wei Tseng (`doi:10.5281/zenodo.25090395`, December 11, 2026) proved Conjecture 1.1 for min(Δ_A, Δ_B) ≤ 2 (all θ) and min(Δ_A, Δ_B) = 3 with θ(G) ≥ 9, and posed min(Δ_A, Δ_B) = 3 with θ(G) ∈ {7, 8} as Open Question 1(1) (Remark 1). We prove and formalize in Lean 4:

- **Theorem 1.1 (`BipartiteStrongEdge.adnan_wang_of_min_part_maxDegree_le_two`):** Every finite simple bipartite graph G admitting a bipartition (A, B) with Δ_A(G) ≤ 2 admits a strong edge coloring with ⌊θ(G)² / 4⌋ colors.
- **Theorem 1.2 (`BipartiteStrongEdge.adnan_wang_of_min_part_maxDegree_le_three_main`):** Every finite simple bipartite graph G admitting a bipartition (A, B) with Δ_A(G) ≤ 3 and θ(G) ∉ {5, 9, 10, 11} admits a strong edge coloring with ⌊θ(G)² / 4⌋ colors, resolving Tseng's Question 1(1) at both θ(G) = 7 and θ(G) = 8.
- **Theorem 1.3 (`BipartiteStrongEdge.strong_colorable_12_of_oreDegree_le_seven_core`):** If every finite simple bipartite graph H with θ(H) ≤ 7 and 2 ≤ d_H(w) ≤ 4 for all w ∈ V(H) is strongly 12-edge-colorable, then every finite simple bipartite graph G with θ(G) ≤ 7 is strongly 12-edge-colorable.
- **Theorem 1.4 (`BipartiteStrongEdge.exists_bipartite_sharpness`):** For every integer θ ≥ 2, there exists a finite simple bipartite graph G_θ on `Fin θ` (isomorphic to K_{⌊θ/2⌋, ⌈θ/2⌉}) with `HasSideBoundedBipartition G_θ (θ / 2)` and `oreDegree G_θ = θ` admitting no strong k-edge-coloring for any k < ⌊θ² / 4⌋.

Combining Theorem 1.2 at θ(G) ∈ {7, 8} with the published proofs of Wu and Lin (θ = 5) and Tseng / Huang–Yu–Zhou (θ ∈ {9, 10, 11}) completes min(Δ_A, Δ_B) ≤ 3 across all Ore-degrees mathematically, while keeping the Lean 4 development free of unproved literature axioms.

## 2. Definitions, Conflict Bounds, and Edge Reductions

In `Challenge.lean` (namespace `BipartiteStrongEdge`), the formal definitions use explicit typeclass binders without `[DecidableEq V]`:

```lean
def EdgesConflict {V : Type*} (G : SimpleGraph V) (e₁ e₂ : Sym2 V) : Prop :=
  e₁ ≠ e₂ ∧ ∃ u ∈ e₁, ∃ v ∈ e₂, u = v ∨ G.Adj u v

def IsStrongEdgeColoring {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (c : G.edgeFinset → Fin k) : Prop :=
  ∀ e₁ e₂ : G.edgeFinset, EdgesConflict G e₁.1 e₂.1 → c e₁ ≠ c e₂

def oreDegree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  G.edgeFinset.sup (fun e => Sym2.lift ⟨fun u v => G.degree u + G.degree v,
    fun u v => Nat.add_comm (G.degree u) (G.degree v)⟩ e)

def HasSideBoundedBipartition {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℕ) : Prop :=
  ∃ A B : Finset V, Disjoint A B ∧ (∀ v : V, v ∈ A ∨ v ∈ B) ∧
    (∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) ∧
    (∀ a ∈ A, G.degree a ≤ p)
```

Natural-number division `(oreDegree G) ^ 2 / 4` coincides with ⌊θ(G)² / 4⌋ = ⌊θ(G)/2⌋ · ⌈θ(G)/2⌉ for all θ(G) ∈ ℕ. When E(G) = ∅, `oreDegree G = 0` and `G.edgeFinset → Fin 0` is inhabited; no graph has θ(G) = 1; and θ(G) ∈ {2, 3, 4} give K ∈ {1, 2, 4} where greedy coloring succeeds.

- **Lemma 2.1 (Bipartite conflict bound, Tseng 2026 Lemma 1):** For xb ∈ E(G) (x ∈ A, b ∈ B), an edge e ≠ xb conflicts with xb iff e meets N_G(x) ∪ N_G(b), giving cf_G(xb) = ∑_{y ∈ N_G(b)} d_G(y) + ∑_{c ∈ N_G(x) ∖ {b}} (d_G(c) − |N_G(c) ∩ N_G(b)|) − 1.
- **Lemma 2.2 (Leaf and degree-two reductions, Tseng 2026 Lemmas 2–3):** (i) For θ(G) ≤ θ₀ (θ₀ ≥ 2) and K = ⌊θ₀² / 4⌋, any edge at a degree-1 vertex has cf_G(uv) ≤ (d_G(u) − 1)(θ₀ − d_G(u)) ≤ ⌊(θ₀ − 1)² / 4⌋ < K, so a fewest-edge counterexample H has 2 ≤ d_H(w) ≤ θ₀ − 2 on non-isolated vertices. (ii) When d_H(x) = 2 with N_H(x) = {b, b'}, cf_H(xb) = ∑_{y ∈ N_H(b)} d_H(y) + d_H(b') − |N_H(b) ∩ N_H(b')| − 1; for θ₀ ≥ 9, any b of degree θ₀ − 2 has cf_H(xb) ≤ 3θ₀ − 8 ≤ K − 1, leaving Δ_B(H) ≤ θ₀ − 3.

## 3. B-Singular Decompositions for Δ_A ≤ 2 and Δ_A ≤ 3

A map φ : E(G) → {0, …, q − 1} is B-singular if each bucket G_i = (V, φ⁻¹(i)) satisfies d_{G_i}(b) ≤ 1 for all b ∈ B (obtained directly from d_G(b) ≤ q without König's theorem).

- **Lemma 3.1 (1-Swap 2q theorem, `StrongEdge/Nakprasit2Delta.lean`):** When Δ_A(G) ≤ 2 and Δ_B(G) ≤ q (q ≥ 1), choose φ maximizing duplex vertices A₁(φ) = {a ∈ A : d_G(a) = 2 and both edges at a share one φ-label}. If e = ab ∈ E(G_i) is single (a ∉ A₁(φ)), no a* ∈ N_G(b) ∖ {a} has an edge in G_i (else φ(a*b) = k ≠ i forces a* ∉ A₁(φ), and swapping φ(ab) ↔ φ(a*b) adds a* to A₁(φ')). Duplex pairs in G_i take {(i, 0), (i, 1)} without mutual conflict, and single edges in G_i are pairwise conflict-free in G while seeing at most 1 duplex edge at their other B-endpoint, yielding χ'_s(G) ≤ 2q (bypassing Eulerian trails, which remain unproved in Mathlib `v4.36.0`). Combining Lemma 2.2(i) with 2(θ₀ − 2) ≤ ⌊θ₀² / 4⌋ for θ₀ ≥ 4 proves Theorem 1.1.
- **Lemma 3.2 & Lemma 3.3 (Cycle-free 4q and q ≤ 5 3q bounds, `StrongEdge/BSingular3Delta.lean`):** Pad each a ∈ A to degree 3 in G' on (A, B') with Δ_{B'}(G') ≤ q, and maximize (|A₁(φ)|, |A₂(φ)|, −|𝒞(φ)|) lexicographically following Huang, Yu, and Zhou (2017), where H_i is induced on endpoints of lonely edges of G_i and 𝒞(φ) counts cycles of length 2k with k ≥ 3 odd.
  - Each component of H_i has at most one cycle C = b₀ a₀ … b_{k−1} a_{k−1} b₀ alternating lonely/non-lonely, with third neighbors b'_t ∉ V(H_i) carrying only triplex edges in G_i.
  - **4q for all q ≥ 1 (adapting Bensmail–Lagoutte–Valicov 2016):** Coloring triplex → paired → dispersed → cycle lonely → outward BFS tree lonely in {0, 1, 2, 3} sees at most 3 colored conflicts at every step, giving χ'_s(G) ≤ 4q and closing all θ₀ ≥ 12 via 4(θ₀ − 3) ≤ ⌊θ₀² / 4⌋.
  - **3q for 1 ≤ q ≤ 5:** Even-k cycles are 2-choosable from lists L_t ⊆ {0, 1, 2} of size ≥ 2. Each odd-k cycle C has b'_t ≠ b'_{t+1} (Lemma 3.2(v)), hence |{b'_0, …, b'_{k−1}}| ≥ 3; if two lie in one star v ∈ A₁^{(i)}, their distinct star colors break monochromaticity, and otherwise a 3-subset E'_C ⊆ A₁^{(i)} records C's stars. By cross-cycle star separation, each v ∈ A₁^{(i)} participates via one neighbor x_v of residual degree ≤ q − 1 ≤ 4, so the 3-uniform multihypergraph ℋ'_i has max degree D ≤ 4. Finite Hall matching (`Mathlib.Combinatorics.Hall.Finite`) selects an omitted star om(j) ∈ E'_j on each 3-edge so every star has residual pair-degree ≤ 3, inducing a simple pair-graph H with Δ(H) ≤ 3; Brooks' theorem at Δ ≤ 3 (`three_color_of_deg_le_three_no_k4`, via reverse-BFS, ≤ 2-edge-cut cyclic Z/3Z shifts, and smallest-2-cut non-clique cherries) 3-colors all non-K₄ components of H, and inductive K₄-component peeling via 9|U| > 8|U| double-counting (`pairDeg_sum_le_of_om_closed`) colors all remaining K₄ components so every E'_j is bichromatic.

## 4. Star-with-Leaves and Clopen Reductions at θ ∈ {6, 7, 8}

- **Lemma 4.1 (Degree-5 star-with-leaves reduction at θ ≤ 7, `StrongEdge/StarLeavesT1.lean`):** If θ(H) ≤ 7, d_H(w) ≥ 2, cf_H(e) ≥ 12, and d_H(b) = 5 with N_H(b) = {x₁, …, x₅} (d_H(x_i) = 2, N_H(x_i) = {b, b'_i}), then 12 ≤ cf_H(x_i b) = 9 + r_i forces r_i := d_H(b'_i) − m_i ≥ 3, giving profiles (d_i, m_i, r_i) ∈ {(4, 1, 3), (5, 1, 4), (5, 2, 3)}, |S_i| = r_i ∈ {3, 4}, and |M_i| ≥ 6 (for m_i = 2) or |M_i| ≥ r_i ∈ {3, 4} (for m_i = 1) on H'' = H − ({b} ∪ N_H(b)). Across multiplicities [2, 2, 1], [2, 1, 1, 1], and [1, 1, 1, 1, 1], greedy overlap chooses c(f_i) ∈ M_i with |C_f| ≤ 4 (and |C_f| ≤ 3 via ⌈20 / 8⌉ = 3 pigeonhole when S₁ = … = S₅ = S* of size 4), ensuring a Hall SDR for e₁, …, e₅ in {0, …, 11} ∖ (C_f ∪ S_i). Strong induction yields Theorem 1.3 and Δ_B ≤ 4 (3 · 4 = 12) at θ = 7.
- **Lemma 4.2 (Degree-4 reduction at θ = 6; `HasSideBoundedBipartition G 3` specialization in `StrongEdge/StarLeavesT1.lean`):** At K = 9, deleting {b} ∪ N_H(b) for d_H(b) = 4 handles [2, 2], [2, 1, 1], and [1, 1, 1, 1] (since four 3-subsets of a 6-color complement admit a 2-color transversal, |C_f| ≤ 2), leaving Δ ≤ 3 where 3 · 3 = 9.
- **Lemma 4.3 (Clopen B₆ closure at θ = 8, `StrongEdge/ConnectednessT2.lean`):** In a connected counterexample H with Δ_A ≤ 3, θ(H) ≤ 8, d_H(w) ≥ 2, and cf_H(e) ≥ 16, any b ∈ B₆ = {b ∈ B : d_H(b) = 6} and x ∈ N_H(b) (d_H(x) = 2, N_H(x) = {b, b'}) satisfy 16 ≤ cf_H(xb) ≤ 10 + d_H(b'), forcing b' ∈ B₆. Thus B₆ ∪ N_H(B₆) is clopen, giving V(H) = B₆ ∪ N_H(B₆), Δ_A(H) = 2, and χ'_s(H) ≤ 2 · 6 = 12 ≤ 16; when B₆ = ∅, Δ_B(H) ≤ 5 gives 3 · 5 = 15 < 16.

| θ(G) | Target K | Effective Δ_B | Proof route and status |
|---:|---:|---|---|
| 0, 2, 3, 4 | 0, 1, 2, 4 | ≤ θ − 1 | Greedy / degenerate cases (`Foundations.lean`) |
| 6 | 9 | ≤ 3 (Lemma 4.2) | 4-leaf star peel + 3q (3 · 3 = 9, `StarLeavesT1.lean`) |
| 7 | 12 | ≤ 4 (Lemma 4.1) | 5-leaf star peel + 3q (3 · 4 = 12, settles Tseng Q1(1)) |
| 8 | 16 | ≤ 5 (or Δ_A = 2 at q = 6) | Clopen B₆ closure + 3q (3 · 5 = 15, settles Tseng Q1(1)) |
| ≥ 12 | ⌊θ² / 4⌋ | ≤ θ − 3 (Lemma 2.2(ii)) | Cycle-free 4q (4(θ − 3) ≤ K, `BSingular3Delta.lean`) |
| 5; 9, 10, 11 | 6; 20, 25, 30 | ≤ 3; ≤ 6, 8, 9 | Proved in Wu–Lin (2008) & Tseng (2026) / HYZ (2017); outside `hth` |

## 5. Attainment of the Bound and Structural Obstructions

- **Complete bipartite attainment (Theorem 1.4):** Partitioning `Fin θ` (θ ≥ 2) into B = {i : i < ⌊θ/2⌋} and A = {i : ⌊θ/2⌋ ≤ i} yields G_θ ≅ K_{⌊θ/2⌋, ⌈θ/2⌉} with d_{G_θ}(a) = ⌊θ/2⌋, `oreDegree G_θ = θ`, |E(G_θ)| = ⌊θ² / 4⌋, and pairwise conflicting edges (`L(G_θ)²` is a clique).
- **Proposition 5.1 (36-vertex girth-6 obstruction G_oct at θ = 7):** Bridging two copies (A₁, B₁) and (B₂, A₂) of the subdivided octahedron Subdiv(K_{2,2,2}) (|A₁| = |B₂| = 6 of degree 4; |B₁| = |A₂| = 12 midpoints) via a 12-edge bijection B₁ ↔ A₂ gives a connected bipartite graph on 18 + 18 = 36 vertices and 60 edges of girth 6 with 3 ≤ d(w) ≤ 4, Δ_A = Δ_B = 4, θ(G_oct) = 7 (K = 12), and cf(e) = 16 > 12 on every block edge ((4 + 4 + 3) + 3(3 − 1) − 1 = 16) and every bridge edge ((4 + 4 + 3) + 2(4 − 1) − 1 = 16).
- **Part-size remark (`adnan_wang_of_min_part_card_le_three`):** When |A| ≤ 3, either Δ_B ≤ 2 (Theorem 1.1) or some b ∈ B has d(b) = 3 = |A|, forcing |E(G)| ≤ 3(θ − 3) ≤ ⌊θ² / 4⌋.

| Graph G | (`|A|`, `|B|`) | `|E|` | `(Δ_A, Δ_B)` | θ(G) | K | Key verified property |
|---|---|---:|---|---:|---:|---|
| K_{2,3} | (3, 2) | 6 | (2, 3) | 5 | 6 | L(G)² = K₆, χ'_s = 6 (attains Theorem 1.1) |
| K_{3,4} | (4, 3) | 12 | (3, 4) | 7 | 12 | L(G)² = K₁₂, χ'_s = 12 (attains Theorems 1.2, 1.4) |
| K_{4,4} | (4, 4) | 16 | (4, 4) | 8 | 16 | L(G)² = K₁₆, χ'_s = 16 (attains Theorem 1.4) |
| Subdiv(K₆) | (15, 6) | 30 | (2, 5) | 7 | 12 | min_e cf(e) = 13 > 12; 12-colored via Lemma 4.1 |
| Subdiv(K₇) | (21, 7) | 42 | (2, 6) | 8 | 16 | cf(e) = 16 for all e; 12-colored via Lemma 4.3 |
| G_oct | (18, 18) | 60 | (4, 4) | 7 | 12 | Girth 6, d ∈ {3, 4}, cf(e) = 16 > 12 for all e |
| C₈[2] | (8, 8) | 32 | (4, 4) | 8 | 16 | 4-regular, S_{1,2,2}-free, 19-regular L(G)² |

## 6. Lean 4 Formalization and Computational Reproducibility

Built on `leanprover/lean4:v4.36.0` and Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), `comparator.json` selects all four `BipartiteStrongEdge.*` theorems in `Solution.lean` (`adnan_wang_of_min_part_maxDegree_le_two`, `adnan_wang_of_min_part_maxDegree_le_three_main`, `strong_colorable_12_of_oreDegree_le_seven_core`, `exists_bipartite_sharpness`) using only `{propext, Classical.choice, Quot.sound}` with zero `sorry` and zero `native_decide`. Seven supporting modules `StrongEdge/{Defs, Foundations, Nakprasit2Delta, BSingular3Delta, StarLeavesT1, ConnectednessT2, SharpnessAndCompanions}.lean` and `Audit.lean` supply the shared definitions (`Defs.lean`), conflict and degree-two reductions (`Foundations.lean`), `1`-swap `(2, q)` coloring (`Nakprasit2Delta.lean`), relation-padded `4q` and Hall pair-graph + Brooks/K₄-peeling `3q` colorings (`BSingular3Delta.lean`), `θ ≤ 7` core and side-bounded `θ ≤ 6` star reductions (`StarLeavesT1.lean`), clopen and bridge-recoloring `θ ≤ 8` closure (`ConnectednessT2.lean`), completeness, part-size, and induced-matching equivalence proofs (`SharpnessAndCompanions.lean`), and transitive `#print axioms` checks (`Audit.lean`).

`verify/verify_strong_edge_ore.py --selfcheck` (`verify/expected_output.json`, seed `20261213`) independently checks: `15` K_{⌊θ/2⌋, ⌈θ/2⌉} clique cases (`2 ≤ θ ≤ 16`, `0` failures); `10,172` (2, q) instances (`6,026` exhaustive labeled on a + b ≤ 7, `2,646` row-sorted on a + b = 8, `1,500` random, `6,382` swaps, `0` violations); `15,000` θ = 7 star-extension trials, Subdiv(K₆) end-to-end 12-coloring, `160,000` exhaustive equal-S* 4-tuples and `10,000` random trials at θ = 6 (`0` failures); Subdiv(K₇) and `1,172` connected θ = 8 instances (`0` unreduced with Δ_A > 2); `300` D ≤ 4 hypergraph trials, `305` (3, q) instances (q ≤ 5), and `200` 4q instances (θ ≥ 12, `0` violations); and exact invariants of G_oct and C₈[2].

## 7. Related Work, Open Problems, and Disclosures

For chordal bipartite graphs (Cameron–Sritharan–Tang 2003; Chang 2004) and P₆-free bipartite graphs (L(G)² P₄-free, Seinsche 1974), perfection of L(G)² equates χ'_s(G) = ω(L(G)²) ≤ χ'_{s,f}(G) ≤ ⌊θ(G)² / 4⌋ via Adnan–Wang Theorem 1.2. Recent December 2026 works treat dense/block Brualdi–Quinn bounds (Luo–Yu–Zhou `arXiv:2611.10883`, Hao–Yang–Yu `arXiv:2606.23824`, Lu–Feng `arXiv:2612.09046`, Wu–Peng `doi:10.5281/zenodo.25135120`) and general-graph Ore-degree bounds (Hu–Kong–Xue `arXiv:2611.25381`, Wang *J. Comb. Optim.* 51 (2026) and `arXiv:2602.03862`). As of December 13, 2026, Palomar, `formal-conjectures`, `open-math-agents`, GitHub, GitLab, Zenodo, DataCite, and arXiv contain zero Lean 4 formalizations of `arXiv:2612.15484` and zero prior resolutions of Tseng's Question 1(1); coverage across private, unindexed, or concurrent work is undetermined, and no priority claim is made. Open problems include formalizing θ ∈ {5, 9, 10, 11} in Lean 4, closing `h_core` on 2 ≤ d_H(w) ≤ 4 cores at θ = 7, and settling S_{1,2,2}-free bipartite graphs and min(Δ_A, Δ_B) = 4.

Google Antigravity (`gemini-4-carbon`, Google DeepMind, via T3 Code) assisted with structural exploration, proof construction, verification scripts, Lean 4 formalization, and manuscript drafting, and Google DeepMind `gemini-4-neon` performed independent prior-art and pre-submission editorial verification under the direction of Lucas Daniel Flowers, who takes full responsibility as sole human author. Code and formalization: `https://github.com/lflowers01/bipartite-strong-edge-ore`.
