# Lean 4 Proofs of Side-Degree-Bounded Cases of the Adnan-Wang Strong Edge Coloring Conjecture

[![Palomar Mechanical Preflight](https://github.com/lflowers01/bipartite-strong-edge-ore/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/lflowers01/bipartite-strong-edge-ore/actions/workflows/palomar-preflight.yml)

**Author & Maintainer:** Lucas Daniel Flowers (Purdue University, `lflowers01`)  
**AI Co-Investigator & Formalization System:** AI assistance (not co-authorship) from Google Antigravity (`gemini-4-carbon`, Google DeepMind, via T3 Code; independent prior-art and editorial verification by `gemini-4-neon`)  
**Paper (PDF):** [`paper/bipartite-strong-edge-ore.pdf`](paper/bipartite-strong-edge-ore.pdf) ([LaTeX source](paper/bipartite-strong-edge-ore.tex))  
**Toolchain:** Lean `v4.36.0` · Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) · Zero `sorry` and zero `native_decide` in `Solution.lean` and `StrongEdge/*.lean`  

---

## At a Glance (Plain-English Summary)

- **Background & status:** In a finite simple undirected graph `G`, two distinct edges conflict if they share an endpoint or if a third edge joins an endpoint of one to an endpoint of the other; a strong edge coloring gives conflicting edges distinct colors so each color class is an induced matching. Writing `θ(G) := max_{uv ∈ E(G)} (d_G(u) + d_G(v))` for the Ore-degree (`0` if `E(G) = ∅`), Eshal Adnan and Runze Wang ([`arXiv:2612.15484v1`](https://arxiv.org/abs/2612.15484v1), December 9, 2026, Conjecture 1.1) conjectured that every finite simple bipartite graph `G` admits a strong edge coloring with at most `⌊θ(G)² / 4⌋` colors, proving the bound fractionally, asymptotically, for `S_{1,1,3}`-free bipartite graphs, and for `θ(G) ≤ 6`. On December 11, 2026, I-Wei Tseng ([`doi:10.5281/zenodo.25090395`](https://doi.org/10.5281/zenodo.25090395)) proved Conjecture 1.1 whenever one part has maximum degree at most `2` (across all `θ`) or has maximum degree `3` with `θ(G) ≥ 9`, and posed `min(Δ_A, Δ_B) = 3` with `θ(G) ∈ {7, 8}` as Open Question 1(1) (Remark 1; coverage across private, unindexed, or concurrent work is undetermined).
- **Contribution of this repository:** **Lucas Daniel Flowers** (with AI assistance from **Google Antigravity**, `gemini-4-carbon`, Google DeepMind) proves and formalizes in **Lean 4** (`v4.36.0`, Mathlib `v4.36.0`) without external graph-coloring assumptions: (1) **Conjecture 1.1 for `min(Δ_A, Δ_B) ≤ 2` across all Ore-degrees** (`adnan_wang_of_min_part_maxDegree_le_two`), via a self-contained `1`-swap `B`-singular decomposition bypassing Eulerian trails and König line coloring; (2) **Resolution of Tseng's Question 1(1) (`θ ∈ {7, 8}`) and `min(Δ_A, Δ_B) ≤ 3` across all `θ ∉ {5, 9, 10, 11}`** (`adnan_wang_of_min_part_maxDegree_le_three_main`, covering `{0, 1, 2, 3, 4, 6, 7, 8} ∪ [12, ∞)`); (3) **Unconditional star-with-leaves core reduction for general bipartite graphs at `θ(G) ≤ 7`** (`strong_colorable_12_of_oreDegree_le_seven_core`), eliminating all vertices of degree `< 2` or `> 4` and reducing `12`-colorability to induced bipartite cores satisfying `2 ≤ d_H(w) ≤ 4`; and (4) **Attainment of `⌊θ² / 4⌋` for every `θ ≥ 2`** (`exists_bipartite_sharpness`) via balanced complete bipartite graphs `K_{⌊θ/2⌋, ⌈θ/2⌉}` on `Fin θ`. General bipartite `θ(G) = 7` on mixed `(4, 3) + (3, 4)` cores remains open.
- **What is formally verified vs. companion results:** [`comparator.json`](comparator.json) selects all four `BipartiteStrongEdge.*` theorems in [`Challenge.lean`](Challenge.lean) against [`Solution.lean`](Solution.lean) for [`leanprover/comparator`](https://github.com/leanprover/comparator), using only Lean's three foundational axioms (`propext`, `Classical.choice`, `Quot.sound`). Seven internal modules under `StrongEdge/` (`Defs`, `Foundations`, `Nakprasit2Delta`, `BSingular3Delta`, `StarLeavesT1`, `ConnectednessT2`, `SharpnessAndCompanions`) also formalize the `θ ≤ 6` side-bounded `4`-leaf star reduction (`strong_colorable_9_of_side_three_and_oreDegree_le_six`, closing `θ(G) ≤ 6` under `HasSideBoundedBipartition G 3` without assuming Nakprasit–Nakprasit 2015), the clopen and bridge-recoloring `B₆` closure at `θ ≤ 8` (`hasSideBounded_two_of_connected_degree_six_closed`, `strong_colorable_16_of_side_three_and_oreDegree_le_eight`), cycle-free `4q` and `q ≤ 5` `3q` `B`-singular colorings, and the part-size bound `min(|A|, |B|) ≤ 3` (`adnan_wang_of_min_part_card_le_three`). Independently, [`verify/verify_strong_edge_ore.py`](verify/verify_strong_edge_ore.py) checks constructive coloring algorithms and finite obstruction invariants ([`verify/expected_output.json`](verify/expected_output.json)), including the `36`-vertex, `60`-edge girth-`6` core `G_oct` in [`paper/bipartite-strong-edge-ore.pdf`](paper/bipartite-strong-edge-ore.pdf).

---

## Mathematical Statement and Scope of Evidence

For a finite simple undirected graph `G = (V, E)`, [`Challenge.lean`](Challenge.lean) defines edge conflict, strong `k`-edge-coloring, Ore-degree, and side-bounded bipartitions inside namespace `BipartiteStrongEdge`:

> `EdgesConflict G e₁ e₂ := e₁ ≠ e₂ ∧ ∃ u ∈ e₁, ∃ v ∈ e₂, u = v ∨ G.Adj u v`  
> `IsStrongEdgeColoring G k c := ∀ e₁ e₂ : G.edgeFinset, EdgesConflict G e₁.1 e₂.1 → c e₁ ≠ c e₂`  
> `oreDegree G := G.edgeFinset.sup (fun e => Sym2.lift ⟨fun u v => G.degree u + G.degree v, …⟩ e)`

**Conjecture 1.1** of Eshal Adnan and Runze Wang ([`arXiv:2612.15484v1`](https://arxiv.org/abs/2612.15484v1), Section 1) asserts that for every finite simple bipartite graph `G`:

> `∃ c : G.edgeFinset → Fin ((oreDegree G) ^ 2 / 4), IsStrongEdgeColoring G ((oreDegree G) ^ 2 / 4) c`

where:
- `G : SimpleGraph V` is a finite loopless undirected simple graph;
- `oreDegree G` equals `max_{uv ∈ E(G)} (d_G(u) + d_G(v))` when `E(G)` is nonempty and `0` when `E(G) = ∅`;
- `(oreDegree G) ^ 2 / 4` in `ℕ` equals `⌊θ(G)² / 4⌋ = ⌊θ(G)/2⌋ · ⌈θ(G)/2⌉`;
- `HasSideBoundedBipartition G p` asserts a partition `(A, B)` of `V` into independent sets with `G.degree a ≤ p` for all `a ∈ A` (equivalent by symmetry of `(A, B)` to `min(Δ_A, Δ_B) ≤ p`).

### 1. Theorems Audited by `leanprover/comparator` (`Challenge.lean` / `Solution.lean`)

1. `BipartiteStrongEdge.adnan_wang_of_min_part_maxDegree_le_two` — Every finite simple graph `G` satisfying `HasSideBoundedBipartition G 2` admits a strong edge coloring with `(oreDegree G) ^ 2 / 4` colors (self-contained proof of Tseng 2026, Theorem 1).
2. `BipartiteStrongEdge.adnan_wang_of_min_part_maxDegree_le_three_main` — Every finite simple graph `G` satisfying `HasSideBoundedBipartition G 3` and `oreDegree G ≠ 5 ∧ oreDegree G ∉ ({9, 10, 11} : Finset ℕ)` admits a strong edge coloring with `(oreDegree G) ^ 2 / 4` colors, resolving both open values `θ(G) ∈ {7, 8}` of Tseng (2026), Question 1(1) and Remark 1.
3. `BipartiteStrongEdge.strong_colorable_12_of_oreDegree_le_seven_core` — Every finite simple bipartite graph `G` with `oreDegree G ≤ 7` is strongly `12`-edge-colorable provided every finite simple bipartite graph `H` with `oreDegree H ≤ 7` and `2 ≤ H.degree w ∧ H.degree w ≤ 4` for all `w` is strongly `12`-edge-colorable.
4. `BipartiteStrongEdge.exists_bipartite_sharpness` — Known attainment family (Adnan–Wang 2026, Equation 1.1): for every `θ ≥ 2`, there exists a bipartite graph `G` on `Fin θ` (isomorphic to `K_{⌊θ/2⌋, ⌈θ/2⌉}`) with `HasSideBoundedBipartition G (θ / 2)` and `oreDegree G = θ` admitting no strong `k`-edge-coloring for any `k < θ ^ 2 / 4`.

### 2. Companion Results Outside `comparator.json`

- **Lean, not selected:** `Defs` and `Foundations` (`StrongEdge/Defs.lean`, `StrongEdge/Foundations.lean`) — Shared `Challenge.lean`-identical definitions (`StrongEdge/Defs.lean`), conflict symmetry and subgraph monotonicity, universe-polymorphic connected-component reduction to `SimpleGraph (Fin n)` without `[DecidableEq V]` (`strong_colorable_of_connected_fin`), Tseng's bipartite conflict, leaf-reduction, and degree-two reduction lemmas (`conflictFinset_card_le`, `conflictFinset_card_lt_of_degree_eq_one`, `extend_coloring_of_degree_eq_one`, `conflictFinset_card_le_of_degree_eq_two`, `conflictFinset_card_lt_of_degree_eq_two_ge_nine`), and small/large Ore-degree closures (`strong_colorable_of_side_three_and_oreDegree_le_four`, `strong_colorable_of_side_three_and_oreDegree_ge_twelve`).
- **Lean, not selected:** `Nakprasit2Delta` and `BSingular3Delta` (`StrongEdge/Nakprasit2Delta.lean`, `StrongEdge/BSingular3Delta.lean`) — Constructive `1`-swap `(2, q)` `2q`-coloring (`strong_colorable_two_mul_of_maxDegree_le_two`), `A`-side degree-`3` relation padding (`PadR`), lexicographic `H_i` optimization, Bensmail–Lagoutte–Valicov cycle-free `4q`-coloring (`strong_colorable_four_mul_of_maxDegree_le_three`), and finite-Hall pair-graph + Brooks/K₄-peeling `3q`-coloring for `q ≤ 5` (`strong_colorable_three_mul_of_maxDegree_le_three_and_q_le_five`).
- **Lean, not selected:** `StarLeavesT1`, `ConnectednessT2`, and `SharpnessAndCompanions` (`StrongEdge/*.lean`) — Degree-`5` star-with-leaves core and side-bounded reductions at `θ ≤ 7` (`strong_colorable_12_of_oreDegree_le_seven_core_proof`, `strong_colorable_12_of_side_three_and_oreDegree_le_seven`), `4`-leaf star reduction at `θ ≤ 6` under `HasSideBoundedBipartition G 3` (`strong_colorable_9_of_side_three_and_oreDegree_le_six`; Lemma 4.2 of the paper notes the same `4`-leaf reduction closes general bipartite `θ(G) ≤ 6` at `K = 9`), clopen and bridge-recoloring `B₆` closure at `θ ≤ 8` (`hasSideBounded_two_of_connected_degree_six_closed`, `strong_colorable_16_of_side_three_and_oreDegree_le_eight`), induced-matching equivalence (`isStrongEdgeColoring_iff_inducedMatching`), and part-size bound `min(#A, #B) ≤ 3` (`adnan_wang_of_min_part_card_le_three`).
- **Computational:** [`verify/verify_strong_edge_ore.py`](verify/verify_strong_edge_ore.py) ([`verify/expected_output.json`](verify/expected_output.json)) — Standalone Python stdlib verifier checking `15` `K_{⌊θ/2⌋, ⌈θ/2⌉}` clique cases (`2 ≤ θ ≤ 16`), `10,172` `(2, q)` instances (`6,382` `1`-swaps, `0` violations), `15,000` `θ = 7` star-extension trials, `Subdiv(K₆)` end-to-end `12`-coloring, `160,000` exhaustive equal-`S*` `4`-tuples and `10,000` trials at `θ = 6`, `Subdiv(K₇)` and `1,172` connected `θ = 8` instances, `300` `D ≤ 4` hypergraphs, `305` `(3, q)` and `200` `4q` instances (`0` violations), and exact invariants of `G_oct` and `C₈[2]`.
- **Informal (paper only):** Proposition 5.1 of [`paper/bipartite-strong-edge-ore.pdf`](paper/bipartite-strong-edge-ore.pdf) constructs the `36`-vertex, `60`-edge girth-`6` bipartite core `G_oct` (`3 ≤ d ≤ 4`, `Δ_A = Δ_B = 4`, `θ = 7`, `cf(e) = 16 > 12` for all `60` edges), together with perfection-based corollaries for chordal bipartite and `P₆`-free bipartite graphs (Section 8).

---

## Prior Work and Provenance

- **Eshal Adnan & Runze Wang (2026) and I-Wei Tseng (2026):** Adnan and Wang ([`arXiv:2612.15484v1`](https://arxiv.org/abs/2612.15484v1), December 9, 2026) formulated Conjecture 1.1, noted Equation (1.1) on `K_{⌊θ/2⌋, ⌈θ/2⌉}` and small cases `θ ≤ 6` via Jianzhuan Wu and Wensong Lin (*Discrete Math.* 308(24), 6254–6261, 2008) and K. Nakprasit and K. Nakprasit (*Ars Combin.* 118, 373–380, 2015), and proved fractional, asymptotic (adapting Rong Luo, Gexin Yu, and Xiangqian Zhou, [`arXiv:2611.10883`](https://arxiv.org/abs/2611.10883), 2026), and `S_{1,1,3}`-free bounds. Tseng ([`doi:10.5281/zenodo.25090395`](https://doi.org/10.5281/zenodo.25090395), December 11, 2026) proved Lemmas 1–3, Theorem 1 (`min(Δ_A, Δ_B) ≤ 2`), and Theorem 2 (`min(Δ_A, Δ_B) = 3, θ ≥ 9`), and posed `min(Δ_A, Δ_B) = 3` with `θ ∈ {7, 8}` as Open Question 1(1) (Remark 1).
- **Classical `(2, Δ)` and `(3, Δ)` bipartite bounds:** Richard A. Brualdi and Jennifer J. Quinn Massey (*Discrete Math.* 122(1–3), 51–58, 1993; strengthening Faudree–Gyárfás–Schelp–Tuza, *Discrete Math.* 78(1–2), 83–87, 1989) conjectured `χ'_s(G) ≤ Δ_A Δ_B`. K. Nakprasit (*Discrete Math.* 308(16), 3726–3728, 2008) proved `χ'_s(G) ≤ 2Δ_B` for `Δ_A ≤ 2`; Julien Bensmail, Aurélie Lagoutte, and Petru Valicov ([`doi:10.1016/j.disc.2015.08.026`](https://doi.org/10.1016/j.disc.2015.08.026), *Discrete Math.* 339(1), 391–398, 2016) proved `χ'_s(G) ≤ 4Δ_B` for `Δ_A ≤ 3`; and Mingfang Huang, Gexin Yu, and Xiangqian Zhou (*Discrete Math.* 340(5), 1143–1149, 2017; [`arXiv:1806.07017v1`](https://arxiv.org/abs/1806.07017v1)) proved `χ'_s(G) ≤ 3Δ_B` for `Δ_A ≤ 3`. Our Lean 4 development adapts the `B`-singular frameworks of Bensmail–Lagoutte–Valicov and Huang–Yu–Zhou for `θ ≥ 12` (`4q`) and `q ≤ 5` (`3q`) while introducing a cycle-free `1`-swap proof of `2q` for `Δ_A ≤ 2`.
- **Registry status and scope boundary:** As of December 13, 2026, queries across the Palomar Formalization Registry, `google-deepmind/formal-conjectures`, `lefttosolve2/open-math-agents`, GitHub, GitLab, Zenodo (including Peiwei Wu and Qian Peng, [`doi:10.5281/zenodo.25135120`](https://doi.org/10.5281/zenodo.25135120), December 13, 2026, on dense/block Brualdi–Quinn stability), DataCite, and arXiv showed zero Lean 4 formalizations of `arXiv:2612.15484` and zero prior resolutions of Tseng's Question 1(1). In `adnan_wang_of_min_part_maxDegree_le_three_main`, the hypothesis `θ ∉ {5, 9, 10, 11}` marks the exact subset proved from scratch in Lean 4 without assuming external theorems; mathematically, `θ = 5` is already established by Wu–Lin (2008) and `θ ∈ {9, 10, 11}` by Tseng (2026) via Huang–Yu–Zhou (2017). Beyond the cited public sources, coverage across private, unindexed, or concurrent work is undetermined, and no priority assertion is made.

---

## Repository Layout

| File | Purpose |
|:---|:---|
| [`Challenge.lean`](Challenge.lean) | Frozen definitions (`EdgesConflict`, `IsStrongEdgeColoring`, `oreDegree`, `HasSideBoundedBipartition`) and 4 target theorems (`BipartiteStrongEdge`) |
| [`Solution.lean`](Solution.lean) | Top-level `sorry`-free, `native_decide`-free Lean 4 proofs of all four `Challenge.lean` theorems |
| `StrongEdge/*.lean` | Seven internal modules (`Defs`, `Foundations`, `Nakprasit2Delta`, `BSingular3Delta`, `StarLeavesT1`, `ConnectednessT2`, `SharpnessAndCompanions`) |
| [`Audit.lean`](Audit.lean) | Transitive `#print axioms` audit harness across all target and companion theorems |
| [`comparator.json`](comparator.json) | [`leanprover/comparator`](https://github.com/leanprover/comparator) configuration auditing `Challenge` against `Solution` |
| [`formalization.yaml`](formalization.yaml) | Schema `v0.4` metadata for the Palomar Formalization Registry |
| [`verify/verify_strong_edge_ore.py`](verify/verify_strong_edge_ore.py) | Standalone Python stdlib verification script and [`verify/expected_output.json`](verify/expected_output.json) |
| [`paper/bipartite-strong-edge-ore.pdf`](paper/bipartite-strong-edge-ore.pdf) | Compiled `amsart` mathematical paper |
| [`paper/bipartite-strong-edge-ore.tex`](paper/bipartite-strong-edge-ore.tex) | LaTeX source for `bipartite-strong-edge-ore.pdf` |
| [`paper/bipartite-strong-edge-ore.md`](paper/bipartite-strong-edge-ore.md) | Unicode-math Markdown companion to the mathematical paper |
| [`CITATION.cff`](CITATION.cff) | Academic citation metadata |
| [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) | Pinned Palomar mechanical preflight workflow |
| [`LICENSE`](LICENSE) | Apache-2.0 license |

---

## Building and Verifying Locally

```bash
lake exe cache get                                # Mathlib v4.36.0 cache
lake build Challenge Solution Audit               # expected: 0 warnings on Solution and StrongEdge
lake env leanchecker -v Challenge
lake env leanchecker -v Solution
python verify/verify_strong_edge_ore.py --selfcheck
```

All four proved declarations in `Solution.lean` depend exclusively on Lean's three foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Attribution & AI Disclosure

**Lucas Daniel Flowers** (Purdue University, `lflowers01`) is the sole human author, research lead, and responsible maintainer of this formalization and companion paper, and directed and reviewed the development. **Google Antigravity** (`gemini-4-carbon`, Google DeepMind, running in T3 Code) provided AI assistance across candidate screening, structural proof construction, computational verification, Lean 4 formalization, manuscript drafting, and isolated read-only Phase P3 checks under the author's direction; **Google Antigravity** (`gemini-4-neon`, Google DeepMind) performed independent read-only Phase P2 Layer-4 prior-art and Phase P9 pre-submission editorial verification passes (distinct from external human peer review, which has not yet occurred). Per Palomar Registry's human-authorship policy, `project.authors` and `project.responsible_maintainers` in [`formalization.yaml`](formalization.yaml) list only the human author while `automation` and `review` document the automated systems' roles.

---

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
