# Lean 4 Proofs of Side-Degree-Bounded Cases of the Adnan-Wang Strong Edge Coloring Conjecture

[![Palomar Mechanical Preflight](https://github.com/lflowers01/bipartite-strong-edge-ore/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/lflowers01/bipartite-strong-edge-ore/actions/workflows/palomar-preflight.yml)

**Author & Maintainer:** Lucas Daniel Flowers (Purdue University, `lflowers01`)  
**AI Co-Investigator & Formalization System:** AI assistance only (not co-authorship; sole human author and maintainer above) — Google Antigravity (`gemini-4-carbon`, Google DeepMind, via T3 Code; read-only prior-art verification by `gemini-4-neon` and pre-submission editorial review by OpenAI Codex `gpt-6.2-sol`, distinct from human peer review)  
**Paper (PDF):** [`paper/bipartite-strong-edge-ore.pdf`](paper/bipartite-strong-edge-ore.pdf) ([LaTeX source](paper/bipartite-strong-edge-ore.tex))  
**Toolchain:** Lean `v4.36.0` · Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) · Zero `sorry` and zero `native_decide` in `Solution.lean` and `StrongEdge/*.lean`  

---

## At a Glance (Plain-English Summary)

- **Background & status:** In a finite simple undirected graph `G`, two distinct edges conflict if they share an endpoint or if a third edge joins an endpoint of one to an endpoint of the other; a strong edge coloring gives conflicting edges distinct colors so each color class is an induced matching. Writing `θ(G) := max_{uv ∈ E(G)} (d_G(u) + d_G(v))` for the Ore-degree (`0` if `E(G) = ∅`), Eshal Adnan and Runze Wang ([`arXiv:2612.15484v1`](https://arxiv.org/abs/2612.15484v1), December 9, 2026, Conjecture 1.1) conjectured that every finite simple bipartite graph `G` admits a strong edge coloring with at most `⌊θ(G)² / 4⌋` colors, proving the bound fractionally, asymptotically, for `S_{1,1,3}`-free bipartite graphs, and for `θ(G) ≤ 6` (Lemma 3.1 for `θ ≤ 4`, Wu–Lin 2008 for `θ = 5`, and Nakprasit–Nakprasit 2015 for `θ = 6`). On December 11, 2026, I-Wei Tseng ([`doi:10.5281/zenodo.25090395`](https://doi.org/10.5281/zenodo.25090395)) proved Conjecture 1.1 whenever one part has maximum degree at most `2` (Theorem 1), addressed `min(Δ_A, Δ_B) = 3` with `θ(G) ≥ 9` in Theorem 2 (sound for `θ ≥ 10` via leaf deletion and Huang–Yu–Zhou's `3Δ_B` bound, whereas its `θ = 9` case invokes single-edge deletion at a degree-`2` vertex without preserving surviving-edge conflicts), and posed `min(Δ_A, Δ_B) = 3` with `θ(G) ∈ {7, 8}` as Open Question 1(1) (Remark 1).
- **Contribution of this repository:** **Lucas Daniel Flowers** (with AI assistance from **Google Antigravity**, `gemini-4-carbon`, Google DeepMind) proves and formalizes four theorems in **Lean 4** (`v4.36.0`, Mathlib `v4.36.0`) without external graph-coloring assumptions: (1) **Conjecture 1.1 for `min(Δ_A, Δ_B) ≤ 2` across all Ore-degrees** (`adnan_wang_of_min_part_maxDegree_le_two`), via a self-contained `1`-swap `B`-singular decomposition avoiding Eulerian trail existence and König line coloring; (2) **Resolution of Tseng's Question 1(1) (`θ ∈ {7, 8}`) and `min(Δ_A, Δ_B) ≤ 3` across all `θ ∉ {5, 9, 10, 11}`** (`adnan_wang_of_min_part_maxDegree_le_three_main`, covering `{0, 1, 2, 3, 4, 6, 7, 8} ∪ [12, ∞)`); (3) **Core-reduction implication for general bipartite graphs at `θ(G) ≤ 7` with fixed `12`-color target** (`strong_colorable_12_of_oreDegree_le_seven_core`), proving that if every finite simple bipartite core `H` in `Type 0` with `θ(H) ≤ 7` and `2 ≤ d_H(w) ≤ 4` is strongly `12`-edge-colorable (`h_core`), then every finite simple bipartite graph `G` with `θ(G) ≤ 7` is strongly `12`-edge-colorable; and (4) **Existential lower bound on `Fin θ` for every `θ ≥ 2`** (`exists_bipartite_sharpness`), proving via `balancedCompleteBipartite θ` (`K_{⌊θ/2⌋, ⌈θ/2⌉}`) that no strong `k`-edge-coloring exists for `k < ⌊θ² / 4⌋` (while injective edge numbering gives the matching upper bound `#G.edgeFinset = ⌊θ² / 4⌋`). General bipartite `θ(G) = 7` on `[2, 4]`-degree cores and a multi-edge repair at `θ(G) = 9` for `min(Δ_A, Δ_B) = 3` remain open.
- **What is formally verified vs. companion results:** [`comparator.json`](comparator.json) selects all four `BipartiteStrongEdge.*` theorems in [`Challenge.lean`](Challenge.lean) against [`Solution.lean`](Solution.lean) for [`leanprover/comparator`](https://github.com/leanprover/comparator), using only Lean's three foundational axioms (`propext`, `Classical.choice`, `Quot.sound`). Seven internal modules under `StrongEdge/` (`Defs`, `Foundations`, `Nakprasit2Delta`, `BSingular3Delta`, `StarLeavesT1`, `ConnectednessT2`, `SharpnessAndCompanions`) supply conditional side-bounded helpers at `θ ∈ {6, 7, 8}` and `θ ≥ 12` (whose `(3, q)` and `(A₁, A₂)`-optimized `4q` premises are discharged in `Solution.lean`), the standalone connected `B₆`-closure lemma `hasSideBounded_two_of_connected_degree_six_closed`, induced-matching equivalence `isStrongEdgeColoring_iff_inducedMatching`, and the part-size bound `adnan_wang_of_min_part_card_le_three`, while [`Audit.lean`](Audit.lean) prints `#print axioms` footprints for all `13` listed declarations. Independently, [`verify/verify_strong_edge_ore.py`](verify/verify_strong_edge_ore.py) runs finite checks ([`verify/expected_output.json`](verify/expected_output.json)), including the `36`-vertex, `60`-edge girth-`6` core witness `G_oct` (`Δ_A = Δ_B = 4`, `θ = 7`, `cf(e) = 16 > 12` on every edge, surviving low-conflict greedy deletion outside `min(Δ_A, Δ_B) ≤ 3`) in [`paper/bipartite-strong-edge-ore.pdf`](paper/bipartite-strong-edge-ore.pdf).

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
3. `BipartiteStrongEdge.strong_colorable_12_of_oreDegree_le_seven_core` — Implication with premise `h_core` and fixed `12`-color target (`Fin 12`): if every finite simple bipartite graph `H` on `W : Type` with `oreDegree H ≤ 7` and `2 ≤ H.degree w ∧ H.degree w ≤ 4` for all `w` admits a strong `12`-edge-coloring, then every finite simple bipartite graph `G` with `oreDegree G ≤ 7` admits a strong `12`-edge-coloring.
4. `BipartiteStrongEdge.exists_bipartite_sharpness` — Existential lower bound on `Fin θ` (Adnan–Wang 2026, Equation 1.1): for every `θ ≥ 2`, there exists a bipartite graph `G` on `Fin θ` (instantiated in the proof by `balancedCompleteBipartite θ` `≅ K_{⌊θ/2⌋, ⌈θ/2⌉}`) with `HasSideBoundedBipartition G (θ / 2)` and `oreDegree G = θ` admitting no strong `k`-edge-coloring for any `k < θ ^ 2 / 4` (while `#G.edgeFinset = θ ^ 2 / 4` gives the matching upper bound by coloring each edge distinctly via `strong_colorable_of_card_edgeFinset_le`).

### 2. Companion Results Outside `comparator.json`

- **Lean, not selected:** `Defs` and `Foundations` (`StrongEdge/Defs.lean`, `StrongEdge/Foundations.lean`) — Shared `Challenge.lean`-identical definitions (`StrongEdge/Defs.lean`), vertex-incidence-deletion conflict invariance (`edgesConflict_deleteIncidenceSet_iff`), injective edge-count upper bound (`strong_colorable_of_card_edgeFinset_le`), universe-polymorphic connected-component reduction (`strong_colorable_of_connected_fin`), Tseng's bipartite conflict, leaf, and degree-two upper bounds (`conflictFinset_card_le`, `conflictFinset_card_lt_of_degree_eq_one`, `extend_coloring_of_degree_eq_one`, `conflictFinset_card_le_of_degree_eq_two`, `conflictFinset_card_lt_of_degree_eq_two_ge_nine`), small Ore-degree closure `θ ≤ 4` via leaf incidence deletion and `1`-swap `(2, 2)` coloring (`strong_colorable_of_side_three_and_oreDegree_le_four`), and conditional `θ ≥ 12` closure via two-edge incidence deletion `H.deleteIncidenceSet x` (`strong_colorable_of_side_three_and_oreDegree_ge_twelve`, taking a `4q` premise).
- **Lean, not selected:** `Nakprasit2Delta` and `BSingular3Delta` (`StrongEdge/Nakprasit2Delta.lean`, `StrongEdge/BSingular3Delta.lean`) — Constructive `1`-swap `(2, q)` `2q`-coloring (`strong_colorable_two_mul_of_maxDegree_le_two`), `A`-side degree-`3` relation padding (`PadR`), `(A₁, A₂)`-optimized `4q`-coloring (`strong_colorable_four_mul_of_maxDegree_le_three`, omitting odd-cycle minimization while coloring lonely cycles and rooted lonely trees in `4` colors per bucket), and lexicographic `(A₁, A₂, -|C|)` finite-Hall pair-graph + Brooks/`K₄`-peeling `3q`-coloring for `q ≤ 5` (`strong_colorable_three_mul_of_maxDegree_le_three_and_q_le_five`, making each `3`-edge nonmonochromatic).
- **Lean, not selected:** `StarLeavesT1`, `ConnectednessT2`, and `SharpnessAndCompanions` (`StrongEdge/*.lean`) — Conditional side-bounded `5`-leaf and `4`-leaf star helpers dispatched in `Solution.lean` at `θ = 7` and `θ = 6` (`strong_colorable_12_of_side_three_and_oreDegree_le_seven`, `strong_colorable_9_of_side_three_and_oreDegree_le_six`, taking `(3, 4)` and `(3, 3)` premises; general unconditional `θ ≤ 6` is cited to Nakprasit–Nakprasit 2015 and proved informally in Lemma 4.2), conditional edge-count clopen/bridge helper dispatched at `θ = 8` (`strong_colorable_16_of_side_three_and_oreDegree_le_eight`, distinct from the standalone connected `B₆`-closed lemma `hasSideBounded_two_of_connected_degree_six_closed`), induced-matching equivalence (`isStrongEdgeColoring_iff_inducedMatching`), and part-size bound `min(#A, #B) ≤ 3` (`adnan_wang_of_min_part_card_le_three`).
- **Computational:** [`verify/verify_strong_edge_ore.py`](verify/verify_strong_edge_ore.py) ([`verify/expected_output.json`](verify/expected_output.json)) — Standalone Python stdlib script checking `15` `K_{⌊θ/2⌋, ⌈θ/2⌉}` clique cases (`2 ≤ θ ≤ 16`), `10,172` `(2, q)` instances (`6,026` nonempty fixed-side `Δ_A ≤ 2` graphs on `a + b ≤ 7`, `2,646` nonempty fixed-side `A`-row-sorted `Δ_A ≤ 2` graphs on `a + b = 8`, and `1,500` seeded random instances, `6,382` `1`-swaps, `0` violations), `15,000` `θ = 7` star-extension profile trials, `Subdiv(K₆)` `12`-coloring, `160,000` exhaustive equal-`S*` `4`-tuples and `10,000` `θ = 6` profile trials, explicit `θ = 8` witnesses `Subdiv(K₇)`, `Subdiv(K_{2,2,2,2})`, and `Subdiv(K₇) ⊔ K_{5,3}` plus `1,172` small random connected `δ ≥ 2, Δ_A ≤ 3, θ = 8` graphs (`98` with `Δ_B = 6`: `19` two-step-closed `12`-colored and `79` with a degree-`2` bridge to `≤ 5`; `0` with `min cf ≥ 16` at `a ≤ 12`), `300` `D ≤ 4` hypergraphs, `305` `(3, q)` (`q ≤ 5`) and `200` `(A₁, A₂)`-optimized `4q` instances with verified `θ(G) ∈ [12, 18]` and `Δ_B = θ(G) - 3` (`0` violations), and finite invariants of `G_oct` and `C₈[2]`.
- **Informal (paper only):** Proposition 5.1 of [`paper/bipartite-strong-edge-ore.pdf`](paper/bipartite-strong-edge-ore.pdf) constructs the `36`-vertex, `60`-edge girth-`6` bipartite core `G_oct` (`3 ≤ d ≤ 4`, `Δ_A = Δ_B = 4`, `θ = 7`, `cf(e) = 16 > 12` for all `60` edges, showing `[2, 4]`-degree cores survive low-conflict greedy deletion outside `min(Δ_A, Δ_B) ≤ 3`), together with perfection-based corollaries for chordal bipartite and `P₆`-free bipartite graphs (Section 8).

---

## Prior Work and Provenance

- **Eshal Adnan & Runze Wang (2026) and I-Wei Tseng (2026):** Adnan and Wang ([`arXiv:2612.15484v1`](https://arxiv.org/abs/2612.15484v1), December 9, 2026) formulated Conjecture 1.1, proved `θ ≤ 4` in Lemma 3.1, noted Equation (1.1) on `K_{⌊θ/2⌋, ⌈θ/2⌉}` and `θ ∈ {5, 6}` via Jianzhuan Wu and Wensong Lin ([`doi:10.1016/j.disc.2007.11.051`](https://doi.org/10.1016/j.disc.2007.11.051), *Discrete Math.* 308(24), 6254–6261, 2008) and Keaitsuda Nakprasit and Kittikorn Nakprasit ([*Ars Combin.* 118, 373–380, 2015](https://combinatorialpress.com/article/ars/Volume%20118/volume-118-paper-30.pdf)), and proved fractional, asymptotic (adapting Rong Luo, Gexin Yu, and Xiangqian Zhou, [`arXiv:2611.10883v1`](https://arxiv.org/abs/2611.10883v1), November 2026, who proved exact fractional `Δ_A Δ_B` and asymptotic `(1 + o(1))Δ_A Δ_B` bounds following Michał Dębski's earlier fractional bound, [`doi:10.1016/j.disc.2017.02.006`](https://doi.org/10.1016/j.disc.2017.02.006), 2017), and `S_{1,1,3}`-free bounds. Tseng ([`doi:10.5281/zenodo.25090395`](https://doi.org/10.5281/zenodo.25090395), December 11, 2026) proved Lemmas 1–3 and Theorem 1 (`min(Δ_A, Δ_B) ≤ 2`), argued Theorem 2 (`min(Δ_A, Δ_B) = 3, θ ≥ 9`), and posed `min(Δ_A, Δ_B) = 3` with `θ ∈ {7, 8}` as Open Question 1(1) (Remark 1).
- **Classical `(2, Δ)` and `(3, Δ)` bipartite bounds:** Richard A. Brualdi and Jennifer J. Quinn Massey (*Discrete Math.* 122(1–3), 51–58, 1993; strengthening Faudree–Gyárfás–Schelp–Tuza, *Discrete Math.* 78(1–2), 83–87, 1989) conjectured `χ'_s(G) ≤ Δ_A Δ_B`. K. Nakprasit ([`doi:10.1016/j.disc.2007.07.034`](https://doi.org/10.1016/j.disc.2007.07.034), *Discrete Math.* 308(16), 3726–3728, 2008) proved `χ'_s(G) ≤ 2Δ_B` for `Δ_A ≤ 2`; Julien Bensmail, Aurélie Lagoutte, and Petru Valicov ([`doi:10.1016/j.disc.2015.08.026`](https://doi.org/10.1016/j.disc.2015.08.026), *Discrete Math.* 339(1), 391–398, 2016; [`arXiv:1412.2624v2`](https://arxiv.org/abs/1412.2624v2)) proved `χ'_s(G) ≤ 4Δ_B` for `Δ_A ≤ 3`; and Mingfang Huang, Gexin Yu, and Xiangqian Zhou (*Discrete Math.* 340(5), 1143–1149, 2017; [`arXiv:1806.07017v1`](https://arxiv.org/abs/1806.07017v1), Definition 2.1 and Lemmas 2.2–2.10) proved `χ'_s(G) ≤ 3Δ_B` for `Δ_A ≤ 3`. Our Lean 4 development adapts the `(A₁, A₂)`-optimized `4q` framework of Bensmail–Lagoutte–Valicov for `θ ≥ 12` and the lexicographic `3q` framework of Huang–Yu–Zhou for `q ≤ 5`, while giving a `1`-swap proof of `2q` for `Δ_A ≤ 2` that avoids Eulerian trail existence (currently a documented `TODO` in [`Mathlib/Combinatorics/SimpleGraph/Trails.lean#L26-L30`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Trails.lean#L26-L30)).
- **Dated search record and `θ ∈ {5, 9, 10, 11}` scope boundary:** On December 13, 2026 UTC, paginated queries across the Palomar Formalization Registry (`2612.15484`, `25090395`, `BipartiteStrongEdge`, `Adnan`, `Runze Wang`, `I-Wei Tseng`, `strong edge coloring`, `strong chromatic index`, `Ore-degree`), GitHub (`formal-conjectures`, `open-math-agents`, code/repo searches), GitLab, Zenodo (including Tseng `25090395` and Peiwei Wu & Qian Peng [`doi:10.5281/zenodo.25135120`](https://doi.org/10.5281/zenodo.25135120)), DataCite, and arXiv returned zero Lean 4 formalizations of `arXiv:2612.15484v1` and zero prior resolutions of Tseng's Question 1(1), while [`ymkaddur/computer-science-problems`](https://github.com/ymkaddur/computer-science-problems/blob/eaa3af663b44569f5cef0f9fca33b08e1bfc2e95/problems/CSP-0086.md) (`problems/CSP-0086.md` at commit `eaa3af663b44569f5cef0f9fca33b08e1bfc2e95`) recorded full Conjecture 1.1 as `OPEN_SUPPORTED` as of December 11, 2026. In `adnan_wang_of_min_part_maxDegree_le_three_main`, `θ ∉ {5, 9, 10, 11}` marks the exact subset proved from scratch in Lean 4: outside `hth`, `θ = 5` is proved by Wu–Lin (2008) and `θ ∈ {10, 11}` follows from leaf incidence deletion (`Δ_B ≤ θ - 2 ∈ {8, 9}`) plus Huang–Yu–Zhou's `3Δ_B` bound as in Tseng (2026), whereas Tseng's `θ = 9` case (`K = 20`) deletes a single edge `xb` (`cf ≤ 19`) at a degree-`2` vertex `x` without preserving conflicts among surviving edges (repaired in Remark 2.3 of the companion paper via two-edge incidence deletion `H.deleteIncidenceSet x`, one-edge recoloring, and Huang–Yu–Zhou's `3Δ_B` bound at `Δ_B = 6`, which remains outside `hth` because `Solution.lean` assumes no external literature theorems). Anonymous API rate limits on Codeberg/OpenAlex and private, unindexed, or concurrent work are not ruled out, and no priority assertion is made.

---

## Repository Layout

| File | Purpose |
|:---|:---|
| [`Challenge.lean`](Challenge.lean) | Frozen definitions (`EdgesConflict`, `IsStrongEdgeColoring`, `oreDegree`, `HasSideBoundedBipartition`) and 4 target theorems (`BipartiteStrongEdge`) |
| [`Solution.lean`](Solution.lean) | Top-level `sorry`-free, `native_decide`-free Lean 4 proofs of all four `Challenge.lean` theorems |
| `StrongEdge/*.lean` | Seven internal modules (`Defs`, `Foundations`, `Nakprasit2Delta`, `BSingular3Delta`, `StarLeavesT1`, `ConnectednessT2`, `SharpnessAndCompanions`) |
| [`Audit.lean`](Audit.lean) | Prints `#print axioms` footprints for all `13` listed target and companion declarations |
| [`comparator.json`](comparator.json) | [`leanprover/comparator`](https://github.com/leanprover/comparator) configuration auditing `Challenge` against `Solution` |
| [`formalization.yaml`](formalization.yaml) | Schema `v0.4` metadata for the Palomar Formalization Registry |
| [`verify/verify_strong_edge_ore.py`](verify/verify_strong_edge_ore.py) | Standalone Python stdlib finite checks and [`verify/expected_output.json`](verify/expected_output.json) |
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

**Lucas Daniel Flowers** (Purdue University, `lflowers01`) is the sole human author, research lead, and responsible maintainer of this formalization and companion paper, and directed and reviewed the development. **Google Antigravity** (`gemini-4-carbon`, Google DeepMind, running in T3 Code) provided AI assistance across candidate screening, structural proof construction, computational checks, Lean 4 formalization, manuscript drafting, and isolated read-only Phase P3 checks under the author's direction; **Google Antigravity** (`gemini-4-neon`, Google DeepMind) and **OpenAI Codex CLI** (`gpt-6.2-sol`, `medium` reasoning effort) performed independent read-only prior-art and Phase P9 pre-submission editorial verification passes (distinct from external human peer review, which has not yet occurred). Per Palomar Registry's human-authorship policy, `project.authors` and `project.responsible_maintainers` in [`formalization.yaml`](formalization.yaml) list only the human author while `automation` and `review` document the automated systems' roles.

---

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
