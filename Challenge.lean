/-
Copyright 2026 Lucas Daniel Flowers.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Max

/-!
# Strong edge coloring of bipartite graphs with restricted Ore-degree

Formalization target for Conjecture 1.1 of Eshal Adnan and Runze Wang,
*Strong edge coloring of bipartite graphs with restricted Ore-degree*,
[arXiv:2612.15484v1](https://arxiv.org/abs/2612.15484v1) (2026), and Open Question 1(1) /
Remark 1 of I-Wei Tseng, *The Adnan-Wang Ore-Degree Bound for Strong Edge Colouring When
One Side Has Maximum Degree at Most Three*,
[10.5281/zenodo.25090395](https://doi.org/10.5281/zenodo.25090395) (2026).

For a finite simple graph `G`, two distinct edges conflict if they share a vertex or if an
edge of `G` joins an endpoint of one to an endpoint of the other (equivalently, each color
class in a strong edge coloring is an induced matching). The Ore-degree `oreDegree G` is
`max_{uv in E(G)} (d_G(u) + d_G(v))` (and `0` when `E(G)` is empty). Adnan and Wang
conjectured that every finite simple bipartite graph `G` admits a strong edge coloring with
at most `(oreDegree G) ^ 2 / 4` colors.

This challenge module records:
1. `adnan_wang_of_min_part_maxDegree_le_two`: unconditional proof of Conjecture 1.1 for
   all finite simple bipartite graphs in which one part has maximum degree at most `2`
   across all Ore-degrees (self-contained proof of Tseng 2026, Theorem 1, without
   assuming external edge-coloring results of Nakprasit 2008).
2. `adnan_wang_of_min_part_maxDegree_le_three_main`: unconditional proof of Conjecture 1.1
   for bipartite graphs in which one part has maximum degree at most `3` across all
   `oreDegree G` outside `{5, 9, 10, 11}`, settling both open Ore-degrees `7` and `8` posed
   in Tseng (2026), Question 1(1) and Remark 1.
3. `strong_colorable_12_of_oreDegree_le_seven_core`: unconditional core reduction for
   general bipartite graphs with `oreDegree G <= 7`, eliminating all vertices of degree
   `< 2` or `> 4` (including all degree-`5` stars) and reducing `12`-colorability to
   induced bipartite cores satisfying `2 <= d_H(w) <= 4`.
4. `exists_bipartite_sharpness`: sharpness of `(oreDegree G) ^ 2 / 4` for every `2 <= theta`
   via balanced complete bipartite graphs on `Fin theta` (Adnan-Wang 2026, Equation 1.1).
-/

@[expose] public section

namespace BipartiteStrongEdge

/-- Two distinct edges of `G` conflict if they share an endpoint or an edge of `G` joins an
endpoint of `e₁` to an endpoint of `e₂`. -/
def EdgesConflict {V : Type*} (G : SimpleGraph V) (e₁ e₂ : Sym2 V) : Prop :=
  e₁ ≠ e₂ ∧ ∃ u ∈ e₁, ∃ v ∈ e₂, u = v ∨ G.Adj u v

/-- A strong `k`-edge-coloring of `G` assigns colors in `Fin k` to `G.edgeFinset` so that
conflicting edges receive distinct colors. -/
def IsStrongEdgeColoring {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (c : G.edgeFinset → Fin k) : Prop :=
  ∀ e₁ e₂ : G.edgeFinset, EdgesConflict G e₁.1 e₂.1 → c e₁ ≠ c e₂

/-- The Ore-degree `θ(G)` of a finite simple graph `G`: the maximum of `d_G(u) + d_G(v)`
over all edges `uv ∈ G.edgeFinset`, or `0` if `G` has no edges. -/
def oreDegree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  G.edgeFinset.sup (fun e => Sym2.lift ⟨fun u v => G.degree u + G.degree v,
    fun u v => Nat.add_comm (G.degree u) (G.degree v)⟩ e)

/-- `G` admits a bipartition `(A, B)` of `V` in which every vertex in `A` has degree at
most `p` (equivalently, `min(Δ_A, Δ_B) ≤ p` up to swapping `A` and `B`). -/
def HasSideBoundedBipartition {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℕ) : Prop :=
  ∃ A B : Finset V, Disjoint A B ∧ (∀ v : V, v ∈ A ∨ v ∈ B) ∧
    (∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) ∧
    (∀ a ∈ A, G.degree a ≤ p)

/-- **Bipartite graphs with one side of maximum degree at most `2` (all Ore-degrees):**
Every finite simple bipartite graph `G` with `HasSideBoundedBipartition G 2` admits a
strong edge coloring with `(oreDegree G) ^ 2 / 4` colors. -/
theorem adnan_wang_of_min_part_maxDegree_le_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hside : HasSideBoundedBipartition G 2) :
    ∃ c : G.edgeFinset → Fin ((oreDegree G) ^ 2 / 4),
      IsStrongEdgeColoring G ((oreDegree G) ^ 2 / 4) c := by
  sorry

/-- **Resolution of Tseng's Question 1(1) (`θ ∈ {7, 8}`) and `min(Δ_A, Δ_B) ≤ 3` main regime:**
Every finite simple bipartite graph `G` with `HasSideBoundedBipartition G 3` and
`oreDegree G ∉ {5, 9, 10, 11}` (covering `{0, 1, 2, 3, 4, 6, 7, 8} ∪ [12, ∞)`) admits a
strong edge coloring with `(oreDegree G) ^ 2 / 4` colors. -/
theorem adnan_wang_of_min_part_maxDegree_le_three_main {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hside : HasSideBoundedBipartition G 3)
    (hth : oreDegree G ≠ 5 ∧ oreDegree G ∉ ({9, 10, 11} : Finset ℕ)) :
    ∃ c : G.edgeFinset → Fin ((oreDegree G) ^ 2 / 4),
      IsStrongEdgeColoring G ((oreDegree G) ^ 2 / 4) c := by
  sorry

/-- **Core reduction for general bipartite graphs of Ore-degree at most `7`:**
Every finite simple bipartite graph with `oreDegree G ≤ 7` is strongly `12`-edge-colorable
provided every finite bipartite graph `H` with `oreDegree H ≤ 7` and minimum/maximum degree
satisfying `2 ≤ H.degree w ≤ 4` for all `w` is strongly `12`-edge-colorable. -/
theorem strong_colorable_12_of_oreDegree_le_seven_core
    {V : Type*} [Fintype V]
    (h_core : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.IsBipartite → oreDegree H ≤ 7 →
      (∀ w : W, 2 ≤ H.degree w ∧ H.degree w ≤ 4) →
      ∃ c : H.edgeFinset → Fin 12, IsStrongEdgeColoring H 12 c)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (hore : oreDegree G ≤ 7) :
    ∃ c : G.edgeFinset → Fin 12, IsStrongEdgeColoring G 12 c := by
  sorry

/-- **Sharpness of `⌊θ^2 / 4⌋` for all `θ ≥ 2`**
([arXiv:2612.15484v1](https://arxiv.org/abs/2612.15484v1), Eq. 1.1):
For every `θ ≥ 2`, there exists a bipartite graph `G` on `Fin θ` (isomorphic to
`K_{⌊θ/2⌋, ⌈θ/2⌉}`) satisfying `HasSideBoundedBipartition G (θ / 2)` and `oreDegree G = θ`
that admits no strong edge coloring with fewer than `θ ^ 2 / 4` colors. -/
theorem exists_bipartite_sharpness (θ : ℕ) (hθ : 2 ≤ θ) :
    ∃ (G : SimpleGraph (Fin θ)) (_ : DecidableRel G.Adj),
      G.IsBipartite ∧
      HasSideBoundedBipartition G (θ / 2) ∧
      oreDegree G = θ ∧
      ∀ k < θ ^ 2 / 4,
        ¬ ∃ c : G.edgeFinset → Fin k, IsStrongEdgeColoring G k c := by
  sorry

end BipartiteStrongEdge
