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
# Shared Target Definitions for `BipartiteStrongEdge` (`arXiv:2612.15484`)

Copies the four core definitions (`EdgesConflict`, `IsStrongEdgeColoring`, `oreDegree`,
`HasSideBoundedBipartition`) token-for-token from frozen `Challenge.lean` so all internal
`StrongEdge` proof modules and `Solution.lean` build independently of `Challenge.lean`'s
`sorry` stubs with exact definitional equality.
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

end BipartiteStrongEdge
