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

public import StrongEdge.Defs
public import StrongEdge.Foundations
public import StrongEdge.Nakprasit2Delta
public import StrongEdge.BSingular3Delta
public import StrongEdge.StarLeavesT1
public import StrongEdge.ConnectednessT2
public import StrongEdge.SharpnessAndCompanions

/-!
# Top-Level Solution Module (`BipartiteStrongEdge`)

Exposes the four shared target definitions from `StrongEdge.Defs` and proves all four target
theorems in `namespace BipartiteStrongEdge` with exact binder, implicitness, and instance
alignment to `Challenge.lean`, without importing `Challenge`.
-/

@[expose] public section

namespace BipartiteStrongEdge

/-- Every finite simple bipartite graph `G` with `HasSideBoundedBipartition G 2` admits a
strong edge coloring with `(oreDegree G) ^ 2 / 4` colors across all Ore-degrees. -/
theorem adnan_wang_of_min_part_maxDegree_le_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hside : HasSideBoundedBipartition G 2) :
    ∃ c : G.edgeFinset → Fin ((oreDegree G) ^ 2 / 4),
      IsStrongEdgeColoring G ((oreDegree G) ^ 2 / 4) c :=
  adnan_wang_of_min_part_maxDegree_le_two_proof G hside

/-- Every finite simple bipartite graph `G` with `HasSideBoundedBipartition G 3` and
`oreDegree G ∉ {5, 9, 10, 11}` admits a strong edge coloring with `(oreDegree G) ^ 2 / 4`
colors, settling Ore-degrees `7` and `8` of Tseng (2026), Question 1(1) and Remark 1. -/
theorem adnan_wang_of_min_part_maxDegree_le_three_main {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hside : HasSideBoundedBipartition G 3)
    (hth : oreDegree G ≠ 5 ∧ oreDegree G ∉ ({9, 10, 11} : Finset ℕ)) :
    ∃ c : G.edgeFinset → Fin ((oreDegree G) ^ 2 / 4),
      IsStrongEdgeColoring G ((oreDegree G) ^ 2 / 4) c := by
  rcases hth with ⟨hne5, hnot911⟩
  have hne9 : oreDegree G ≠ 9 := fun h => hnot911 (by simp [h])
  have hne10 : oreDegree G ≠ 10 := fun h => hnot911 (by simp [h])
  have hne11 : oreDegree G ≠ 11 := fun h => hnot911 (by simp [h])
  by_cases hle4 : oreDegree G ≤ 4
  · exact strong_colorable_of_side_three_and_oreDegree_le_four G hside hle4
  · by_cases h6 : oreDegree G = 6
    · have hk : (oreDegree G) ^ 2 / 4 = 9 := by rw [h6]; decide
      rw [hk]
      exact strong_colorable_9_of_side_three_and_oreDegree_le_six.{0, _}
        (strong_colorable_three_mul_of_maxDegree_le_three_and_q_le_five.{0} 3 (by decide) (by decide))
        G hside (by omega)
    · by_cases h7 : oreDegree G = 7
      · have hk : (oreDegree G) ^ 2 / 4 = 12 := by rw [h7]; decide
        rw [hk]
        exact strong_colorable_12_of_side_three_and_oreDegree_le_seven.{0, _}
          (strong_colorable_three_mul_of_maxDegree_le_three_and_q_le_five.{0} 4 (by decide) (by decide))
          G hside (by omega)
      · by_cases h8 : oreDegree G = 8
        · have hk : (oreDegree G) ^ 2 / 4 = 16 := by rw [h8]; decide
          rw [hk]
          exact strong_colorable_16_of_side_three_and_oreDegree_le_eight.{0, _}
            (strong_colorable_three_mul_of_maxDegree_le_three_and_q_le_five.{0} 5 (by decide) (by decide))
            G hside (by omega)
        · have h12 : 12 ≤ oreDegree G := by omega
          exact strong_colorable_of_side_three_and_oreDegree_ge_twelve.{0, _}
            strong_colorable_four_mul_of_maxDegree_le_three.{0} G hside h12

/-- Core reduction for general bipartite graphs of Ore-degree at most `7` to induced bipartite
cores satisfying `2 ≤ H.degree w ≤ 4`. -/
theorem strong_colorable_12_of_oreDegree_le_seven_core
    {V : Type*} [Fintype V]
    (h_core : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.IsBipartite → oreDegree H ≤ 7 →
      (∀ w : W, 2 ≤ H.degree w ∧ H.degree w ≤ 4) →
      ∃ c : H.edgeFinset → Fin 12, IsStrongEdgeColoring H 12 c)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (hore : oreDegree G ≤ 7) :
    ∃ c : G.edgeFinset → Fin 12, IsStrongEdgeColoring G 12 c :=
  strong_colorable_12_of_oreDegree_le_seven_core_proof h_core G hbip hore

/-- Attainment of `θ ^ 2 / 4` across all `2 ≤ θ` via balanced complete bipartite graphs on
`Fin θ` ([arXiv:2612.15484v1](https://arxiv.org/abs/2612.15484v1), Eq. 1.1). -/
theorem exists_bipartite_sharpness (θ : ℕ) (hθ : 2 ≤ θ) :
    ∃ (G : SimpleGraph (Fin θ)) (_ : DecidableRel G.Adj),
      G.IsBipartite ∧
      HasSideBoundedBipartition G (θ / 2) ∧
      oreDegree G = θ ∧
      ∀ k < θ ^ 2 / 4,
        ¬ ∃ c : G.edgeFinset → Fin k, IsStrongEdgeColoring G k c :=
  exists_bipartite_sharpness_proof θ hθ

end BipartiteStrongEdge
