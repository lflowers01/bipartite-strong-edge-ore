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

/-!
# Complete-Bipartite Sharpness and Companion Theorems (`arXiv:2612.15484`)

Formalizes:
1. `exists_bipartite_sharpness_proof`: balanced complete bipartite graph `K_{⌊θ/2⌋, ⌈θ/2⌉}` on
   `Fin θ` for all `2 ≤ θ`, certifying exactness of `θ ^ 2 / 4`.
2. `adnan_wang_of_min_part_card_le_three`: unconditional proof of Conjecture 1.1 when one
   bipartition part has cardinality `#A ≤ 3`.
3. `isStrongEdgeColoring_iff_inducedMatching`: characterization of strong edge colorings by
   induced-matching color classes.
-/

public section

namespace BipartiteStrongEdge

open Finset SimpleGraph

/-- Balanced complete bipartite graph on `Fin θ` joining `{i | θ / 2 ≤ i.1}` to
`{i | i.1 < θ / 2}`. -/
@[expose] def balancedCompleteBipartite (θ : ℕ) : SimpleGraph (Fin θ) where
  Adj i j := (i.1 < θ / 2 ∧ θ / 2 ≤ j.1) ∨ (θ / 2 ≤ i.1 ∧ j.1 < θ / 2)
  symm := ⟨fun _ _ h => h.symm.imp And.symm And.symm⟩
  loopless := ⟨fun i h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

instance instDecidableRelBalancedCompleteBipartite (θ : ℕ) :
    DecidableRel (balancedCompleteBipartite θ).Adj :=
  fun i j => inferInstanceAs
    (Decidable ((i.1 < θ / 2 ∧ θ / 2 ≤ j.1) ∨ (θ / 2 ≤ i.1 ∧ j.1 < θ / 2)))

/-- **Headline Theorem #4 (`exists_bipartite_sharpness`)**:
For every `2 ≤ θ`, `balancedCompleteBipartite θ` on `Fin θ` is bipartite, satisfies
`HasSideBoundedBipartition G (θ / 2)` and `oreDegree G = θ`, and admits no strong `k`-edge
coloring for any `k < θ ^ 2 / 4`. -/
theorem exists_bipartite_sharpness_proof (θ : ℕ) (hθ : 2 ≤ θ) :
    ∃ (G : SimpleGraph (Fin θ)) (_ : DecidableRel G.Adj),
      G.IsBipartite ∧
      HasSideBoundedBipartition G (θ / 2) ∧
      oreDegree G = θ ∧
      ∀ k < θ ^ 2 / 4,
        ¬ ∃ c : G.edgeFinset → Fin k, IsStrongEdgeColoring G k c := by
  let p : ℕ := θ / 2
  have hp_pos : 1 ≤ p := by dsimp [p]; omega
  have hp_lt : p < θ := by dsimp [p]; omega
  let G := balancedCompleteBipartite θ
  let A : Finset (Fin θ) := univ.filter (fun i : Fin θ => p ≤ i.1)
  let B : Finset (Fin θ) := univ.filter (fun i : Fin θ => i.1 < p)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have h1 := (mem_filter.mp hiA).2
    have h2 := (mem_filter.mp hiB).2
    omega
  have hcov : ∀ v : Fin θ, v ∈ A ∨ v ∈ B := by
    intro v
    by_cases hv : p ≤ v.1
    · exact Or.inl (mem_filter.mpr ⟨mem_univ v, hv⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ v, by omega⟩)
  have hbip : ∀ u v : Fin θ, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
    intro u v huv
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inr ⟨mem_filter.mpr ⟨mem_univ u, hu⟩, mem_filter.mpr ⟨mem_univ v, hv⟩⟩
    · exact Or.inl ⟨mem_filter.mpr ⟨mem_univ u, hu⟩, mem_filter.mpr ⟨mem_univ v, hv⟩⟩
  have hcardB : #B = p := by
    rw [← card_fin p]
    refine Finset.card_bij
      (fun (i : Fin θ) (hi : i ∈ B) => (⟨i.1, (mem_filter.mp hi).2⟩ : Fin p))
      (fun _ _ => mem_univ _) ?_ ?_
    · intro i₁ _ i₂ _ h
      exact Fin.ext (congrArg (fun x : Fin p => x.1) h)
    · intro j _
      refine ⟨⟨j.1, lt_trans j.2 hp_lt⟩, mem_filter.mpr ⟨mem_univ _, j.2⟩, rfl⟩
  have hcardA : #A = θ - p := by
    have hunion : A ∪ B = univ := by
      ext v
      simp only [mem_union, mem_univ, iff_true]
      exact hcov v
    have hsum := card_union_of_disjoint hdisj
    rw [hunion, card_fin, hcardB] at hsum
    omega
  have hdegA : ∀ a ∈ A, G.degree a = p := by
    intro a ha
    have ha_ge : p ≤ a.1 := (mem_filter.mp ha).2
    have hN : G.neighborFinset a = B := by
      ext w
      simp only [mem_neighborFinset, B, mem_filter, mem_univ, true_and]
      change (a.1 < p ∧ p ≤ w.1) ∨ (p ≤ a.1 ∧ w.1 < p) ↔ w.1 < p
      omega
    rw [← card_neighborFinset_eq_degree, hN, hcardB]
  have hdegB : ∀ b ∈ B, G.degree b = θ - p := by
    intro b hb
    have hb_lt : b.1 < p := (mem_filter.mp hb).2
    have hN : G.neighborFinset b = A := by
      ext w
      simp only [mem_neighborFinset, A, mem_filter, mem_univ, true_and]
      change (b.1 < p ∧ p ≤ w.1) ∨ (p ≤ b.1 ∧ w.1 < p) ↔ p ≤ w.1
      omega
    rw [← card_neighborFinset_eq_degree, hN, hcardA]
  have hside : HasSideBoundedBipartition G p :=
    ⟨A, B, hdisj, hcov, hbip, fun a ha => (hdegA a ha).le⟩
  have hore : oreDegree G = θ := by
    apply le_antisymm
    · unfold oreDegree
      refine Finset.sup_le (fun e he => ?_)
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := mem_edgeFinset.mp he
        rcases hbip u v huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
        · change G.degree u + G.degree v ≤ θ
          rw [hdegA u huA, hdegB v hvB]
          omega
        · change G.degree u + G.degree v ≤ θ
          rw [hdegB u huB, hdegA v hvA]
          omega
    · let a₀ : Fin θ := ⟨p, hp_lt⟩
      let b₀ : Fin θ := ⟨0, by omega⟩
      have hadj₀ : G.Adj a₀ b₀ := Or.inr ⟨le_refl p, hp_pos⟩
      have ha₀ : a₀ ∈ A := mem_filter.mpr ⟨mem_univ a₀, le_refl p⟩
      have hb₀ : b₀ ∈ B := mem_filter.mpr ⟨mem_univ b₀, hp_pos⟩
      have hle := degree_add_degree_le_oreDegree G hadj₀
      rw [hdegA a₀ ha₀, hdegB b₀ hb₀] at hle
      omega
  have hbw : G.IsBipartiteWith (A : Set (Fin θ)) (B : Set (Fin θ)) :=
    ⟨Finset.disjoint_coe.mpr hdisj, fun u v huv => hbip u v huv⟩
  have hcardE : #G.edgeFinset = θ ^ 2 / 4 := by
    have hsumE := G.isBipartiteWith_sum_degrees_eq_card_edges (s := A) (t := B) hbw
    have hsum_val : ∑ v ∈ A, G.degree v = (θ - p) * p := by
      calc ∑ v ∈ A, G.degree v
          = ∑ _v ∈ A, p := Finset.sum_congr rfl hdegA
        _ = #A * p := by simp
        _ = (θ - p) * p := by rw [hcardA]
    rw [← hsumE, hsum_val]
    dsimp [p]
    rcases Nat.even_or_odd θ with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : (m + m) / 2 = m := by omega
      have hsub : m + m - m = m := by omega
      have hdbl : m + m = 2 * m := by omega
      rw [h1, hsub, hdbl, two_mul_sq m]
      omega
    · have h1 : (2 * m + 1) / 2 = m := by omega
      have hsub : 2 * m + 1 - m = m + 1 := by omega
      rw [h1, hsub, two_mul_add_one_sq m]
      have hexp : (m + 1) * m = m * m + m := by rw [Nat.add_mul, Nat.one_mul]
      rw [hexp]
      omega
  have hclique : ∀ e₁ e₂ : G.edgeFinset, e₁ ≠ e₂ → EdgesConflict G e₁.1 e₂.1 := by
    intro e₁ e₂ hne
    have hex : ∀ e : G.edgeFinset, ∃ a b, a ∈ A ∧ b ∈ B ∧ e.1 = s(a, b) := by
      intro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases hbip u v (mem_edgeFinset.mp he) with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
        · exact ⟨u, v, huA, hvB, rfl⟩
        · exact ⟨v, u, hvA, huB, Sym2.eq_swap⟩
    obtain ⟨a₁, b₁, ha₁, _, he₁⟩ := hex e₁
    obtain ⟨a₂, b₂, _, hb₂, he₂⟩ := hex e₂
    refine ⟨fun h => hne (Subtype.ext h), a₁, he₁ ▸ Sym2.mem_mk_left a₁ b₁,
      b₂, he₂ ▸ Sym2.mem_mk_right a₂ b₂, Or.inr ?_⟩
    exact Or.inr ⟨(mem_filter.mp ha₁).2, (mem_filter.mp hb₂).2⟩
  refine ⟨G, inferInstance, hside.isBipartite, hside, hore, fun k hk ⟨c, hc⟩ => ?_⟩
  have hinj : Function.Injective c := by
    intro e₁ e₂ heq
    by_contra hne
    exact hc e₁ e₂ (hclique e₁ e₂ hne) heq
  have hcard_le : Fintype.card G.edgeFinset ≤ Fintype.card (Fin k) :=
    Fintype.card_le_of_injective c hinj
  rw [Fintype.card_coe, hcardE, Fintype.card_fin] at hcard_le
  omega

/-- **Companion (`#A ≤ 3`)**: Conjecture 1.1 holds unconditionally whenever one part of the
bipartition has at most `3` vertices. -/
theorem adnan_wang_of_min_part_card_le_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hdisj : Disjoint A B) (hcov : ∀ v : V, v ∈ A ∨ v ∈ B)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hcardA : #A ≤ 3) :
    ∃ c : G.edgeFinset → Fin ((oreDegree G) ^ 2 / 4),
      IsStrongEdgeColoring G ((oreDegree G) ^ 2 / 4) c := by
  classical
  have hbw : G.IsBipartiteWith (A : Set V) (B : Set V) :=
    ⟨Finset.disjoint_coe.mpr hdisj, fun u v huv => hbip u v huv⟩
  by_cases hB2 : ∀ b ∈ B, G.degree b ≤ 2
  · have hside2 : HasSideBoundedBipartition G 2 := by
      refine ⟨B, A, hdisj.symm, fun v => (hcov v).symm, ?_, hB2⟩
      intro u v huv
      exact (hbip u v huv).symm
    exact adnan_wang_of_min_part_maxDegree_le_two_proof G hside2
  · push Not at hB2
    obtain ⟨b₀, hb₀B, hb₀_gt2⟩ := hB2
    have hb₀_leA : G.degree b₀ ≤ #A := G.isBipartiteWith_degree_le' (s := A) (t := B) hbw hb₀B
    have hb₀_eq3 : G.degree b₀ = 3 := by omega
    have hcardA_eq3 : #A = 3 := by omega
    have hNb₀_eq_A : G.neighborFinset b₀ = A := by
      apply eq_of_subset_of_card_le
      · exact G.isBipartiteWith_neighborFinset_subset' (s := A) (t := B) hbw hb₀B
      · rw [card_neighborFinset_eq_degree, hb₀_eq3, hcardA_eq3]
    have hA_deg : ∀ a ∈ A, G.degree a ≤ oreDegree G - 3 := by
      intro a ha
      have hadj : G.Adj b₀ a := (G.mem_neighborFinset b₀ a).mp (hNb₀_eq_A.symm ▸ ha)
      have hsum := degree_add_degree_le_oreDegree G hadj
      omega
    have h3_le_ore : 3 ≤ oreDegree G := by
      obtain ⟨a₀, ha₀⟩ : A.Nonempty := card_pos.mp (by omega)
      have hadj : G.Adj b₀ a₀ := (G.mem_neighborFinset b₀ a₀).mp (hNb₀_eq_A.symm ▸ ha₀)
      have hsum := degree_add_degree_le_oreDegree G hadj
      have ha₀_pos := hadj.degree_pos_right
      omega
    have hcardE_le : #G.edgeFinset ≤ 3 * (oreDegree G - 3) := by
      rw [← G.isBipartiteWith_sum_degrees_eq_card_edges (s := A) (t := B) hbw]
      calc ∑ a ∈ A, G.degree a
          ≤ ∑ _a ∈ A, (oreDegree G - 3) := Finset.sum_le_sum hA_deg
        _ = #A * (oreDegree G - 3) := by simp
        _ = 3 * (oreDegree G - 3) := by rw [hcardA_eq3]
    set θ : ℕ := oreDegree G
    have h3θ_le : 3 * (θ - 3) ≤ θ ^ 2 / 4 := by
      by_cases hθ5 : θ ≤ 5
      · have h3 : θ = 3 ∨ θ = 4 ∨ θ = 5 := by omega
        rcases h3 with h | h | h <;> rw [h] <;> decide
      · set d : ℕ := θ - 6
        have hθ_eq : θ = d + 6 := by omega
        rw [hθ_eq]
        have hexp : (d + 6) ^ 2 = d * d + 12 * d + 36 := by
          rw [pow_two, Nat.add_mul, Nat.mul_add]
          omega
        rw [hexp]
        omega
    exact strong_colorable_of_card_edgeFinset_le G (hcardE_le.trans h3θ_le)

/-- **Induced-Matching Characterization**: `IsStrongEdgeColoring G k c` holds if and only if in
every color class `i : Fin k`, distinct edges share no endpoint and have no `G`-edge joining an
endpoint of one to an endpoint of the other. -/
theorem isStrongEdgeColoring_iff_inducedMatching {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (c : G.edgeFinset → Fin k) :
    IsStrongEdgeColoring G k c ↔
      ∀ (i : Fin k) (e₁ e₂ : G.edgeFinset),
        c e₁ = i → c e₂ = i → e₁ ≠ e₂ →
        (∀ u, ¬ (u ∈ e₁.1 ∧ u ∈ e₂.1)) ∧
        (∀ u ∈ e₁.1, ∀ v ∈ e₂.1, ¬ G.Adj u v) := by
  constructor
  · intro hc i e₁ e₂ hc₁ hc₂ hne
    have hnot : ¬ EdgesConflict G e₁.1 e₂.1 := fun hconf =>
      hc e₁ e₂ hconf (hc₁.trans hc₂.symm)
    have hne_val : e₁.1 ≠ e₂.1 := fun h => hne (Subtype.ext h)
    refine ⟨fun u ⟨hu₁, hu₂⟩ => hnot ⟨hne_val, u, hu₁, u, hu₂, Or.inl rfl⟩,
      fun u hu₁ v hv₂ hadj => hnot ⟨hne_val, u, hu₁, v, hv₂, Or.inr hadj⟩⟩
  · intro hind e₁ e₂ ⟨hne_val, u, hu₁, v, hv₂, huv⟩ heq
    have hne : e₁ ≠ e₂ := fun h => hne_val (congrArg Subtype.val h)
    rcases hind (c e₁) e₁ e₂ rfl heq.symm hne with ⟨hdisj_end, hno_adj⟩
    rcases huv with rfl | hadj
    · exact hdisj_end u ⟨hu₁, hv₂⟩
    · exact hno_adj u hu₁ v hv₂ hadj

end BipartiteStrongEdge
