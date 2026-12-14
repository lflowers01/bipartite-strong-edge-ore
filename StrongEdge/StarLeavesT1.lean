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
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.Hall.Finite

/-!
# Star-with-Leaves Core Reductions (`Theorem T1` and `Theorem T1'`)

Proves:
1. `strong_colorable_12_of_oreDegree_le_seven_core_proof`: reduces strong `12`-edge-coloring of
   any finite bipartite graph with `oreDegree G ≤ 7` to induced bipartite cores in `Type 0` with
   `2 ≤ H.degree w ≤ 4`, eliminating isolated vertices, leaves, and all degree-`5` stars.
2. `strong_colorable_12_of_side_three_and_oreDegree_le_seven`: reduces `HasSideBoundedBipartition
   G 3` with `oreDegree G ≤ 7` to `(3, 4)`-bounded bipartite graphs.
3. `strong_colorable_9_of_side_three_and_oreDegree_le_six`: reduces `HasSideBoundedBipartition
   G 3` with `oreDegree G ≤ 6` to `(3, 3)`-bounded bipartite graphs via the `4`-leaf analogue.
-/

public section

open Finset

namespace BipartiteStrongEdge

/-! ### Combinatorial & Finset Helpers -/

private lemma card_sub_le_card_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    #A - #B ≤ #(A \ B) := by
  have h1 : #A ≤ #(A \ B) + #B := by
    calc #A ≤ #(A \ B ∪ B) := Finset.card_le_card fun x hx => by
          by_cases hB : x ∈ B <;> simp [hx, hB]
      _ ≤ #(A \ B) + #B := Finset.card_union_le _ _
  omega

private lemma sdiff_inter_subset_union_sdiff {α : Type*} [DecidableEq α]
    (P S₁ S₂ : Finset α) : P \ (S₁ ∩ S₂) ⊆ (P \ S₁) ∪ (P \ S₂) := by
  intro c hc
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] at hc ⊢
  by_cases h1 : c ∈ S₁
  · exact Or.inr ⟨hc.1, fun h2 => hc.2 ⟨h1, h2⟩⟩
  · exact Or.inl ⟨hc.1, h1⟩

private lemma nonempty_inter_of_card_gt {α : Type*} [DecidableEq α]
    {U A B : Finset α} (hAU : A ⊆ U) (hBU : B ⊆ U) (h : #U < #A + #B) :
    (A ∩ B).Nonempty := by
  by_contra h_empty
  rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at h_empty
  have hle : #(A ∪ B) ≤ #U := Finset.card_le_card (Finset.union_subset hAU hBU)
  rw [Finset.card_union_of_disjoint h_empty] at hle
  omega

private lemma exists_pair_inter_of_sum_card_gt {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {R : Finset ι} {U : Finset α} {M : ι → Finset α}
    (hU : ∀ r ∈ R, M r ⊆ U) (hsum : #U < ∑ r ∈ R, #(M r)) :
    ∃ r₁ ∈ R, ∃ r₂ ∈ R, r₁ ≠ r₂ ∧ (M r₁ ∩ M r₂).Nonempty := by
  by_contra hall
  push Not at hall
  have hdisj : (R : Set ι).PairwiseDisjoint M := fun r₁ hr₁ r₂ hr₂ hne =>
    Finset.disjoint_iff_inter_eq_empty.mpr (hall r₁ hr₁ r₂ hr₂ hne)
  have hle : #(R.biUnion M) ≤ #U := Finset.card_le_card (Finset.biUnion_subset.mpr hU)
  rw [Finset.card_biUnion hdisj] at hle
  omega

private lemma sum_ite_one_zero {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] : (∑ x ∈ s, if p x then 1 else 0) = #(s.filter p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    split_ifs with hp
    · rw [Finset.card_insert_of_notMem (by simp [ha]), ih, Nat.add_comm]
    · rw [Nat.zero_add]; exact ih

private lemma exists_three_hit_of_sum_gt_two_mul {α : Type*} [DecidableEq α]
    {U : Finset α} {M : Fin 5 → Finset α}
    (hU : ∀ i, M i ⊆ U) (hsum : 2 * #U < ∑ i : Fin 5, #(M i)) :
    ∃ c ∈ U, 3 ≤ #{i : Fin 5 | c ∈ M i} := by
  by_contra hlt
  push Not at hlt
  have h1 : ∀ i : Fin 5, #(M i) = ∑ c ∈ U, if c ∈ M i then 1 else 0 := fun i => by
    rw [sum_ite_one_zero]
    congr 1
    ext c
    simp only [Finset.mem_filter]
    exact ⟨fun hc => ⟨hU i hc, hc⟩, fun h => h.2⟩
  have hswap : ∑ i : Fin 5, #(M i) = ∑ c ∈ U, #{i : Fin 5 | c ∈ M i} := by
    calc ∑ i : Fin 5, #(M i)
      _ = ∑ i : Fin 5, ∑ c ∈ U, (if c ∈ M i then 1 else 0) := Finset.sum_congr rfl fun i _ => h1 i
      _ = ∑ c ∈ U, ∑ i : Fin 5, (if c ∈ M i then 1 else 0) := Finset.sum_comm
      _ = ∑ c ∈ U, #{i : Fin 5 | c ∈ M i} :=
          Finset.sum_congr rfl fun c _ => sum_ite_one_zero Finset.univ (fun i => c ∈ M i)
  have hle : ∑ c ∈ U, #{i : Fin 5 | c ∈ M i} ≤ ∑ _c ∈ U, 2 :=
    Finset.sum_le_sum fun c hc => Nat.le_of_lt_succ (hlt c hc)
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm] at hle
  omega

private lemma pair_hit_of_inter {α : Type*} [DecidableEq α]
    {U A B C D : Finset α} (hAU : A ⊆ U) (hCU : C ⊆ U) (hDU : D ⊆ U)
    (hU : #U ≤ 6) (hC : 3 ≤ #C) (hD : 3 ≤ #D) (hAB : (A ∩ B).Nonempty) :
    ∃ c₁ c₂ : α, (c₁ ∈ A ∨ c₂ ∈ A) ∧ (c₁ ∈ B ∨ c₂ ∈ B) ∧
      (c₁ ∈ C ∨ c₂ ∈ C) ∧ (c₁ ∈ D ∨ c₂ ∈ D) := by
  rcases hAB with ⟨c₁, hc₁⟩
  rcases Finset.mem_inter.mp hc₁ with ⟨hcA, hcB⟩
  by_cases hC1 : c₁ ∈ C
  · obtain ⟨c₂, hc₂⟩ : D.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨c₁, c₂, Or.inl hcA, Or.inl hcB, Or.inl hC1, Or.inr hc₂⟩
  by_cases hD1 : c₁ ∈ D
  · obtain ⟨c₂, hc₂⟩ : C.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨c₁, c₂, Or.inl hcA, Or.inl hcB, Or.inr hc₂, Or.inl hD1⟩
  have hC_er : C ⊆ U.erase c₁ := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => hC1 (h ▸ hx), hCU hx⟩
  have hD_er : D ⊆ U.erase c₁ := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => hD1 (h ▸ hx), hDU hx⟩
  have her_card : #(U.erase c₁) ≤ 5 := by
    have := Finset.card_erase_of_mem (hAU hcA)
    omega
  obtain ⟨c₂, hc₂⟩ := nonempty_inter_of_card_gt hC_er hD_er (by omega)
  rcases Finset.mem_inter.mp hc₂ with ⟨hcC, hcD⟩
  exact ⟨c₁, c₂, Or.inl hcA, Or.inl hcB, Or.inr hcC, Or.inr hcD⟩

private lemma exists_two_transversal_of_card_le_six {α : Type*} [DecidableEq α]
    {U : Finset α} {M : Fin 4 → Finset α}
    (hU_sub : ∀ i, M i ⊆ U) (hU : #U ≤ 6) (hcard : ∀ i, 3 ≤ #(M i)) :
    ∃ c₁ c₂ : α, ∀ i : Fin 4, c₁ ∈ M i ∨ c₂ ∈ M i := by
  have h012 : #U < ∑ i ∈ ({0, 1, 2} : Finset (Fin 4)), #(M i) := by
    have h0 := hcard 0; have h1 := hcard 1; have h2 := hcard 2
    have hsum : ∑ i ∈ ({0, 1, 2} : Finset (Fin 4)), #(M i) = #(M 0) + (#(M 1) + #(M 2)) := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  obtain ⟨r₁, hr₁, r₂, hr₂, hne, hinter⟩ :=
    exists_pair_inter_of_sum_card_gt (fun r _ => hU_sub r) h012
  have h_cases : (r₁ = 0 ∧ r₂ = 1) ∨ (r₁ = 1 ∧ r₂ = 0) ∨ (r₁ = 0 ∧ r₂ = 2) ∨
      (r₁ = 2 ∧ r₂ = 0) ∨ (r₁ = 1 ∧ r₂ = 2) ∨ (r₁ = 2 ∧ r₂ = 1) := by
    fin_cases r₁ <;> fin_cases r₂ <;> simp_all
  have wrap : ∀ a b c d : Fin 4, ({a, b, c, d} : Finset (Fin 4)) = Finset.univ →
      (M a ∩ M b).Nonempty → ∃ c₁ c₂ : α, ∀ i : Fin 4, c₁ ∈ M i ∨ c₂ ∈ M i := by
    intro a b c d huniv hab
    obtain ⟨c₁, c₂, ha, hb, hc, hd⟩ := pair_hit_of_inter (hU_sub a) (hU_sub c) (hU_sub d)
      hU (hcard c) (hcard d) hab
    refine ⟨c₁, c₂, fun i => ?_⟩
    have hi : i ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> assumption
  rcases h_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact wrap 0 1 2 3 (by decide) hinter
  · exact wrap 1 0 2 3 (by decide) hinter
  · exact wrap 0 2 1 3 (by decide) hinter
  · exact wrap 2 0 1 3 (by decide) hinter
  · exact wrap 1 2 0 3 (by decide) hinter
  · exact wrap 2 1 0 3 (by decide) hinter

private lemma card_image_le_sub_one_of_eq {d : ℕ} {α : Type*} [DecidableEq α]
    (cf : Fin d → α) {i₁ i₂ : Fin d} (hne : i₁ ≠ i₂) (heq : cf i₁ = cf i₂) :
    #(Finset.univ.image cf) ≤ d - 1 := by
  have hsub : Finset.univ.image cf ⊆ (Finset.univ.erase i₁).image cf := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
    by_cases hj : j = i₁
    · subst hj
      exact Finset.mem_image.mpr ⟨i₂, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩,
        heq.symm⟩
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩
  calc #(Finset.univ.image cf)
    _ ≤ #((Finset.univ.erase i₁).image cf) := Finset.card_le_card hsub
    _ ≤ #(Finset.univ.erase i₁) := Finset.card_image_le
    _ = d - 1 := by simp [Finset.card_erase_of_mem]

private lemma extend_partial_fiber_coloring {d K : ℕ} {β : Type*} [DecidableEq β]
    (b' : Fin d → β) (M : Fin d → Finset (Fin K))
    (P : Finset (Fin d)) (cf₀ : Fin d → Fin K)
    (hP_mem : ∀ i ∈ P, cf₀ i ∈ M i)
    (hP_inj : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → b' i = b' j → cf₀ i ≠ cf₀ j)
    (hM_card : ∀ i, #{j : Fin d | b' j = b' i} ≤ #(M i)) :
    ∃ cf : Fin d → Fin K,
      (∀ i ∈ P, cf i = cf₀ i) ∧
      (∀ i, cf i ∈ M i) ∧
      (∀ i j, i ≠ j → b' i = b' j → cf i ≠ cf j) := by
  generalize hrem : #(Finset.univ \ P) = rem
  induction rem generalizing P cf₀ with
  | zero =>
    have huniv : ∀ i : Fin d, i ∈ P := by
      intro i
      by_contra hi
      have hpos : 0 < #(Finset.univ \ P) :=
        Finset.card_pos.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
      omega
    exact ⟨cf₀, fun _ _ => rfl, fun i => hP_mem i (huniv i),
      fun i j hne hb => hP_inj i (huniv i) j (huniv j) hne hb⟩
  | succ rem ih =>
    obtain ⟨i₀, hi₀⟩ : (Finset.univ \ P).Nonempty := Finset.card_pos.mp (by omega)
    have hi₀P : i₀ ∉ P := (Finset.mem_sdiff.mp hi₀).2
    let Pfib : Finset (Fin d) := P.filter (fun j => b' j = b' i₀)
    let used : Finset (Fin K) := Pfib.image cf₀
    have hsub : Pfib ⊆ ({j : Fin d | b' j = b' i₀} : Finset (Fin d)).erase i₀ := by
      intro j hj
      simp only [Pfib, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨fun h => hi₀P (h ▸ hj.1), hj.2⟩
    have hi₀_fib : i₀ ∈ ({j : Fin d | b' j = b' i₀} : Finset (Fin d)) := by simp
    have hused_lt : #used < #(M i₀) := by
      have h1 : #used ≤ #Pfib := Finset.card_image_le
      have h2 : #Pfib ≤ #(({j : Fin d | b' j = b' i₀} : Finset (Fin d)).erase i₀) :=
        Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hi₀_fib] at h2
      have h3 := hM_card i₀
      have h4 : 1 ≤ #{j : Fin d | b' j = b' i₀} := Finset.card_pos.mpr ⟨i₀, hi₀_fib⟩
      omega
    obtain ⟨c_new, hc_new⟩ : (M i₀ \ used).Nonempty := by
      have := card_sub_le_card_sdiff (M i₀) used
      exact Finset.card_pos.mp (by omega)
    rcases Finset.mem_sdiff.mp hc_new with ⟨hc_M, hc_not_used⟩
    let P₁ : Finset (Fin d) := insert i₀ P
    let cf₁ : Fin d → Fin K := Function.update cf₀ i₀ c_new
    have hrem₁ : #(Finset.univ \ P₁) = rem := by
      have heq : Finset.univ \ P₁ = (Finset.univ \ P).erase i₀ := by
        ext j; simp [P₁]
      rw [heq, Finset.card_erase_of_mem hi₀]
      omega
    have hP₁_mem : ∀ i ∈ P₁, cf₁ i ∈ M i := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiP
      · simpa [cf₁] using hc_M
      · have hne : i ≠ i₀ := fun h => hi₀P (h ▸ hiP)
        simpa [cf₁, Function.update_of_ne hne] using hP_mem i hiP
    have hP₁_inj : ∀ i ∈ P₁, ∀ j ∈ P₁, i ≠ j → b' i = b' j → cf₁ i ≠ cf₁ j := by
      intro i hi j hj hne hb
      rcases Finset.mem_insert.mp hi with rfl | hiP <;>
        rcases Finset.mem_insert.mp hj with rfl | hjP
      · exact (hne rfl).elim
      · simp only [cf₁, Function.update_self, Function.update_of_ne hne.symm]
        intro heq
        apply hc_not_used
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hjP, hb.symm⟩, heq.symm⟩
      · simp only [cf₁, Function.update_self, Function.update_of_ne hne]
        intro heq
        apply hc_not_used
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiP, hb⟩, heq⟩
      · have hi0 : i ≠ i₀ := fun h => hi₀P (h ▸ hiP)
        have hj0 : j ≠ i₀ := fun h => hi₀P (h ▸ hjP)
        simpa [cf₁, Function.update_of_ne hi0, Function.update_of_ne hj0] using
          hP_inj i hiP j hjP hne hb
    obtain ⟨cf, hcf_ext, hcf_M, hcf_inj⟩ := ih P₁ cf₁ hP₁_mem hP₁_inj hrem₁
    refine ⟨cf, fun i hi => ?_, hcf_M, hcf_inj⟩
    rw [hcf_ext i (Finset.mem_insert_of_mem hi)]
    have hne : i ≠ i₀ := fun h => hi₀P (h ▸ hi)
    simp [cf₁, Function.update_of_ne hne]

private lemma fiber_reps_partition {d : ℕ} {β : Type*} [DecidableEq β] (b' : Fin d → β) :
    let reps : Finset (Fin d) := Finset.univ.filter (fun r => ∀ j : Fin d, b' j = b' r → r ≤ j)
    (∀ r₁ ∈ reps, ∀ r₂ ∈ reps, r₁ ≠ r₂ → b' r₁ ≠ b' r₂) ∧
      ∑ r ∈ reps, #{j : Fin d | b' j = b' r} = d := by
  intro reps
  have hne_b : ∀ r₁ ∈ reps, ∀ r₂ ∈ reps, r₁ ≠ r₂ → b' r₁ ≠ b' r₂ := by
    intro r₁ hr₁ r₂ hr₂ hne hb
    have h1 := (Finset.mem_filter.mp hr₁).2 r₂ hb.symm
    have h2 := (Finset.mem_filter.mp hr₂).2 r₁ hb
    exact hne (le_antisymm h1 h2)
  refine ⟨hne_b, ?_⟩
  have hdisj : (reps : Set (Fin d)).PairwiseDisjoint
      (fun r => ({j : Fin d | b' j = b' r} : Finset (Fin d))) := by
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact hne_b r₁ hr₁ r₂ hr₂ hne (hj₁.symm.trans hj₂)
  have huniv : reps.biUnion (fun r => ({j : Fin d | b' j = b' r} : Finset (Fin d))) =
      Finset.univ := by
    ext j
    simp only [reps, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    let F : Finset (Fin d) := {k : Fin d | b' k = b' j}
    have hF_ne : F.Nonempty := ⟨j, by simp [F]⟩
    let r₀ := F.min' hF_ne
    have hr₀_mem : r₀ ∈ F := Finset.min'_mem F hF_ne
    have hr₀_eq : b' r₀ = b' j := (Finset.mem_filter.mp hr₀_mem).2
    refine ⟨r₀, fun k hk => ?_, hr₀_eq.symm⟩
    exact Finset.min'_le F k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.trans hr₀_eq⟩)
  have hcard := congrArg Finset.card huniv
  rw [Finset.card_biUnion hdisj, Finset.card_fin] at hcard
  exact hcard

private lemma all_inter_ge_imp_eq_and_inj {d : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (b' : Fin (d + 2) → β) (r : Fin (d + 2) → ℕ) (S : Fin (d + 2) → Finset α)
    (hr_m : ∀ i, r i + #{j : Fin (d + 2) | b' j = b' i} ≤ d + 2)
    (hS_r : ∀ i, #(S i) ≤ r i)
    (hall : ∀ i₁ i₂ : Fin (d + 2), d + 1 ≤ #(S i₁ ∩ S i₂)) :
    (∀ i, #{j : Fin (d + 2) | b' j = b' i} = 1 ∧ r i = d + 1 ∧ S i = S 0) ∧
      #(S 0) = d + 1 ∧ Function.Injective b' := by
  have h_each : ∀ i : Fin (d + 2),
      #{j : Fin (d + 2) | b' j = b' i} = 1 ∧ r i = d + 1 ∧ #(S i) = d + 1 := by
    intro i
    have h1 : d + 1 ≤ #(S i) := by simpa using hall i i
    have h2 := hS_r i
    have h3 := hr_m i
    have h4 : 1 ≤ #{j : Fin (d + 2) | b' j = b' i} :=
      Finset.card_pos.mpr ⟨i, by simp⟩
    omega
  have h_eq : ∀ i : Fin (d + 2), S i = S 0 := by
    intro i
    have hsub1 : S 0 ∩ S i ⊆ S i := Finset.inter_subset_right
    have hsub0 : S 0 ∩ S i ⊆ S 0 := Finset.inter_subset_left
    have hi_eq : S 0 ∩ S i = S i :=
      Finset.eq_of_subset_of_card_le hsub1 (by rw [(h_each i).2.2]; exact hall 0 i)
    have h0_eq : S 0 ∩ S i = S 0 :=
      Finset.eq_of_subset_of_card_le hsub0 (by rw [(h_each 0).2.2]; exact hall 0 i)
    exact hi_eq.symm.trans h0_eq
  have hinj : Function.Injective b' := by
    intro i k hik
    have hcard1 : #{j : Fin (d + 2) | b' j = b' i} ≤ 1 := by rw [(h_each i).1]
    exact Finset.card_le_one.mp hcard1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
      k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hik.symm⟩)
  exact ⟨fun i => ⟨(h_each i).1, (h_each i).2.1, h_eq i⟩, (h_each 0).2.2, hinj⟩

/-! ### Combinatorial Star-Leaves Extensions (`d = 5, K = 12` and `d = 4, K = 9`) -/

private lemma hall_of_fiber_ge_three {d K : ℕ} {β : Type*} [DecidableEq β]
    (b' : Fin d → β) (r : Fin d → ℕ) (S : Fin d → Finset (Fin K))
    (C_f : Finset (Fin K)) (i₀ : Fin d)
    (hCf : #C_f ≤ d)
    (hm3 : 3 ≤ #{j : Fin d | b' j = b' i₀})
    (hr_m : ∀ i, r i + #{j : Fin d | b' j = b' i} ≤ d)
    (hr_eq : ∀ i j, b' i = b' j → r i = r j)
    (hS_r : ∀ i, #(S i) ≤ r i)
    (hKd : 3 * d - 3 ≤ K) :
    ∀ I : Finset (Fin d), #I ≤ #(I.biUnion (fun i => (Finset.univ \ C_f) \ S i)) := by
  intro I
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · simp
  let F : Finset (Fin d) := {j : Fin d | b' j = b' i₀}
  have hd3 : 3 ≤ d := by
    have hF_le : #F ≤ #(Finset.univ : Finset (Fin d)) := Finset.card_le_univ F
    rw [Finset.card_fin] at hF_le
    change 3 ≤ #F at hm3
    omega
  have hP_ge : K - d ≤ #(Finset.univ \ C_f) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C_f), Finset.card_fin]
    omega
  by_cases hIF : (I ∩ F).Nonempty
  · rcases hIF with ⟨j, hj⟩
    rcases Finset.mem_inter.mp hj with ⟨hjI, hjF⟩
    have hbj : b' j = b' i₀ := (Finset.mem_filter.mp hjF).2
    have hrj : r j ≤ d - 3 := by
      have := hr_m i₀
      rw [← hr_eq j i₀ hbj] at this
      omega
    have hLj : d ≤ #((Finset.univ \ C_f) \ S j) := by
      have h1 := card_sub_le_card_sdiff (Finset.univ \ C_f) (S j)
      have h2 := hS_r j
      omega
    have hI_le : #I ≤ d := by
      calc #I ≤ #(Finset.univ : Finset (Fin d)) := Finset.card_le_univ I
        _ = d := Finset.card_fin d
    have hsub := Finset.subset_biUnion_of_mem (fun i => (Finset.univ \ C_f) \ S i) hjI
    exact le_trans hI_le (le_trans hLj (Finset.card_le_card hsub))
  · rw [Finset.not_nonempty_iff_eq_empty] at hIF
    have hI_sub : I ⊆ Finset.univ \ F := by
      intro j hj
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjF => ?_⟩
      have : j ∈ (∅ : Finset (Fin d)) := hIF ▸ Finset.mem_inter.mpr ⟨hj, hjF⟩
      exact Finset.notMem_empty j this
    have hI_card : #I ≤ d - 3 := by
      have h1 : #I ≤ #(Finset.univ \ F) := Finset.card_le_card hI_sub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_fin] at h1
      change 3 ≤ #F at hm3
      omega
    rcases hIne with ⟨j, hjI⟩
    have hrj : r j ≤ d - 1 := by
      have h1 := hr_m j
      have h2 : 1 ≤ #{k : Fin d | b' k = b' j} := Finset.card_pos.mpr ⟨j, by simp⟩
      omega
    have hLj : d - 3 ≤ #((Finset.univ \ C_f) \ S j) := by
      have h1 := card_sub_le_card_sdiff (Finset.univ \ C_f) (S j)
      have h2 := hS_r j
      omega
    have hsub := Finset.subset_biUnion_of_mem (fun i => (Finset.univ \ C_f) \ S i) hjI
    exact le_trans hI_card (le_trans hLj (Finset.card_le_card hsub))

private lemma hall_of_cf_le_pred_and_inter_le {d K : ℕ} {β : Type*} [DecidableEq β]
    (b' : Fin d → β) (r : Fin d → ℕ) (S : Fin d → Finset (Fin K))
    (C_f : Finset (Fin K)) (i₁ i₂ : Fin d)
    (hCf : #C_f ≤ d - 1)
    (hinter : #(S i₁ ∩ S i₂) ≤ d - 2)
    (hr_m : ∀ i, r i + #{j : Fin d | b' j = b' i} ≤ d)
    (hS_r : ∀ i, #(S i) ≤ r i)
    (hd2 : 2 ≤ d) (hKd : 3 * d - 3 ≤ K) :
    ∀ I : Finset (Fin d), #I ≤ #(I.biUnion (fun i => (Finset.univ \ C_f) \ S i)) := by
  intro I
  rcases I.eq_empty_or_nonempty with rfl | ⟨j, hjI⟩
  · simp
  have hP_ge : K - (d - 1) ≤ #(Finset.univ \ C_f) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C_f), Finset.card_fin]
    omega
  by_cases hI_univ : I = Finset.univ
  · subst hI_univ
    rw [Finset.card_fin]
    have hsub1 : (Finset.univ \ C_f) \ (S i₁ ∩ S i₂) ⊆
        ((Finset.univ \ C_f) \ S i₁) ∪ ((Finset.univ \ C_f) \ S i₂) :=
      sdiff_inter_subset_union_sdiff _ _ _
    have hsub2 : ((Finset.univ \ C_f) \ S i₁) ∪ ((Finset.univ \ C_f) \ S i₂) ⊆
        Finset.univ.biUnion (fun i => (Finset.univ \ C_f) \ S i) :=
      Finset.union_subset
        (Finset.subset_biUnion_of_mem (fun i => (Finset.univ \ C_f) \ S i) (Finset.mem_univ i₁))
        (Finset.subset_biUnion_of_mem (fun i => (Finset.univ \ C_f) \ S i) (Finset.mem_univ i₂))
    have hcard1 := card_sub_le_card_sdiff (Finset.univ \ C_f) (S i₁ ∩ S i₂)
    have hcard2 := Finset.card_le_card (hsub1.trans hsub2)
    omega
  · have hI_lt : #I < d := by
      have hlt : #I < #(Finset.univ : Finset (Fin d)) :=
        (Finset.card_lt_iff_ne_univ I).mpr hI_univ
      rwa [Finset.card_fin] at hlt
    have hrj : r j ≤ d - 1 := by
      have h1 := hr_m j
      have h2 : 1 ≤ #{k : Fin d | b' k = b' j} := Finset.card_pos.mpr ⟨j, by simp⟩
      omega
    have hLj := card_sub_le_card_sdiff (Finset.univ \ C_f) (S j)
    have hSj := hS_r j
    have hsub := Finset.subset_biUnion_of_mem (fun i => (Finset.univ \ C_f) \ S i) hjI
    have hcard := Finset.card_le_card hsub
    omega

private lemma comb_star_ext_deg5 {β : Type*} [DecidableEq β]
    (b' : Fin 5 → β) (r : Fin 5 → ℕ) (S M : Fin 5 → Finset (Fin 12))
    (hr_eq : ∀ i j, b' i = b' j → r i = r j)
    (hr_m : ∀ i, r i + #{j : Fin 5 | b' j = b' i} ≤ 5)
    (hS_r : ∀ i, #(S i) ≤ r i)
    (hdisj : ∀ i, Disjoint (M i) (S i))
    (hM_lb : ∀ i, 12 - r i * (7 - r i - #{j : Fin 5 | b' j = b' i}) ≤ #(M i)) :
    ∃ cf ce : Fin 5 → Fin 12,
      (∀ i, cf i ∈ M i) ∧
      (∀ i j, i ≠ j → b' i = b' j → cf i ≠ cf j) ∧
      Function.Injective ce ∧
      (∀ i, ce i ∉ S i) ∧
      (∀ i j, ce i ≠ cf j) := by
  have hM_ge_m : ∀ i : Fin 5, #{j : Fin 5 | b' j = b' i} ≤ #(M i) := by
    intro i
    have hm_pos : 1 ≤ #{j : Fin 5 | b' j = b' i} := Finset.card_pos.mpr ⟨i, by simp⟩
    have hrm := hr_m i
    have hlb := hM_lb i
    have hr_cases : r i = 0 ∨ r i = 1 ∨ r i = 2 ∨ r i = 3 ∨ r i = 4 := by omega
    rcases hr_cases with hr | hr | hr | hr | hr <;> (rw [hr] at hrm hlb; omega)
  suffices h_cf : ∃ cf : Fin 5 → Fin 12,
      (∀ i, cf i ∈ M i) ∧
      (∀ i j, i ≠ j → b' i = b' j → cf i ≠ cf j) ∧
      (∀ I : Finset (Fin 5),
        #I ≤ #(I.biUnion (fun i => (Finset.univ \ Finset.univ.image cf) \ S i))) by
    rcases h_cf with ⟨cf, hcf_M, hcf_inj, h_hall⟩
    obtain ⟨ce, hce_inj, hce_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' _).mp h_hall
    refine ⟨cf, ce, hcf_M, hcf_inj, hce_inj, fun i => ?_, fun i j => ?_⟩
    · exact (Finset.mem_sdiff.mp (hce_mem i)).2
    · have h1 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hce_mem i)).1).2
      exact fun heq => h1 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)
  by_cases hm3 : ∃ i₀ : Fin 5, 3 ≤ #{j : Fin 5 | b' j = b' i₀}
  · rcases hm3 with ⟨i₀, hi₀⟩
    obtain ⟨cf, _, hcf_M, hcf_inj⟩ := extend_partial_fiber_coloring b' M ∅ (fun _ => 0)
      (by simp) (by simp) hM_ge_m
    have hCf_le5 : #(Finset.univ.image cf) ≤ 5 :=
      le_trans Finset.card_image_le (by rw [Finset.card_fin])
    exact ⟨cf, hcf_M, hcf_inj,
      hall_of_fiber_ge_three b' r S (Finset.univ.image cf) i₀ hCf_le5 hi₀ hr_m hr_eq hS_r
        (by omega)⟩
  · push Not at hm3
    by_cases hinter : ∃ i₁ i₂ : Fin 5, #(S i₁ ∩ S i₂) ≤ 3
    · rcases hinter with ⟨i₁, i₂, hi12⟩
      have h3m : ∀ i : Fin 5, 3 * #{j : Fin 5 | b' j = b' i} ≤ #(M i) := by
        intro i
        have hm_pos : 1 ≤ #{j : Fin 5 | b' j = b' i} := Finset.card_pos.mpr ⟨i, by simp⟩
        have hm_lt := hm3 i
        have hrm := hr_m i
        have hlb := hM_lb i
        have hr_cases : r i = 0 ∨ r i = 1 ∨ r i = 2 ∨ r i = 3 ∨ r i = 4 := by omega
        rcases hr_cases with hr | hr | hr | hr | hr <;> (rw [hr] at hrm hlb; omega)
      let reps := Finset.univ.filter (fun r₀ : Fin 5 => ∀ j : Fin 5, b' j = b' r₀ → r₀ ≤ j)
      have hpart_reps := fiber_reps_partition b'
      have hne_b : ∀ r₁ ∈ reps, ∀ r₂ ∈ reps, r₁ ≠ r₂ → b' r₁ ≠ b' r₂ := hpart_reps.1
      have hsum_m : ∑ r₀ ∈ reps, #{j : Fin 5 | b' j = b' r₀} = 5 := hpart_reps.2
      have hsum_gt : #(Finset.univ : Finset (Fin 12)) < ∑ r₀ ∈ reps, #(M r₀) := by
        have hle : ∑ r₀ ∈ reps, 3 * #{j : Fin 5 | b' j = b' r₀} ≤ ∑ r₀ ∈ reps, #(M r₀) :=
          Finset.sum_le_sum fun r₀ _ => h3m r₀
        rw [← Finset.mul_sum, hsum_m] at hle
        rw [Finset.card_fin]
        omega
      obtain ⟨r₁, hr₁, r₂, hr₂, hr_ne, c, hc⟩ :=
        exists_pair_inter_of_sum_card_gt (fun _ _ => Finset.subset_univ _) hsum_gt
      rcases Finset.mem_inter.mp hc with ⟨hc1, hc2⟩
      have hb_ne : b' r₁ ≠ b' r₂ := hne_b r₁ hr₁ r₂ hr₂ hr_ne
      obtain ⟨cf, hcf_P, hcf_M, hcf_inj⟩ :=
        extend_partial_fiber_coloring b' M {r₁, r₂} (fun _ => c)
          (by intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl <;> assumption)
          (by intro i hi j hj hne hb
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
              rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
              · exact (hne rfl).elim
              · exact (hb_ne hb).elim
              · exact (hb_ne hb.symm).elim
              · exact (hne rfl).elim)
          hM_ge_m
      have hcf_eq : cf r₁ = cf r₂ := by
        rw [hcf_P r₁ (by simp), hcf_P r₂ (by simp)]
      have hCf_le : #(Finset.univ.image cf) ≤ 4 :=
        card_image_le_sub_one_of_eq cf hr_ne hcf_eq
      exact ⟨cf, hcf_M, hcf_inj,
        hall_of_cf_le_pred_and_inter_le b' r S (Finset.univ.image cf) i₁ i₂ hCf_le hi12 hr_m
          hS_r (by omega) (by omega)⟩
    · push Not at hinter
      obtain ⟨h_each, hS0_card, hinj⟩ := all_inter_ge_imp_eq_and_inj (d := 3) b' r S
        hr_m hS_r hinter
      let U₈ : Finset (Fin 12) := Finset.univ \ S 0
      have hU₈_card : #U₈ = 8 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hS0_card]
      have hM_sub : ∀ i : Fin 5, M i ⊆ U₈ := by
        intro i c hc
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, ?_⟩
        rw [← (h_each i).2.2]
        exact Finset.disjoint_left.mp (hdisj i) hc
      have hM_card4 : ∀ i : Fin 5, 4 ≤ #(M i) := by
        intro i
        have hlb := hM_lb i
        rw [(h_each i).1, (h_each i).2.1] at hlb
        omega
      have hsum20 : 2 * #U₈ < ∑ i : Fin 5, #(M i) := by
        have hle : ∑ _i : Fin 5, 4 ≤ ∑ i : Fin 5, #(M i) :=
          Finset.sum_le_sum fun i _ => hM_card4 i
        have hconst : (∑ _i : Fin 5, 4) = 20 := by decide
        omega
      obtain ⟨cStar, _, hcStar⟩ := exists_three_hit_of_sum_gt_two_mul hM_sub hsum20
      have hM_ne : ∀ i : Fin 5, (M i).Nonempty := fun i =>
        Finset.card_pos.mp (by have := hM_card4 i; omega)
      let cf : Fin 5 → Fin 12 := fun i =>
        if cStar ∈ M i then cStar else (M i).min' (hM_ne i)
      have hcf_M : ∀ i, cf i ∈ M i := by
        intro i; dsimp [cf]; split_ifs with h
        · exact h
        · exact Finset.min'_mem _ _
      have hcf_inj : ∀ i j, i ≠ j → b' i = b' j → cf i ≠ cf j :=
        fun i j hne hb => (hne (hinj hb)).elim
      let miss : Finset (Fin 5) := Finset.univ.filter (fun i => cStar ∉ M i)
      have hmiss_le : #miss ≤ 2 := by
        have hpart : #{i : Fin 5 | cStar ∈ M i} + #miss = 5 := by
          have hdisj_m : Disjoint ({i : Fin 5 | cStar ∈ M i} : Finset (Fin 5)) miss := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            exact (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi1).2
          have huniv_m : ({i : Fin 5 | cStar ∈ M i} : Finset (Fin 5)) ∪ miss = Finset.univ := by
            ext i
            simp only [miss, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              iff_true]
            exact Decidable.em (cStar ∈ M i)
          have hc := congrArg Finset.card huniv_m
          rw [Finset.card_union_of_disjoint hdisj_m, Finset.card_fin] at hc
          exact hc
        omega
      have hCf_sub : Finset.univ.image cf ⊆ insert cStar (miss.image cf) := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
        by_cases hi : cStar ∈ M i
        · simp [cf, hi]
        · exact Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩)
      have hCf_le3 : #(Finset.univ.image cf) ≤ 3 := by
        calc #(Finset.univ.image cf)
          _ ≤ #(insert cStar (miss.image cf)) := Finset.card_le_card hCf_sub
          _ ≤ 1 + #(miss.image cf) := by have := Finset.card_insert_le cStar (miss.image cf); omega
          _ ≤ 1 + #miss := Nat.add_le_add_left Finset.card_image_le 1
          _ ≤ 3 := by omega
      refine ⟨cf, hcf_M, hcf_inj, fun I => ?_⟩
      rcases I.eq_empty_or_nonempty with rfl | ⟨j, hjI⟩
      · simp
      have hP_ge9 : 9 ≤ #(Finset.univ \ Finset.univ.image cf) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
        omega
      have hSj_card : #(S j) = 4 := by rw [(h_each j).2.2, hS0_card]
      have hLj_ge5 : 5 ≤ #((Finset.univ \ Finset.univ.image cf) \ S j) := by
        have h1 := card_sub_le_card_sdiff (Finset.univ \ Finset.univ.image cf) (S j)
        rw [hSj_card] at h1
        omega
      have hI_le5 : #I ≤ 5 := by
        calc #I ≤ #(Finset.univ : Finset (Fin 5)) := Finset.card_le_univ I
          _ = 5 := Finset.card_fin 5
      have hsub := Finset.subset_biUnion_of_mem
        (fun i => (Finset.univ \ Finset.univ.image cf) \ S i) hjI
      exact le_trans hI_le5 (le_trans hLj_ge5 (Finset.card_le_card hsub))

private lemma comb_star_ext_deg4 {β : Type*} [DecidableEq β]
    (b' : Fin 4 → β) (r : Fin 4 → ℕ) (S M : Fin 4 → Finset (Fin 9))
    (hr_eq : ∀ i j, b' i = b' j → r i = r j)
    (hr_m : ∀ i, r i + #{j : Fin 4 | b' j = b' i} ≤ 4)
    (hS_r : ∀ i, #(S i) ≤ r i)
    (hdisj : ∀ i, Disjoint (M i) (S i))
    (hM_lb : ∀ i, 9 - r i * (6 - r i - #{j : Fin 4 | b' j = b' i}) ≤ #(M i)) :
    ∃ cf ce : Fin 4 → Fin 9,
      (∀ i, cf i ∈ M i) ∧
      (∀ i j, i ≠ j → b' i = b' j → cf i ≠ cf j) ∧
      Function.Injective ce ∧
      (∀ i, ce i ∉ S i) ∧
      (∀ i j, ce i ≠ cf j) := by
  have hM_ge_m : ∀ i : Fin 4, #{j : Fin 4 | b' j = b' i} ≤ #(M i) := by
    intro i
    have hm_pos : 1 ≤ #{j : Fin 4 | b' j = b' i} := Finset.card_pos.mpr ⟨i, by simp⟩
    have hrm := hr_m i
    have hlb := hM_lb i
    have hr_cases : r i = 0 ∨ r i = 1 ∨ r i = 2 ∨ r i = 3 := by omega
    rcases hr_cases with hr | hr | hr | hr <;> (rw [hr] at hrm hlb; omega)
  suffices h_cf : ∃ cf : Fin 4 → Fin 9,
      (∀ i, cf i ∈ M i) ∧
      (∀ i j, i ≠ j → b' i = b' j → cf i ≠ cf j) ∧
      (∀ I : Finset (Fin 4),
        #I ≤ #(I.biUnion (fun i => (Finset.univ \ Finset.univ.image cf) \ S i))) by
    rcases h_cf with ⟨cf, hcf_M, hcf_inj, h_hall⟩
    obtain ⟨ce, hce_inj, hce_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' _).mp h_hall
    refine ⟨cf, ce, hcf_M, hcf_inj, hce_inj, fun i => ?_, fun i j => ?_⟩
    · exact (Finset.mem_sdiff.mp (hce_mem i)).2
    · have h1 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hce_mem i)).1).2
      exact fun heq => h1 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)
  by_cases hm3 : ∃ i₀ : Fin 4, 3 ≤ #{j : Fin 4 | b' j = b' i₀}
  · rcases hm3 with ⟨i₀, hi₀⟩
    obtain ⟨cf, _, hcf_M, hcf_inj⟩ := extend_partial_fiber_coloring b' M ∅ (fun _ => 0)
      (by simp) (by simp) hM_ge_m
    have hCf_le4 : #(Finset.univ.image cf) ≤ 4 :=
      le_trans Finset.card_image_le (by rw [Finset.card_fin])
    exact ⟨cf, hcf_M, hcf_inj,
      hall_of_fiber_ge_three b' r S (Finset.univ.image cf) i₀ hCf_le4 hi₀ hr_m hr_eq hS_r
        (by omega)⟩
  · push Not at hm3
    by_cases hinter : ∃ i₁ i₂ : Fin 4, #(S i₁ ∩ S i₂) ≤ 2
    · rcases hinter with ⟨i₁, i₂, hi12⟩
      have h2m1 : ∀ i : Fin 4, 2 * #{j : Fin 4 | b' j = b' i} + 1 ≤ #(M i) := by
        intro i
        have hm_pos : 1 ≤ #{j : Fin 4 | b' j = b' i} := Finset.card_pos.mpr ⟨i, by simp⟩
        have hm_lt := hm3 i
        have hrm := hr_m i
        have hlb := hM_lb i
        have hr_cases : r i = 0 ∨ r i = 1 ∨ r i = 2 ∨ r i = 3 := by omega
        rcases hr_cases with hr | hr | hr | hr <;> (rw [hr] at hrm hlb; omega)
      let reps := Finset.univ.filter (fun r₀ : Fin 4 => ∀ j : Fin 4, b' j = b' r₀ → r₀ ≤ j)
      have hpart_reps := fiber_reps_partition b'
      have hne_b : ∀ r₁ ∈ reps, ∀ r₂ ∈ reps, r₁ ≠ r₂ → b' r₁ ≠ b' r₂ := hpart_reps.1
      have hsum_m : ∑ r₀ ∈ reps, #{j : Fin 4 | b' j = b' r₀} = 4 := hpart_reps.2
      have hreps_ge2 : 2 ≤ #reps := by
        have hle : ∑ r₀ ∈ reps, #{j : Fin 4 | b' j = b' r₀} ≤ ∑ _r₀ ∈ reps, 2 :=
          Finset.sum_le_sum fun r₀ _ => Nat.le_of_lt_succ (hm3 r₀)
        rw [hsum_m, Finset.sum_const, smul_eq_mul] at hle
        omega
      have hsum_gt : #(Finset.univ : Finset (Fin 9)) < ∑ r₀ ∈ reps, #(M r₀) := by
        have hle : ∑ r₀ ∈ reps, (2 * #{j : Fin 4 | b' j = b' r₀} + 1) ≤ ∑ r₀ ∈ reps, #(M r₀) :=
          Finset.sum_le_sum fun r₀ _ => h2m1 r₀
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_m, Finset.sum_const, smul_eq_mul] at hle
        rw [Finset.card_fin]
        omega
      obtain ⟨r₁, hr₁, r₂, hr₂, hr_ne, c, hc⟩ :=
        exists_pair_inter_of_sum_card_gt (fun _ _ => Finset.subset_univ _) hsum_gt
      rcases Finset.mem_inter.mp hc with ⟨hc1, hc2⟩
      have hb_ne : b' r₁ ≠ b' r₂ := hne_b r₁ hr₁ r₂ hr₂ hr_ne
      obtain ⟨cf, hcf_P, hcf_M, hcf_inj⟩ :=
        extend_partial_fiber_coloring b' M {r₁, r₂} (fun _ => c)
          (by intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl <;> assumption)
          (by intro i hi j hj hne hb
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
              rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
              · exact (hne rfl).elim
              · exact (hb_ne hb).elim
              · exact (hb_ne hb.symm).elim
              · exact (hne rfl).elim)
          hM_ge_m
      have hcf_eq : cf r₁ = cf r₂ := by
        rw [hcf_P r₁ (by simp), hcf_P r₂ (by simp)]
      have hCf_le : #(Finset.univ.image cf) ≤ 3 :=
        card_image_le_sub_one_of_eq cf hr_ne hcf_eq
      exact ⟨cf, hcf_M, hcf_inj,
        hall_of_cf_le_pred_and_inter_le b' r S (Finset.univ.image cf) i₁ i₂ hCf_le hi12 hr_m
          hS_r (by omega) (by omega)⟩
    · push Not at hinter
      obtain ⟨h_each, hS0_card, hinj⟩ := all_inter_ge_imp_eq_and_inj (d := 2) b' r S
        hr_m hS_r hinter
      let U₆ : Finset (Fin 9) := Finset.univ \ S 0
      have hU₆_card : #U₆ ≤ 6 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hS0_card]
      have hM_sub : ∀ i : Fin 4, M i ⊆ U₆ := by
        intro i c hc
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, ?_⟩
        rw [← (h_each i).2.2]
        exact Finset.disjoint_left.mp (hdisj i) hc
      have hM_card3 : ∀ i : Fin 4, 3 ≤ #(M i) := by
        intro i
        have hlb := hM_lb i
        rw [(h_each i).1, (h_each i).2.1] at hlb
        omega
      obtain ⟨c₁, c₂, htrans⟩ := exists_two_transversal_of_card_le_six hM_sub hU₆_card hM_card3
      let cf : Fin 4 → Fin 9 := fun i => if c₁ ∈ M i then c₁ else c₂
      have hcf_M : ∀ i, cf i ∈ M i := by
        intro i; dsimp [cf]; split_ifs with h
        · exact h
        · exact (htrans i).resolve_left h
      have hcf_inj : ∀ i j, i ≠ j → b' i = b' j → cf i ≠ cf j :=
        fun i j hne hb => (hne (hinj hb)).elim
      have hCf_sub : Finset.univ.image cf ⊆ {c₁, c₂} := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
        dsimp [cf]; split_ifs <;> simp
      have hCf_le2 : #(Finset.univ.image cf) ≤ 2 := by
        calc #(Finset.univ.image cf)
          _ ≤ #({c₁, c₂} : Finset (Fin 9)) := Finset.card_le_card hCf_sub
          _ ≤ 2 := Finset.card_le_two
      refine ⟨cf, hcf_M, hcf_inj, fun I => ?_⟩
      rcases I.eq_empty_or_nonempty with rfl | ⟨j, hjI⟩
      · simp
      have hP_ge7 : 7 ≤ #(Finset.univ \ Finset.univ.image cf) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
        omega
      have hSj_card : #(S j) = 3 := by rw [(h_each j).2.2, hS0_card]
      have hLj_ge4 : 4 ≤ #((Finset.univ \ Finset.univ.image cf) \ S j) := by
        have h1 := card_sub_le_card_sdiff (Finset.univ \ Finset.univ.image cf) (S j)
        rw [hSj_card] at h1
        omega
      have hI_le4 : #I ≤ 4 := by
        calc #I ≤ #(Finset.univ : Finset (Fin 4)) := Finset.card_le_univ I
          _ = 4 := Finset.card_fin 4
      have hsub := Finset.subset_biUnion_of_mem
        (fun i => (Finset.univ \ Finset.univ.image cf) \ S i) hjI
      exact le_trans hI_le4 (le_trans hLj_ge4 (Finset.card_le_card hsub))

/-! ### Graph Restriction, Monotonicity, Leaf & Star-Leaves Reductions -/

private lemma edgesConflict_symm {V : Type*} {G : SimpleGraph V} {e₁ e₂ : Sym2 V}
    (h : EdgesConflict G e₁ e₂) : EdgesConflict G e₂ e₁ := by
  rcases h with ⟨hne, u, hu, v, hv, rfl | hadj⟩
  · exact ⟨hne.symm, u, hv, u, hu, Or.inl rfl⟩
  · exact ⟨hne.symm, v, hv, u, hu, Or.inr hadj.symm⟩

private lemma adj_degree_add_le_oreDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) :
    G.degree u + G.degree v ≤ oreDegree G := by
  have he : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr h
  simpa [oreDegree] using Finset.le_sup
    (f := fun e => Sym2.lift ⟨fun x y => G.degree x + G.degree y,
      fun x y => Nat.add_comm (G.degree x) (G.degree y)⟩ e) he

private lemma oreDegree_le_of_forall_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (h : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ k) :
    oreDegree G ≤ k := by
  unfold oreDegree
  refine Finset.sup_le fun e he => ?_
  induction e using Sym2.ind with | _ u v =>
  change G.degree u + G.degree v ≤ k
  exact h u v (G.mem_edgeFinset.mp he)

private lemma oreDegree_mono {V : Type*} [Fintype V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (hle : H ≤ G) :
    oreDegree H ≤ oreDegree G :=
  oreDegree_le_of_forall_adj H fun _ _ hadjH =>
    le_trans (Nat.add_le_add (SimpleGraph.degree_le_of_le hle) (SimpleGraph.degree_le_of_le hle))
      (adj_degree_add_le_oreDegree G (hle hadjH))

private lemma isBipartite_mono {V : Type*} {H G : SimpleGraph V}
    (hle : H ≤ G) (hbip : G.IsBipartite) : H.IsBipartite := by
  rcases G.isBipartite_iff_exists_isBipartiteWith.mp hbip with ⟨s, t, hd, hm⟩
  exact H.isBipartite_iff_exists_isBipartiteWith.mpr ⟨s, t, hd, fun _ _ h => hm (hle h)⟩

private lemma bipartite_no_triangle {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) : ¬ G.Adj a c := by
  rcases G.isBipartite_iff_exists_isBipartiteWith.mp hbip with ⟨s, t, hd, hm⟩
  have hdisj : ∀ {z}, z ∈ s → z ∈ t → False := fun hz1 hz2 => Set.disjoint_left.mp hd hz1 hz2
  intro hac
  rcases hm hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases hm hbc with ⟨hb', hc⟩ | ⟨hb', hc⟩ <;>
    rcases hm hac with ⟨ha', hc'⟩ | ⟨ha', hc'⟩
  all_goals first
    | exact hdisj ha ha' | exact hdisj ha' ha
    | exact hdisj hb hb' | exact hdisj hb' hb
    | exact hdisj hc hc' | exact hdisj hc' hc

private lemma bipartite_no_dist2_adj {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {b x₁ b₁ x₂ b₂ : V}
    (h1 : G.Adj b x₁) (h2 : G.Adj x₁ b₁) (h3 : G.Adj b x₂) (h4 : G.Adj x₂ b₂) :
    ¬ G.Adj b₁ b₂ := by
  rcases G.isBipartite_iff_exists_isBipartiteWith.mp hbip with ⟨s, t, hd, hm⟩
  have hdisj : ∀ {z}, z ∈ s → z ∈ t → False := fun hz1 hz2 => Set.disjoint_left.mp hd hz1 hz2
  intro hadj
  rcases hm h1 with ⟨hb_s, hx₁_t⟩ | ⟨hb_t, hx₁_s⟩
  · have hb₁_s : b₁ ∈ s := by
      rcases hm h2 with ⟨h, _⟩ | ⟨_, h⟩
      · exact (hdisj h hx₁_t).elim
      · exact h
    have hx₂_t : x₂ ∈ t := by
      rcases hm h3 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact (hdisj hb_s h).elim
    have hb₂_s : b₂ ∈ s := by
      rcases hm h4 with ⟨h, _⟩ | ⟨_, h⟩
      · exact (hdisj h hx₂_t).elim
      · exact h
    rcases hm hadj with ⟨_, h⟩ | ⟨h, _⟩
    · exact hdisj hb₂_s h
    · exact hdisj hb₁_s h
  · have hb₁_t : b₁ ∈ t := by
      rcases hm h2 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact (hdisj hx₁_s h).elim
    have hx₂_s : x₂ ∈ s := by
      rcases hm h3 with ⟨h, _⟩ | ⟨_, h⟩
      · exact (hdisj h hb_t).elim
      · exact h
    have hb₂_t : b₂ ∈ t := by
      rcases hm h4 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact (hdisj hx₂_s h).elim
    rcases hm hadj with ⟨h, _⟩ | ⟨_, h⟩
    · exact hdisj h hb₁_t
    · exact hdisj h hb₂_t

private def restrictOut {V : Type*} (G : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∉ U ∧ v ∉ U
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _ h := G.irrefl h.1

private instance instDecidableRelRestrictOut {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    DecidableRel (restrictOut G U).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ u ∉ U ∧ v ∉ U))

private lemma restrictOut_le {V : Type*} (G : SimpleGraph V) (U : Finset V) :
    restrictOut G U ≤ G := fun _ _ h => h.1

private lemma mem_edgeFinset_restrictOut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {e : Sym2 V} :
    e ∈ (restrictOut G U).edgeFinset ↔ e ∈ G.edgeFinset ∧ ∀ w ∈ e, w ∉ U := by
  induction e using Sym2.ind with | _ u v =>
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
  simp only [SimpleGraph.mem_edgeSet, restrictOut, Sym2.mem_iff, forall_eq_or_imp, forall_eq]

private lemma edgesConflict_restrictOut_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ (restrictOut G U).edgeFinset) (he₂ : e₂ ∈ (restrictOut G U).edgeFinset) :
    EdgesConflict (restrictOut G U) e₁ e₂ ↔ EdgesConflict G e₁ e₂ := by
  constructor
  · rintro ⟨hne, u, hu, v, hv, rfl | hadj⟩
    · exact ⟨hne, u, hu, u, hv, Or.inl rfl⟩
    · exact ⟨hne, u, hu, v, hv, Or.inr hadj.1⟩
  · rintro ⟨hne, u, hu, v, hv, rfl | hadj⟩
    · exact ⟨hne, u, hu, u, hv, Or.inl rfl⟩
    · have huU := ((mem_edgeFinset_restrictOut G U).mp he₁).2 u hu
      have hvU := ((mem_edgeFinset_restrictOut G U).mp he₂).2 v hv
      exact ⟨hne, u, hu, v, hv, Or.inr ⟨hadj, huU, hvU⟩⟩

private lemma card_edgeFinset_restrictOut_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {u v : V}
    (hadj : G.Adj u v) (hu : u ∈ U) :
    #(restrictOut G U).edgeFinset < #G.edgeFinset := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset
    (SimpleGraph.edgeFinset_mono (restrictOut_le G U)) |>.mpr ?_)
  refine ⟨s(u, v), G.mem_edgeFinset.mpr hadj, ?_⟩
  rw [mem_edgeFinset_restrictOut]
  intro h
  exact h.2 u (Sym2.mem_mk_left u v) hu

private lemma reduce_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K θ : ℕ} {x : V}
    (hore : oreDegree G ≤ θ) (hx : G.degree x = 1)
    (hbound : ∀ d : ℕ, 1 ≤ d → d + 1 ≤ θ → (d - 1) * (θ - d) < K)
    (hrec : ∃ c' : (restrictOut G {x}).edgeFinset → Fin K,
      IsStrongEdgeColoring (restrictOut G {x}) K c') :
    ∃ c : G.edgeFinset → Fin K, IsStrongEdgeColoring G K c := by
  rcases hrec with ⟨c', hc'⟩
  obtain ⟨b, hnb⟩ := Finset.card_eq_one.mp hx
  have hxb : G.Adj x b := (G.mem_neighborFinset x b).mp (by simp [hnb])
  have hadj_x_iff : ∀ w : V, G.Adj x w ↔ w = b := fun w => by
    rw [← G.mem_neighborFinset x w, hnb, Finset.mem_singleton]
  let H := restrictOut G {x}
  have hnot_H_iff : ∀ e ∈ G.edgeFinset, e ∉ H.edgeFinset ↔ e = s(x, b) := by
    intro e he
    rw [mem_edgeFinset_restrictOut]
    constructor
    · intro hnot
      push Not at hnot
      obtain ⟨w, hw, hwx⟩ := hnot he
      simp only [Finset.mem_singleton] at hwx
      rw [hwx] at hw
      induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      rcases Sym2.mem_iff.mp hw with hxu | hxv
      · rw [← hxu] at huv ⊢
        rw [(hadj_x_iff v).mp huv]
      · rw [← hxv] at huv ⊢
        rw [(hadj_x_iff u).mp huv.symm, Sym2.eq_swap]
    · rintro rfl h
      exact h.2 x (Sym2.mem_mk_left x b) (Finset.mem_singleton_self x)
  let CF : Finset (Sym2 V) := H.edgeFinset.filter
    (fun g => s(x, b) ≠ g ∧ ∃ u ∈ s(x, b), ∃ v ∈ g, u = v ∨ G.Adj u v)
  have hCF_sub : CF ⊆ (H.neighborFinset b).biUnion (fun w => H.incidenceFinset w) := by
    intro g hg
    rcases Finset.mem_filter.mp hg with ⟨hgH, _, u, hu, v, hv, huv⟩
    have hv_not_x : v ≠ x := by
      have := ((mem_edgeFinset_restrictOut G {x}).mp hgH).2 v hv
      simpa using this
    have hbv : b = v ∨ G.Adj b v := by
      rcases Sym2.mem_iff.mp hu with hux | hub
      · rcases huv with huv_eq | hxv
        · exact (hv_not_x (huv_eq.symm.trans hux)).elim
        · exact Or.inl ((hadj_x_iff v).mp (hux ▸ hxv)).symm
      · rcases huv with huv_eq | hbv_adj
        · exact Or.inl (hub.symm.trans huv_eq)
        · exact Or.inr (hub ▸ hbv_adj)
    rw [Finset.mem_biUnion]
    rcases hbv with hbv_eq | hbv_adj
    · induction g using Sym2.ind with | _ w₁ w₂ =>
      have hw₁₂ : H.Adj w₁ w₂ := H.mem_edgeFinset.mp hgH
      rcases Sym2.mem_iff.mp hv with hvw₁ | hvw₂
      · refine ⟨w₂, (H.mem_neighborFinset b w₂).mpr (by rwa [hbv_eq, hvw₁]), ?_⟩
        rw [H.incidenceFinset_eq_filter]
        exact Finset.mem_filter.mpr ⟨hgH, Sym2.mem_mk_right _ _⟩
      · refine ⟨w₁, (H.mem_neighborFinset b w₁).mpr (by rwa [hbv_eq, hvw₂, H.adj_comm]), ?_⟩
        rw [H.incidenceFinset_eq_filter]
        exact Finset.mem_filter.mpr ⟨hgH, Sym2.mem_mk_left _ _⟩
    · have hb_ne_x : b ≠ x := hxb.ne'
      have hHbv : H.Adj b v := ⟨hbv_adj, by simpa using hb_ne_x, by simpa using hv_not_x⟩
      refine ⟨v, (H.mem_neighborFinset b v).mpr hHbv, ?_⟩
      rw [H.incidenceFinset_eq_filter]
      exact Finset.mem_filter.mpr ⟨hgH, hv⟩
  have hnbH : H.neighborFinset b = (G.neighborFinset b).erase x := by
    ext w
    rw [H.mem_neighborFinset b w, Finset.mem_erase, G.mem_neighborFinset b w]
    simp only [H, restrictOut, Finset.mem_singleton]
    have hb_ne_x : b ≠ x := hxb.ne'
    tauto
  have hCF_lt : #CF < K := by
    have h1 : #CF ≤ ∑ w ∈ H.neighborFinset b, #(H.incidenceFinset w) :=
      le_trans (Finset.card_le_card hCF_sub) Finset.card_biUnion_le
    have h2 : ∑ w ∈ H.neighborFinset b, #(H.incidenceFinset w) ≤
        #(H.neighborFinset b) * (θ - G.degree b) := by
      have hle := Finset.sum_le_card_nsmul (H.neighborFinset b)
        (fun w => #(H.incidenceFinset w)) (θ - G.degree b) ?_
      · simpa [smul_eq_mul] using hle
      · intro w hw
        rw [SimpleGraph.card_incidenceFinset_eq_degree]
        have hbw : G.Adj b w := ((H.mem_neighborFinset b w).mp hw).1
        have hdeg_le : H.degree w ≤ G.degree w :=
          SimpleGraph.degree_le_of_le (restrictOut_le G {x})
        have hsum := adj_degree_add_le_oreDegree G hbw
        omega
    have hx_mem_nb : x ∈ G.neighborFinset b := (G.mem_neighborFinset b x).mpr hxb.symm
    have hcard_nbH : #(H.neighborFinset b) = G.degree b - 1 := by
      rw [hnbH, Finset.card_erase_of_mem hx_mem_nb, G.card_neighborFinset_eq_degree]
    rw [hcard_nbH] at h2
    have hdb_pos : 1 ≤ G.degree b := hxb.symm.degree_pos_left
    have hdb_ub : G.degree b + 1 ≤ θ := by
      have := adj_degree_add_le_oreDegree G hxb
      omega
    exact lt_of_le_of_lt (le_trans h1 h2) (hbound (G.degree b) hdb_pos hdb_ub)
  let forb : Finset (Fin K) :=
    CF.attach.image (fun g => c' ⟨g.1, (Finset.mem_filter.mp g.2).1⟩)
  have hforb_lt : #forb < K := by
    calc #forb ≤ #CF.attach := Finset.card_image_le
      _ = #CF := Finset.card_attach
      _ < K := hCF_lt
  obtain ⟨c₀, hc₀⟩ : (Finset.univ \ forb).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ forb), Finset.card_fin]
    omega
  have hc₀_not : c₀ ∉ forb := (Finset.mem_sdiff.mp hc₀).2
  let c : G.edgeFinset → Fin K := fun e =>
    if h : e.1 ∈ H.edgeFinset then c' ⟨e.1, h⟩ else c₀
  refine ⟨c, fun e₁ e₂ hconf => ?_⟩
  by_cases h1 : e₁.1 ∈ H.edgeFinset <;> by_cases h2 : e₂.1 ∈ H.edgeFinset
  · simp only [c, h1, h2, ↓reduceDIte]
    exact hc' ⟨e₁.1, h1⟩ ⟨e₂.1, h2⟩
      ((edgesConflict_restrictOut_iff G {x} h1 h2).mpr hconf)
  · simp only [c, h1, h2, ↓reduceDIte]
    have he₂ : e₂.1 = s(x, b) := (hnot_H_iff e₂.1 e₂.2).mp h2
    have hconf' : EdgesConflict G s(x, b) e₁.1 := he₂ ▸ edgesConflict_symm hconf
    have hmem : e₁.1 ∈ CF := Finset.mem_filter.mpr ⟨h1, hconf'⟩
    intro heq
    exact hc₀_not (Finset.mem_image.mpr ⟨⟨e₁.1, hmem⟩, Finset.mem_attach _ _, heq⟩)
  · simp only [c, h1, h2, ↓reduceDIte]
    have he₁ : e₁.1 = s(x, b) := (hnot_H_iff e₁.1 e₁.2).mp h1
    have hconf' : EdgesConflict G s(x, b) e₂.1 := he₁ ▸ hconf
    have hmem : e₂.1 ∈ CF := Finset.mem_filter.mpr ⟨h2, hconf'⟩
    intro heq
    exact hc₀_not (Finset.mem_image.mpr ⟨⟨e₂.1, hmem⟩, Finset.mem_attach _ _, heq.symm⟩)
  · have he₁ := (hnot_H_iff e₁.1 e₁.2).mp h1
    have he₂ := (hnot_H_iff e₂.1 e₂.2).mp h2
    exact (hconf.1 (he₁.trans he₂.symm)).elim

private lemma reduce_star_deg_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d K θ : ℕ} {b : V}
    (hbip : G.IsBipartite) (hore : oreDegree G ≤ θ)
    (hb : G.degree b = d) (hdeg2 : ∀ x ∈ G.neighborFinset b, G.degree x = 2)
    (hcomb : ∀ (b' : Fin d → V) (r : Fin d → ℕ) (S M : Fin d → Finset (Fin K)),
      (∀ i j, b' i = b' j → r i = r j) →
      (∀ i, r i + #{j : Fin d | b' j = b' i} ≤ θ - 2) →
      (∀ i, #(S i) ≤ r i) →
      (∀ i, Disjoint (M i) (S i)) →
      (∀ i, K - r i * (θ - r i - #{j : Fin d | b' j = b' i}) ≤ #(M i)) →
      ∃ cf ce : Fin d → Fin K,
        (∀ i, cf i ∈ M i) ∧
        (∀ i j, i ≠ j → b' i = b' j → cf i ≠ cf j) ∧
        Function.Injective ce ∧
        (∀ i, ce i ∉ S i) ∧
        (∀ i j, ce i ≠ cf j))
    (hrec : ∃ c' : (restrictOut G (insert b (G.neighborFinset b))).edgeFinset → Fin K,
      IsStrongEdgeColoring (restrictOut G (insert b (G.neighborFinset b))) K c') :
    ∃ c : G.edgeFinset → Fin K, IsStrongEdgeColoring G K c := by
  rcases hrec with ⟨c', hc'⟩
  let N := G.neighborFinset b
  have hcardN : Fintype.card N = d := by
    rw [Fintype.card_coe, G.card_neighborFinset_eq_degree, hb]
  let eN : Fin d ≃ N := (Fintype.equivFinOfCardEq hcardN).symm
  let x : Fin d → V := fun i => (eN i).1
  have hx_inj : Function.Injective x := Subtype.val_injective.comp eN.injective
  have hx_mem : ∀ i : Fin d, x i ∈ N := fun i => (eN i).2
  have hbx : ∀ i : Fin d, G.Adj b (x i) := fun i => (G.mem_neighborFinset b (x i)).mp (hx_mem i)
  have hmem_N_iff : ∀ v : V, v ∈ N ↔ ∃ i : Fin d, x i = v := fun v => by
    constructor
    · intro hv
      obtain ⟨i, hi⟩ := eN.surjective ⟨v, hv⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    · rintro ⟨i, rfl⟩
      exact hx_mem i
  have hex_b' : ∀ i : Fin d, ∃ w : V, (G.neighborFinset (x i)).erase b = {w} := by
    intro i
    apply Finset.card_eq_one.mp
    have hb_in : b ∈ G.neighborFinset (x i) := (G.mem_neighborFinset (x i) b).mpr (hbx i).symm
    rw [Finset.card_erase_of_mem hb_in, G.card_neighborFinset_eq_degree,
      hdeg2 (x i) (hx_mem i)]
  let b' : Fin d → V := fun i => Classical.choose (hex_b' i)
  have hb'_spec : ∀ i : Fin d, (G.neighborFinset (x i)).erase b = {b' i} := fun i =>
    Classical.choose_spec (hex_b' i)
  have hb'_erase_mem : ∀ i : Fin d, b' i ∈ (G.neighborFinset (x i)).erase b := fun i => by
    rw [hb'_spec i]; exact Finset.mem_singleton_self _
  have hxb' : ∀ i : Fin d, G.Adj (x i) (b' i) := fun i =>
    (G.mem_neighborFinset (x i) (b' i)).mp (Finset.mem_of_mem_erase (hb'_erase_mem i))
  have hb'_ne_b : ∀ i : Fin d, b' i ≠ b := fun i =>
    (Finset.mem_erase.mp (hb'_erase_mem i)).1
  have hadj_xi_iff : ∀ (i : Fin d) (w : V), G.Adj (x i) w ↔ w = b ∨ w = b' i := by
    intro i w
    rw [← G.mem_neighborFinset (x i) w]
    by_cases hwb : w = b
    · rw [hwb]
      simp [(G.mem_neighborFinset (x i) b).mpr (hbx i).symm]
    · have : w ∈ G.neighborFinset (x i) ↔ w ∈ (G.neighborFinset (x i)).erase b := by
        simp [hwb]
      rw [this, hb'_spec i, Finset.mem_singleton]
      simp [hwb]
  let U : Finset V := insert b N
  let H := restrictOut G U
  have hb_in_U : b ∈ U := Finset.mem_insert_self b N
  have hx_in_U : ∀ i : Fin d, x i ∈ U := fun i => Finset.mem_insert_of_mem (hx_mem i)
  have hb'_not_U : ∀ i : Fin d, b' i ∉ U := by
    intro i hU
    rcases Finset.mem_insert.mp hU with h_eq | h_in_N
    · exact hb'_ne_b i h_eq
    · exact bipartite_no_triangle hbip (hbx i) (hxb' i) ((G.mem_neighborFinset b (b' i)).mp h_in_N)
  have hx_no_adj : ∀ i j : Fin d, ¬ G.Adj (x i) (x j) := fun i j =>
    bipartite_no_triangle hbip (hbx i).symm (hbx j)
  have hb'_no_adj : ∀ i j : Fin d, ¬ G.Adj (b' i) (b' j) := fun i j =>
    bipartite_no_dist2_adj hbip (hbx i) (hxb' i) (hbx j) (hxb' j)
  let eEdge : Fin d → Sym2 V := fun i => s(x i, b)
  let fEdge : Fin d → Sym2 V := fun i => s(x i, b' i)
  have he_mem : ∀ i, eEdge i ∈ G.edgeFinset := fun i => G.mem_edgeFinset.mpr (hbx i).symm
  have hf_mem : ∀ i, fEdge i ∈ G.edgeFinset := fun i => G.mem_edgeFinset.mpr (hxb' i)
  have he_inj : Function.Injective eEdge := by
    intro i j heq
    have h := Sym2.eq_iff.mp heq
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hx_inj h1
    · exact ((hbx i).ne' h1).elim
  have hf_inj : Function.Injective fEdge := by
    intro i j heq
    have h := Sym2.eq_iff.mp heq
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hx_inj h1
    · exact (hb'_not_U j (h1 ▸ hx_in_U i)).elim
  have he_ne_f : ∀ i j, eEdge i ≠ fEdge j := by
    intro i j heq
    have hb_in : b ∈ fEdge j := heq ▸ Sym2.mem_mk_right (x i) b
    rcases Sym2.mem_iff.mp hb_in with h1 | h2
    · exact (hbx j).ne h1
    · exact hb'_ne_b j h2.symm
  have he_not_H : ∀ i, eEdge i ∉ H.edgeFinset := by
    intro i h
    exact ((mem_edgeFinset_restrictOut G U).mp h).2 b (Sym2.mem_mk_right _ _) hb_in_U
  have hf_not_H : ∀ i, fEdge i ∉ H.edgeFinset := by
    intro i h
    exact ((mem_edgeFinset_restrictOut G U).mp h).2 (x i) (Sym2.mem_mk_left _ _) (hx_in_U i)
  have h_trich : ∀ g ∈ G.edgeFinset,
      g ∈ H.edgeFinset ∨ (∃ i, g = eEdge i) ∨ (∃ i, g = fEdge i) := by
    intro g hg
    by_cases hgH : g ∈ H.edgeFinset
    · exact Or.inl hgH
    · right
      rw [mem_edgeFinset_restrictOut] at hgH
      push Not at hgH
      obtain ⟨w, hw, hwU⟩ := hgH hg
      induction g using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp hg
      by_cases hub : u = b
      · rw [hub] at huv ⊢
        obtain ⟨i, hi⟩ := (hmem_N_iff v).mp ((G.mem_neighborFinset b v).mpr huv)
        exact Or.inl ⟨i, by rw [← hi, Sym2.eq_swap]⟩
      by_cases hvb : v = b
      · rw [hvb] at huv ⊢
        obtain ⟨i, hi⟩ := (hmem_N_iff u).mp ((G.mem_neighborFinset b u).mpr huv.symm)
        exact Or.inl ⟨i, by rw [← hi]⟩
      rcases Sym2.mem_iff.mp hw with hwu | hwv
      · rw [hwu] at hwU
        have huN : u ∈ N := Finset.mem_of_mem_insert_of_ne hwU hub
        obtain ⟨i, hi⟩ := (hmem_N_iff u).mp huN
        rw [← hi] at huv ⊢
        have hv_eq : v = b' i := ((hadj_xi_iff i v).mp huv).resolve_left hvb
        exact Or.inr ⟨i, by rw [hv_eq]⟩
      · rw [hwv] at hwU
        have hvN : v ∈ N := Finset.mem_of_mem_insert_of_ne hwU hvb
        obtain ⟨i, hi⟩ := (hmem_N_iff v).mp hvN
        rw [← hi] at huv ⊢
        have hu_eq : u = b' i := ((hadj_xi_iff i u).mp huv.symm).resolve_left hub
        exact Or.inr ⟨i, by rw [hu_eq, Sym2.eq_swap]⟩
  let r : Fin d → ℕ := fun i => H.degree (b' i)
  let S_of : V → Finset (Fin K) := fun v =>
    (H.incidenceFinset v).attach.image
      (fun g => c' ⟨g.1, H.incidenceFinset_subset v g.2⟩)
  let CF_of : V → Finset (Sym2 V) := fun v =>
    H.edgeFinset.filter (fun g => ∃ w ∈ g, v = w ∨ G.Adj v w)
  let forb_of : V → Finset (Fin K) := fun v =>
    (CF_of v).attach.image (fun g => c' ⟨g.1, (Finset.mem_filter.mp g.2).1⟩)
  let S : Fin d → Finset (Fin K) := fun i => S_of (b' i)
  let M : Fin d → Finset (Fin K) := fun i => Finset.univ \ forb_of (b' i)
  have hr_deg_le : ∀ i : Fin d,
      r i + #{j : Fin d | b' j = b' i} ≤ G.degree (b' i) := by
    intro i
    let A₁ := H.neighborFinset (b' i)
    let A₂ := ({j : Fin d | b' j = b' i} : Finset (Fin d)).image x
    have hsub1 : A₁ ⊆ G.neighborFinset (b' i) := fun w hw =>
      (G.mem_neighborFinset (b' i) w).mpr ((H.mem_neighborFinset (b' i) w).mp hw).1
    have hsub2 : A₂ ⊆ G.neighborFinset (b' i) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
      have hbj : b' j = b' i := (Finset.mem_filter.mp hj).2
      exact (G.mem_neighborFinset (b' i) (x j)).mpr (hbj ▸ (hxb' j).symm)
    have hdisj12 : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have hw_not_U : w ∉ U := ((H.mem_neighborFinset (b' i) w).mp hw1).2.2
      rcases Finset.mem_image.mp hw2 with ⟨j, _, rfl⟩
      exact hw_not_U (hx_in_U j)
    have hcard_le : #(A₁ ∪ A₂) ≤ #(G.neighborFinset (b' i)) :=
      Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    rw [Finset.card_union_of_disjoint hdisj12,
      Finset.card_image_of_injective _ hx_inj] at hcard_le
    exact hcard_le
  have hdeg_b'_le : ∀ i : Fin d, G.degree (b' i) ≤ θ - 2 := by
    intro i
    have hsum := adj_degree_add_le_oreDegree G (hxb' i)
    have hd2 := hdeg2 (x i) (hx_mem i)
    omega
  have hr_m : ∀ i : Fin d, r i + #{j : Fin d | b' j = b' i} ≤ θ - 2 := fun i =>
    le_trans (hr_deg_le i) (hdeg_b'_le i)
  have hS_r : ∀ i : Fin d, #(S i) ≤ r i := by
    intro i
    calc #(S_of (b' i)) ≤ #(H.incidenceFinset (b' i)).attach := Finset.card_image_le
      _ = r i := by rw [Finset.card_attach, H.card_incidenceFinset_eq_degree]
  have hS_sub_forb : ∀ i : Fin d, S i ⊆ forb_of (b' i) := by
    intro i col hcol
    rcases Finset.mem_image.mp hcol with ⟨⟨g, hg_inc⟩, _, rfl⟩
    rw [H.incidenceFinset_eq_filter] at hg_inc
    rcases Finset.mem_filter.mp hg_inc with ⟨hgH, hmem_g⟩
    have hgCF : g ∈ CF_of (b' i) :=
      Finset.mem_filter.mpr ⟨hgH, b' i, hmem_g, Or.inl rfl⟩
    exact Finset.mem_image.mpr ⟨⟨g, hgCF⟩, Finset.mem_attach _ _, rfl⟩
  have hdisj : ∀ i : Fin d, Disjoint (M i) (S i) := fun i => by
    rw [Finset.disjoint_left]
    intro col hM hS
    exact (Finset.mem_sdiff.mp hM).2 (hS_sub_forb i hS)
  have hM_lb : ∀ i : Fin d,
      K - r i * (θ - r i - #{j : Fin d | b' j = b' i}) ≤ #(M i) := by
    intro i
    have hCF_sub : CF_of (b' i) ⊆
        (H.neighborFinset (b' i)).biUnion (fun w => H.incidenceFinset w) := by
      intro g hg
      rcases Finset.mem_filter.mp hg with ⟨hgH, w, hw, hbw⟩
      rw [Finset.mem_biUnion]
      rcases hbw with hbw_eq | hadj_bw
      · induction g using Sym2.ind with | _ u₁ u₂ =>
        have hu₁₂ : H.Adj u₁ u₂ := H.mem_edgeFinset.mp hgH
        rcases Sym2.mem_iff.mp hw with hwu₁ | hwu₂
        · refine ⟨u₂, (H.mem_neighborFinset (b' i) u₂).mpr (by rwa [hbw_eq, hwu₁]), ?_⟩
          rw [H.incidenceFinset_eq_filter]
          exact Finset.mem_filter.mpr ⟨hgH, Sym2.mem_mk_right _ _⟩
        · refine ⟨u₁, (H.mem_neighborFinset (b' i) u₁).mpr
            (by rwa [hbw_eq, hwu₂, H.adj_comm]), ?_⟩
          rw [H.incidenceFinset_eq_filter]
          exact Finset.mem_filter.mpr ⟨hgH, Sym2.mem_mk_left _ _⟩
      · have hw_not_U := ((mem_edgeFinset_restrictOut G U).mp hgH).2 w hw
        have hH_bw : H.Adj (b' i) w := ⟨hadj_bw, hb'_not_U i, hw_not_U⟩
        refine ⟨w, (H.mem_neighborFinset (b' i) w).mpr hH_bw, ?_⟩
        rw [H.incidenceFinset_eq_filter]
        exact Finset.mem_filter.mpr ⟨hgH, hw⟩
    have hCF_le : #(CF_of (b' i)) ≤ r i * (θ - r i - #{j : Fin d | b' j = b' i}) := by
      have h1 : #(CF_of (b' i)) ≤ ∑ w ∈ H.neighborFinset (b' i), #(H.incidenceFinset w) :=
        le_trans (Finset.card_le_card hCF_sub) Finset.card_biUnion_le
      have h2 := Finset.sum_le_card_nsmul (H.neighborFinset (b' i))
        (fun w => #(H.incidenceFinset w))
        (θ - r i - #{j : Fin d | b' j = b' i}) ?_
      · exact le_trans h1 (by simpa [r, smul_eq_mul] using h2)
      · intro w hw
        rw [H.card_incidenceFinset_eq_degree]
        have hbw : G.Adj (b' i) w := ((H.mem_neighborFinset (b' i) w).mp hw).1
        have hsum := adj_degree_add_le_oreDegree G hbw
        have hdegH : H.degree w ≤ G.degree w := SimpleGraph.degree_le_of_le (restrictOut_le G U)
        have hrd := hr_deg_le i
        omega
    have hforb_le : #(forb_of (b' i)) ≤ #(CF_of (b' i)) := by
      calc #(forb_of (b' i)) ≤ #(CF_of (b' i)).attach := Finset.card_image_le
        _ = #(CF_of (b' i)) := Finset.card_attach
    have hsdiff : #(Finset.univ \ forb_of (b' i)) = K - #(forb_of (b' i)) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
    change K - _ ≤ #(Finset.univ \ forb_of (b' i))
    omega
  obtain ⟨cf, ce, hcf_M, hcf_inj, hce_inj, hce_not_S, hce_ne_cf⟩ :=
    hcomb b' r S M (fun _ _ h => by dsimp [r]; rw [h]) hr_m hS_r hdisj hM_lb
  have hex_f_of_not : ∀ g : G.edgeFinset,
      g.1 ∉ H.edgeFinset → ¬ (∃ i, g.1 = eEdge i) → ∃ i, g.1 = fEdge i := by
    intro g hgH hne_e
    rcases h_trich g.1 g.2 with h | h | h
    · exact (hgH h).elim
    · exact (hne_e h).elim
    · exact h
  let c : G.edgeFinset → Fin K := fun g =>
    if hgH : g.1 ∈ H.edgeFinset then c' ⟨g.1, hgH⟩
    else if he : ∃ i, g.1 = eEdge i then ce (Classical.choose he)
    else cf (Classical.choose (hex_f_of_not g hgH he))
  have hc_H : ∀ (g : G.edgeFinset) (hgH : g.1 ∈ H.edgeFinset), c g = c' ⟨g.1, hgH⟩ := by
    intro g hgH
    simp only [c, hgH, ↓reduceDIte]
  have hc_e : ∀ i : Fin d, c ⟨eEdge i, he_mem i⟩ = ce i := by
    intro i
    have hex : ∃ j, eEdge i = eEdge j := ⟨i, rfl⟩
    have hnotH : eEdge i ∉ H.edgeFinset := he_not_H i
    simp only [c, hnotH, hex, ↓reduceDIte]
    exact congrArg ce (he_inj (Classical.choose_spec hex).symm)
  have hc_f : ∀ i : Fin d, c ⟨fEdge i, hf_mem i⟩ = cf i := by
    intro i
    have hnot_e : ¬ ∃ j, fEdge i = eEdge j := by
      rintro ⟨j, hj⟩
      exact he_ne_f j i hj.symm
    have hnotH : fEdge i ∉ H.edgeFinset := hf_not_H i
    simp only [c, hnotH, hnot_e, ↓reduceDIte]
    have hspec := Classical.choose_spec (hex_f_of_not ⟨fEdge i, hf_mem i⟩ hnotH hnot_e)
    exact congrArg cf (hf_inj hspec.symm)
  have hconf_e_H : ∀ (i : Fin d) (g : Sym2 V) (hgH : g ∈ H.edgeFinset),
      EdgesConflict G (eEdge i) g → ce i ≠ c' ⟨g, hgH⟩ := by
    intro i g hgH ⟨_, u, hu, w, hw, huw⟩
    have hw_not_U := ((mem_edgeFinset_restrictOut G U).mp hgH).2 w hw
    have hu_in_U : u ∈ U := by
      rcases Sym2.mem_iff.mp hu with hux | hub
      · exact hux ▸ hx_in_U i
      · exact hub ▸ hb_in_U
    have hadj_uw : G.Adj u w := huw.resolve_left (fun h => hw_not_U (h ▸ hu_in_U))
    have hw_eq : w = b' i := by
      rcases Sym2.mem_iff.mp hu with hux | hub
      · rw [hux] at hadj_uw
        exact ((hadj_xi_iff i w).mp hadj_uw).resolve_left (fun h => hw_not_U (h ▸ hb_in_U))
      · rw [hub] at hadj_uw
        exact (hw_not_U (Finset.mem_insert_of_mem ((G.mem_neighborFinset b w).mpr hadj_uw))).elim
    rw [hw_eq] at hw
    have hg_inc : g ∈ H.incidenceFinset (b' i) := by
      rw [H.incidenceFinset_eq_filter]
      exact Finset.mem_filter.mpr ⟨hgH, hw⟩
    intro heq
    exact hce_not_S i (Finset.mem_image.mpr ⟨⟨g, hg_inc⟩, Finset.mem_attach _ _, heq.symm⟩)
  have hconf_f_H : ∀ (i : Fin d) (g : Sym2 V) (hgH : g ∈ H.edgeFinset),
      EdgesConflict G (fEdge i) g → cf i ≠ c' ⟨g, hgH⟩ := by
    intro i g hgH ⟨_, u, hu, w, hw, huw⟩
    have hw_not_U := ((mem_edgeFinset_restrictOut G U).mp hgH).2 w hw
    have hg_CF : g ∈ CF_of (b' i) := by
      refine Finset.mem_filter.mpr ⟨hgH, w, hw, ?_⟩
      rcases Sym2.mem_iff.mp hu with hux | hub'
      · rw [hux] at huw
        have hadj : G.Adj (x i) w := huw.resolve_left (fun h => hw_not_U (h ▸ hx_in_U i))
        have hw_eq : w = b' i :=
          ((hadj_xi_iff i w).mp hadj).resolve_left (fun h => hw_not_U (h ▸ hb_in_U))
        exact Or.inl hw_eq.symm
      · rwa [hub'] at huw
    intro heq
    have hnot_forb := (Finset.mem_sdiff.mp (hcf_M i)).2
    exact hnot_forb (Finset.mem_image.mpr ⟨⟨g, hg_CF⟩, Finset.mem_attach _ _, heq.symm⟩)
  have hconf_ff : ∀ i j : Fin d, EdgesConflict G (fEdge i) (fEdge j) → cf i ≠ cf j := by
    intro i j ⟨hne_edge, u, hu, v, hv, huv⟩
    have hij : i ≠ j := fun h => hne_edge (congrArg fEdge h)
    have hbi_eq : b' i = b' j := by
      rcases Sym2.mem_iff.mp hu with hux | hub' <;> rcases Sym2.mem_iff.mp hv with hvx | hvb'
      · rw [hux, hvx] at huv
        rcases huv with h_eq | hadj
        · exact (hij (hx_inj h_eq)).elim
        · exact (hx_no_adj i j hadj).elim
      · rw [hux, hvb'] at huv
        rcases huv with h_eq | hadj
        · exact (hb'_not_U j (h_eq ▸ hx_in_U i)).elim
        · exact (((hadj_xi_iff i (b' j)).mp hadj).resolve_left (hb'_ne_b j)).symm
      · rw [hub', hvx] at huv
        rcases huv with h_eq | hadj
        · exact (hb'_not_U i (h_eq.symm ▸ hx_in_U j)).elim
        · exact ((hadj_xi_iff j (b' i)).mp hadj.symm).resolve_left (hb'_ne_b i)
      · rw [hub', hvb'] at huv
        rcases huv with h_eq | hadj
        · exact h_eq
        · exact (hb'_no_adj i j hadj).elim
    exact hcf_inj i j hij hbi_eq
  refine ⟨c, fun g₁ g₂ hconf => ?_⟩
  rcases g₁ with ⟨v₁, hv₁⟩; rcases g₂ with ⟨v₂, hv₂⟩
  rcases h_trich v₁ hv₁ with h1 | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases h_trich v₂ hv₂ with h2 | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [hc_H _ h1, hc_H _ h2]
    exact hc' ⟨v₁, h1⟩ ⟨v₂, h2⟩ ((edgesConflict_restrictOut_iff G U h1 h2).mpr hconf)
  · rw [hc_H _ h1, hc_e j]
    exact (hconf_e_H j v₁ h1 (edgesConflict_symm hconf)).symm
  · rw [hc_H _ h1, hc_f j]
    exact (hconf_f_H j v₁ h1 (edgesConflict_symm hconf)).symm
  · rw [hc_e i, hc_H _ h2]
    exact hconf_e_H i v₂ h2 hconf
  · rw [hc_e i, hc_e j]
    exact fun heq => hconf.1 (congrArg eEdge (hce_inj heq))
  · rw [hc_e i, hc_f j]
    exact hce_ne_cf i j
  · rw [hc_f i, hc_H _ h2]
    exact hconf_f_H i v₂ h2 hconf
  · rw [hc_f i, hc_e j]
    exact (hce_ne_cf j i).symm
  · rw [hc_f i, hc_f j]
    exact hconf_ff i j hconf

private lemma apply_side_bounded_across_univ.{u₁, u₂} {K p q : ℕ}
    (h_hyz : ∀ {W : Type u₁} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (A B : Finset W), Disjoint A B → (∀ v : W, v ∈ A ∨ v ∈ B) →
      (∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) →
      (∀ a ∈ A, H.degree a ≤ p) → (∀ b ∈ B, H.degree b ≤ q) →
      ∃ c : H.edgeFinset → Fin K, IsStrongEdgeColoring H K c)
    {V : Type u₂} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (A B : Finset V) (hdisj : Disjoint A B) (hcov : ∀ v : V, v ∈ A ∨ v ∈ B)
    (hbip : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hdegA : ∀ a ∈ A, H.degree a ≤ p) (hdegB : ∀ b ∈ B, H.degree b ≤ q) :
    ∃ c : H.edgeFinset → Fin K, IsStrongEdgeColoring H K c := by
  let W' : Type u₁ := ULift.{u₁} (Fin (Fintype.card V))
  let eW : V ≃ W' := (Fintype.equivFin V).trans Equiv.ulift.symm
  let H' : SimpleGraph W' := H.comap eW.symm
  let iso : H' ≃g H := { toEquiv := eW.symm, map_rel_iff' := Iff.rfl }
  let A' : Finset W' := A.map eW.toEmbedding
  let B' : Finset W' := B.map eW.toEmbedding
  have hdisj' : Disjoint A' B' := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    rcases Finset.mem_map.mp hwA with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hwB with ⟨b, hb, heq⟩
    have hba : b = a := eW.injective heq
    exact Finset.disjoint_left.mp hdisj ha (hba ▸ hb)
  have hcov' : ∀ w : W', w ∈ A' ∨ w ∈ B' := by
    intro w
    rcases hcov (eW.symm w) with hA | hB
    · exact Or.inl (Finset.mem_map.mpr ⟨eW.symm w, hA, eW.apply_symm_apply w⟩)
    · exact Or.inr (Finset.mem_map.mpr ⟨eW.symm w, hB, eW.apply_symm_apply w⟩)
  have hbip' : ∀ u v : W', H'.Adj u v → (u ∈ A' ∧ v ∈ B') ∨ (u ∈ B' ∧ v ∈ A') := by
    intro u v hadj
    rcases hbip (eW.symm u) (eW.symm v) hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨Finset.mem_map.mpr ⟨_, hu, eW.apply_symm_apply u⟩,
        Finset.mem_map.mpr ⟨_, hv, eW.apply_symm_apply v⟩⟩
    · exact Or.inr ⟨Finset.mem_map.mpr ⟨_, hu, eW.apply_symm_apply u⟩,
        Finset.mem_map.mpr ⟨_, hv, eW.apply_symm_apply v⟩⟩
  have hdegA' : ∀ a' ∈ A', H'.degree a' ≤ p := by
    intro a' ha'
    rcases Finset.mem_map.mp ha' with ⟨a, ha, rfl⟩
    change H'.degree (eW a) ≤ p
    have hdeg_eq : H.degree (iso (eW a)) = H'.degree (eW a) := iso.degree_eq (eW a)
    have hiso_a : iso (eW a) = a := eW.symm_apply_apply a
    rw [← hdeg_eq, hiso_a]
    exact hdegA a ha
  have hdegB' : ∀ b' ∈ B', H'.degree b' ≤ q := by
    intro b' hb'
    rcases Finset.mem_map.mp hb' with ⟨b, hb, rfl⟩
    change H'.degree (eW b) ≤ q
    have hdeg_eq : H.degree (iso (eW b)) = H'.degree (eW b) := iso.degree_eq (eW b)
    have hiso_b : iso (eW b) = b := eW.symm_apply_apply b
    rw [← hdeg_eq, hiso_b]
    exact hdegB b hb
  obtain ⟨c', hc'⟩ := h_hyz H' A' B' hdisj' hcov' hbip' hdegA' hdegB'
  have hmap' : ∀ e ∈ H.edgeFinset, Sym2.map eW e ∈ H'.edgeFinset := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have hadj : H.Adj u v := H.mem_edgeFinset.mp he
    exact H'.mem_edgeFinset.mpr (by simpa [H'] using hadj)
  refine ⟨fun e => c' ⟨Sym2.map eW e.1, hmap' e.1 e.2⟩, fun e₁ e₂ hconf => ?_⟩
  refine hc' ⟨Sym2.map eW e₁.1, hmap' e₁.1 e₁.2⟩ ⟨Sym2.map eW e₂.1, hmap' e₂.1 e₂.2⟩ ?_
  rcases hconf with ⟨hne, u, hu, v, hv, huv⟩
  refine ⟨fun heq => hne ?_, eW u, Sym2.mem_map.mpr ⟨u, hu, rfl⟩,
    eW v, Sym2.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
  · dsimp only at heq
    exact (Sym2.map.injective eW.injective) heq
  · rcases huv with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr (by simpa [H'] using hadj)

/-! ### Exported Theorems -/

/-- **Headline Theorem #3 (`Theorem T1`)**:
Every finite simple bipartite graph with `oreDegree G ≤ 7` is strongly `12`-edge-colorable
provided every finite bipartite graph `H` in `Type 0` with `oreDegree H ≤ 7` and
`2 ≤ H.degree w ≤ 4` for all `w` is strongly `12`-edge-colorable. -/
theorem strong_colorable_12_of_oreDegree_le_seven_core_proof
    {V : Type*} [Fintype V]
    (h_core : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.IsBipartite → oreDegree H ≤ 7 →
      (∀ w : W, 2 ≤ H.degree w ∧ H.degree w ≤ 4) →
      ∃ c : H.edgeFinset → Fin 12, IsStrongEdgeColoring H 12 c)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (hore : oreDegree G ≤ 7) :
    ∃ c : G.edgeFinset → Fin 12, IsStrongEdgeColoring G 12 c := by
  classical
  let W₀ : Type := Fin (Fintype.card V)
  let eV : V ≃ W₀ := Fintype.equivFin V
  let G₀ : SimpleGraph W₀ := G.comap eV.symm
  let iso : G₀ ≃g G := { toEquiv := eV.symm, map_rel_iff' := Iff.rfl }
  have hbip₀ : G₀.IsBipartite := by
    rcases G.isBipartite_iff_exists_isBipartiteWith.mp hbip with ⟨s, t, hd, hm⟩
    refine G₀.isBipartite_iff_exists_isBipartiteWith.mpr
      ⟨eV.symm ⁻¹' s, eV.symm ⁻¹' t, hd.preimage _, fun _ _ h => hm h⟩
  have hore₀ : oreDegree G₀ ≤ 7 :=
    le_trans (oreDegree_le_of_forall_adj G₀ fun u v hadj₀ => by
      rw [(iso.degree_eq u).symm, (iso.degree_eq v).symm]
      exact adj_degree_add_le_oreDegree G hadj₀) hore
  have h_ind : ∀ (m : ℕ) (H : SimpleGraph W₀) [DecidableRel H.Adj],
      #H.edgeFinset = m → H.IsBipartite → oreDegree H ≤ 7 →
      ∃ c : H.edgeFinset → Fin 12, IsStrongEdgeColoring H 12 c := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro H instH hm hH_bip hH_ore
      by_cases hleaf : ∃ x : W₀, H.degree x = 1
      · rcases hleaf with ⟨x, hx⟩
        obtain ⟨b, hb_adj⟩ := H.degree_pos_iff_exists_adj x |>.mp (by omega)
        have hlt : #(restrictOut H {x}).edgeFinset < m := by
          rw [← hm]
          exact card_edgeFinset_restrictOut_lt H {x} hb_adj (Finset.mem_singleton_self x)
        refine reduce_leaf H hH_ore hx (fun d hd1 hd2 => ?_)
          (ih _ hlt (restrictOut H {x}) rfl
            (isBipartite_mono (restrictOut_le H {x}) hH_bip)
            (le_trans (oreDegree_mono (restrictOut_le H {x})) hH_ore))
        have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
        rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · push Not at hleaf
        by_cases hdeg5 : ∃ b : W₀, 5 ≤ H.degree b
        · rcases hdeg5 with ⟨b, hb5⟩
          obtain ⟨x₀, hx₀⟩ := H.degree_pos_iff_exists_adj b |>.mp (by omega)
          have hb_le5 : H.degree b ≤ 5 := by
            have hsum := adj_degree_add_le_oreDegree H hx₀
            have hx_pos : 1 ≤ H.degree x₀ := hx₀.symm.degree_pos_left
            have hx_ne1 := hleaf x₀
            omega
          have hb_eq5 : H.degree b = 5 := by omega
          have hdeg2 : ∀ x ∈ H.neighborFinset b, H.degree x = 2 := by
            intro x hx
            have hadj := (H.mem_neighborFinset b x).mp hx
            have hsum := adj_degree_add_le_oreDegree H hadj
            have hpos : 1 ≤ H.degree x := hadj.symm.degree_pos_left
            have hne1 := hleaf x
            omega
          let U := insert b (H.neighborFinset b)
          have hlt : #(restrictOut H U).edgeFinset < m := by
            rw [← hm]
            exact card_edgeFinset_restrictOut_lt H U hx₀ (Finset.mem_insert_self b _)
          exact reduce_star_deg_two H hH_bip hH_ore hb_eq5 hdeg2
            (fun b' r S M hr_eq hr_m hS_r hdisj hM_lb =>
              comb_star_ext_deg5 b' r S M hr_eq hr_m hS_r hdisj hM_lb)
            (ih _ hlt (restrictOut H U) rfl
              (isBipartite_mono (restrictOut_le H U) hH_bip)
              (le_trans (oreDegree_mono (restrictOut_le H U)) hH_ore))
        · push Not at hdeg5
          let S_pos : Set W₀ := {w : W₀ | 0 < H.degree w}
          by_cases hS_empty : IsEmpty S_pos
          · refine ⟨fun e => ?_, fun e => ?_⟩
            all_goals
              exfalso
              rcases e with ⟨e_val, he⟩
              induction e_val using Sym2.ind with | _ u v =>
              have hadj : H.Adj u v := H.mem_edgeFinset.mp he
              exact hS_empty.false ⟨u, hadj.degree_pos_left⟩
          · rw [not_isEmpty_iff] at hS_empty
            rcases hS_empty with ⟨s₀⟩
            let Hc : SimpleGraph S_pos := H.induce S_pos
            have hsup : H.support ⊆ S_pos := fun w hw =>
              (H.degree_pos_iff_mem_support w).mpr hw
            have hdeg_Hc : ∀ w : S_pos, Hc.degree w = H.degree w.1 :=
              SimpleGraph.degree_induce_of_support_subset hsup
            have hHc_bip : Hc.IsBipartite := by
              rcases H.isBipartite_iff_exists_isBipartiteWith.mp hH_bip with ⟨s, t, hd, hm⟩
              exact Hc.isBipartite_iff_exists_isBipartiteWith.mpr
                ⟨Subtype.val ⁻¹' s, Subtype.val ⁻¹' t, hd.preimage _, fun _ _ h => hm h⟩
            have hHc_ore : oreDegree Hc ≤ 7 :=
              le_trans (oreDegree_le_of_forall_adj Hc fun u v hadj => by
                rw [hdeg_Hc u, hdeg_Hc v]
                exact adj_degree_add_le_oreDegree H hadj) hH_ore
            have hHc_deg : ∀ w : S_pos, 2 ≤ Hc.degree w ∧ Hc.degree w ≤ 4 := by
              intro w
              rw [hdeg_Hc w]
              have hpos : 0 < H.degree w.1 := w.2
              have hne1 := hleaf w.1
              have hle4 := hdeg5 w.1
              omega
            obtain ⟨cc, hcc⟩ := @h_core S_pos _ Hc _ hHc_bip hHc_ore hHc_deg
            let π : W₀ → S_pos := fun u => if hu : 0 < H.degree u then ⟨u, hu⟩ else s₀
            have hπ_val : ∀ {u v : W₀}, H.Adj u v → (π u).1 = u ∧ (π v).1 = v := by
              intro u v hadj
              simp [π, hadj.degree_pos_left, hadj.degree_pos_right]
            have hmap_mem : ∀ e ∈ H.edgeFinset, Sym2.map π e ∈ Hc.edgeFinset := by
              intro e he
              induction e using Sym2.ind with | _ u v =>
              have hadj : H.Adj u v := H.mem_edgeFinset.mp he
              rcases hπ_val hadj with ⟨hu, hv⟩
              exact Hc.mem_edgeFinset.mpr (show H.Adj (π u).1 (π v).1 by rwa [hu, hv])
            have hmap_retract : ∀ e ∈ H.edgeFinset,
                Sym2.map Subtype.val (Sym2.map π e) = e := by
              intro e he
              induction e using Sym2.ind with | _ u v =>
              have hadj : H.Adj u v := H.mem_edgeFinset.mp he
              rcases hπ_val hadj with ⟨hu, hv⟩
              simp [hu, hv]
            refine ⟨fun e => cc ⟨Sym2.map π e.1, hmap_mem e.1 e.2⟩, fun e₁ e₂ hconf => ?_⟩
            refine hcc ⟨Sym2.map π e₁.1, hmap_mem e₁.1 e₁.2⟩
              ⟨Sym2.map π e₂.1, hmap_mem e₂.1 e₂.2⟩ ?_
            rcases hconf with ⟨hne, u, hu, v, hv, huv⟩
            have hu_val : (π u).1 = u := by
              rcases e₁ with ⟨e₁_v, he₁⟩
              induction e₁_v using Sym2.ind with | _ a b_v =>
              have hadj := H.mem_edgeFinset.mp he₁
              rcases Sym2.mem_iff.mp hu with rfl | rfl
              · exact (hπ_val hadj).1
              · exact (hπ_val hadj).2
            have hv_val : (π v).1 = v := by
              rcases e₂ with ⟨e₂_v, he₂⟩
              induction e₂_v using Sym2.ind with | _ a b_v =>
              have hadj := H.mem_edgeFinset.mp he₂
              rcases Sym2.mem_iff.mp hv with rfl | rfl
              · exact (hπ_val hadj).1
              · exact (hπ_val hadj).2
            refine ⟨fun heq => hne ?_, π u, Sym2.mem_map.mpr ⟨u, hu, rfl⟩,
              π v, Sym2.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
            · dsimp only at heq
              rw [← hmap_retract e₁.1 e₁.2, ← hmap_retract e₂.1 e₂.2, heq]
            · rcases huv with h_eq | hadj
              · exact Or.inl (Subtype.ext (by rw [hu_val, hv_val, h_eq]))
              · exact Or.inr (show H.Adj (π u).1 (π v).1 by rwa [hu_val, hv_val])
  obtain ⟨c₀, hc₀⟩ := h_ind #G₀.edgeFinset G₀ rfl hbip₀ hore₀
  have hmap₀ : ∀ e ∈ G.edgeFinset, Sym2.map eV e ∈ G₀.edgeFinset := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    exact G₀.mem_edgeFinset.mpr (by simpa [G₀] using hadj)
  refine ⟨fun e => c₀ ⟨Sym2.map eV e.1, hmap₀ e.1 e.2⟩, fun e₁ e₂ hconf => ?_⟩
  refine hc₀ ⟨Sym2.map eV e₁.1, hmap₀ e₁.1 e₁.2⟩ ⟨Sym2.map eV e₂.1, hmap₀ e₂.1 e₂.2⟩ ?_
  rcases hconf with ⟨hne, u, hu, v, hv, huv⟩
  refine ⟨fun heq => hne ?_, eV u, Sym2.mem_map.mpr ⟨u, hu, rfl⟩,
    eV v, Sym2.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
  · dsimp only at heq
    exact (Sym2.map.injective eV.injective) heq
  · rcases huv with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr (by simpa [G₀] using hadj)

/-- **`θ ≤ 7` Side-Bounded `(E4b)` Reduction to `Δ_B ≤ 4`**:
Reduces strong `12`-edge-coloring of bipartite graphs with `HasSideBoundedBipartition G 3` and
`oreDegree G ≤ 7` to bipartite graphs satisfying `Δ_A ≤ 3` and `Δ_B ≤ 4`. -/
theorem strong_colorable_12_of_side_three_and_oreDegree_le_seven
    (h_hyz4 : ∀ {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (A B : Finset W), Disjoint A B → (∀ v : W, v ∈ A ∨ v ∈ B) →
      (∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) →
      (∀ a ∈ A, H.degree a ≤ 3) → (∀ b ∈ B, H.degree b ≤ 4) →
      ∃ c : H.edgeFinset → Fin 12, IsStrongEdgeColoring H 12 c)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hside : HasSideBoundedBipartition G 3) (hore : oreDegree G ≤ 7) :
    ∃ c : G.edgeFinset → Fin 12, IsStrongEdgeColoring G 12 c := by
  classical
  rcases hside with ⟨A, B, hdisj, hcov, hbipG, hdegAG⟩
  have h_ind : ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      #H.edgeFinset = m → H ≤ G → oreDegree H ≤ 7 →
      ∃ c : H.edgeFinset → Fin 12, IsStrongEdgeColoring H 12 c := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro H instH hm hHG hH_ore
      have hbipH : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) :=
        fun u v h => hbipG u v (hHG h)
      have hdegAH : ∀ a ∈ A, H.degree a ≤ 3 := fun a ha =>
        le_trans (SimpleGraph.degree_le_of_le hHG) (hdegAG a ha)
      have hH_isBip : H.IsBipartite :=
        H.isBipartite_iff_exists_isBipartiteWith.mpr
          ⟨↑A, ↑B, Finset.disjoint_coe.mpr hdisj, fun u v h => hbipH u v h⟩
      by_cases hleaf : ∃ x : V, H.degree x = 1
      · rcases hleaf with ⟨x, hx⟩
        obtain ⟨b, hb_adj⟩ := H.degree_pos_iff_exists_adj x |>.mp (by omega)
        have hlt : #(restrictOut H {x}).edgeFinset < m := by
          rw [← hm]
          exact card_edgeFinset_restrictOut_lt H {x} hb_adj (Finset.mem_singleton_self x)
        refine reduce_leaf H hH_ore hx (fun d hd1 hd2 => ?_)
          (ih _ hlt (restrictOut H {x}) rfl
            (le_trans (restrictOut_le H {x}) hHG)
            (le_trans (oreDegree_mono (restrictOut_le H {x})) hH_ore))
        have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
        rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · push Not at hleaf
        by_cases hdegB : ∀ b ∈ B, H.degree b ≤ 4
        · exact @apply_side_bounded_across_univ 12 3 4 h_hyz4 V _ H instH
            A B hdisj hcov hbipH hdegAH hdegB
        · push Not at hdegB
          rcases hdegB with ⟨b, _, hb_gt4⟩
          obtain ⟨x₀, hx₀⟩ := H.degree_pos_iff_exists_adj b |>.mp (by omega)
          have hb_le5 : H.degree b ≤ 5 := by
            have hsum := adj_degree_add_le_oreDegree H hx₀
            have hx_pos : 1 ≤ H.degree x₀ := hx₀.symm.degree_pos_left
            have hx_ne1 := hleaf x₀
            omega
          have hb_eq5 : H.degree b = 5 := by omega
          have hdeg2 : ∀ x ∈ H.neighborFinset b, H.degree x = 2 := by
            intro x hx
            have hadj := (H.mem_neighborFinset b x).mp hx
            have hsum := adj_degree_add_le_oreDegree H hadj
            have hpos : 1 ≤ H.degree x := hadj.symm.degree_pos_left
            have hne1 := hleaf x
            omega
          let U := insert b (H.neighborFinset b)
          have hlt : #(restrictOut H U).edgeFinset < m := by
            rw [← hm]
            exact card_edgeFinset_restrictOut_lt H U hx₀ (Finset.mem_insert_self b _)
          exact reduce_star_deg_two H hH_isBip hH_ore hb_eq5 hdeg2
            (fun b' r S M hr_eq hr_m hS_r hdisj' hM_lb =>
              comb_star_ext_deg5 b' r S M hr_eq hr_m hS_r hdisj' hM_lb)
            (ih _ hlt (restrictOut H U) rfl
              (le_trans (restrictOut_le H U) hHG)
              (le_trans (oreDegree_mono (restrictOut_le H U)) hH_ore))
  exact @h_ind #G.edgeFinset G _ rfl le_rfl hore

/-- **`θ ≤ 6` Side-Bounded `4`-Leaf `T1'` Reduction to `Δ_B ≤ 3` (`K = 9`)**:
Reduces strong `9`-edge-coloring of bipartite graphs with `HasSideBoundedBipartition G 3` and
`oreDegree G ≤ 6` to bipartite graphs satisfying `Δ_A ≤ 3` and `Δ_B ≤ 3`. -/
theorem strong_colorable_9_of_side_three_and_oreDegree_le_six
    (h_hyz3 : ∀ {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (A B : Finset W), Disjoint A B → (∀ v : W, v ∈ A ∨ v ∈ B) →
      (∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) →
      (∀ a ∈ A, H.degree a ≤ 3) → (∀ b ∈ B, H.degree b ≤ 3) →
      ∃ c : H.edgeFinset → Fin 9, IsStrongEdgeColoring H 9 c)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hside : HasSideBoundedBipartition G 3) (hore : oreDegree G ≤ 6) :
    ∃ c : G.edgeFinset → Fin 9, IsStrongEdgeColoring G 9 c := by
  classical
  rcases hside with ⟨A, B, hdisj, hcov, hbipG, hdegAG⟩
  have h_ind : ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      #H.edgeFinset = m → H ≤ G → oreDegree H ≤ 6 →
      ∃ c : H.edgeFinset → Fin 9, IsStrongEdgeColoring H 9 c := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro H instH hm hHG hH_ore
      have hbipH : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) :=
        fun u v h => hbipG u v (hHG h)
      have hdegAH : ∀ a ∈ A, H.degree a ≤ 3 := fun a ha =>
        le_trans (SimpleGraph.degree_le_of_le hHG) (hdegAG a ha)
      have hH_isBip : H.IsBipartite :=
        H.isBipartite_iff_exists_isBipartiteWith.mpr
          ⟨↑A, ↑B, Finset.disjoint_coe.mpr hdisj, fun u v h => hbipH u v h⟩
      by_cases hleaf : ∃ x : V, H.degree x = 1
      · rcases hleaf with ⟨x, hx⟩
        obtain ⟨b, hb_adj⟩ := H.degree_pos_iff_exists_adj x |>.mp (by omega)
        have hlt : #(restrictOut H {x}).edgeFinset < m := by
          rw [← hm]
          exact card_edgeFinset_restrictOut_lt H {x} hb_adj (Finset.mem_singleton_self x)
        refine reduce_leaf H hH_ore hx (fun d hd1 hd2 => ?_)
          (ih _ hlt (restrictOut H {x}) rfl
            (le_trans (restrictOut_le H {x}) hHG)
            (le_trans (oreDegree_mono (restrictOut_le H {x})) hH_ore))
        have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
        rcases hd_cases with rfl | rfl | rfl | rfl | rfl <;> omega
      · push Not at hleaf
        by_cases hdegB : ∀ b ∈ B, H.degree b ≤ 3
        · exact @apply_side_bounded_across_univ 9 3 3 h_hyz3 V _ H instH
            A B hdisj hcov hbipH hdegAH hdegB
        · push Not at hdegB
          rcases hdegB with ⟨b, _, hb_gt3⟩
          obtain ⟨x₀, hx₀⟩ := H.degree_pos_iff_exists_adj b |>.mp (by omega)
          have hb_le4 : H.degree b ≤ 4 := by
            have hsum := adj_degree_add_le_oreDegree H hx₀
            have hx_pos : 1 ≤ H.degree x₀ := hx₀.symm.degree_pos_left
            have hx_ne1 := hleaf x₀
            omega
          have hb_eq4 : H.degree b = 4 := by omega
          have hdeg2 : ∀ x ∈ H.neighborFinset b, H.degree x = 2 := by
            intro x hx
            have hadj := (H.mem_neighborFinset b x).mp hx
            have hsum := adj_degree_add_le_oreDegree H hadj
            have hpos : 1 ≤ H.degree x := hadj.symm.degree_pos_left
            have hne1 := hleaf x
            omega
          let U := insert b (H.neighborFinset b)
          have hlt : #(restrictOut H U).edgeFinset < m := by
            rw [← hm]
            exact card_edgeFinset_restrictOut_lt H U hx₀ (Finset.mem_insert_self b _)
          exact reduce_star_deg_two H hH_isBip hH_ore hb_eq4 hdeg2
            (fun b' r S M hr_eq hr_m hS_r hdisj' hM_lb =>
              comb_star_ext_deg4 b' r S M hr_eq hr_m hS_r hdisj' hM_lb)
            (ih _ hlt (restrictOut H U) rfl
              (le_trans (restrictOut_le H U) hHG)
              (le_trans (oreDegree_mono (restrictOut_le H U)) hH_ore))
  exact @h_ind #G.edgeFinset G _ rfl le_rfl hore

end BipartiteStrongEdge
