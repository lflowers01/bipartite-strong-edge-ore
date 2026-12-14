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
# Connectedness Theorem `T2`: Closing `θ(G) ≤ 8` (`K = 16`) for `min(Δ_A, Δ_B) ≤ 3`

Proves Theorem `T2` (`strong_colorable_16_of_side_three_and_oreDegree_le_eight`):
1. `hasSideBounded_two_of_connected_degree_six_closed`: when `B₆ = {b ∈ B | d_H(b) = 6}` is
   nonempty and closed under two-step adjacency (`N_H(N_H(B₆)) ⊆ B₆`) in a connected bipartite
   graph `H` of Ore-degree `≤ 8`, `B₆ ∪ N_H(B₆)` is clopen and covers `V`, forcing `Δ_A(H) ≤ 2`.
2. When `N_H(N_H(B₆)) ⊆ B₆` holds without connectedness, `S = B₆ ∪ N_H(B₆)` partitions `H` into
   two conflict-disjoint clopen induced subgraphs: `H[S]` with `Δ_A ≤ 2` (colored in `≤ 16` colors
   by `adnan_wang_of_min_part_maxDegree_le_two_proof`) and `H[Sᶜ]` with `Δ_B ≤ 5` (colored in
   `15 ≤ 16` colors by `h_hyz5`).
3. When a bridge vertex `x₁ ∈ N_H(b)` (`b ∈ B₆`) has its second neighbor `b'₁` of degree `≤ 5`,
   deleting `H.incidenceSet x₁` and recoloring at most one incident edge at `b` in `H - x₁` lifts
   any strong `16`-coloring of `H - x₁` to `H`.
-/

public section

namespace BipartiteStrongEdge

open Finset SimpleGraph

/-- In a connected bipartite graph `H` with `oreDegree H ≤ 8`, if `B₆ = {b ∈ B | H.degree b = 6}`
is nonempty and `N_H(N_H(B₆)) ⊆ B₆`, then `B₆ ∪ N_H(B₆) = univ` and `HasSideBoundedBipartition H 2`
holds. -/
theorem hasSideBounded_two_of_connected_degree_six_closed
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected)
    {A B : Finset V} (hdisj : Disjoint A B) (hcov : ∀ v : V, v ∈ A ∨ v ∈ B)
    (hbip : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hore : oreDegree H ≤ 8)
    (hne : (B.filter (fun b => H.degree b = 6)).Nonempty)
    (hclosed : ∀ b ∈ B.filter (fun b => H.degree b = 6),
      ∀ x ∈ H.neighborFinset b, ∀ b' ∈ H.neighborFinset x,
        b' ∈ B.filter (fun b => H.degree b = 6)) :
    HasSideBoundedBipartition H 2 := by
  let B₆ : Finset V := B.filter (fun b => H.degree b = 6)
  let S : Finset V := B₆ ∪ B₆.biUnion (fun b => H.neighborFinset b)
  have hstep : ∀ {u v : V}, u ∈ S → H.Adj u v → v ∈ S := by
    intro u v hu huv
    rcases mem_union.mp hu with huB₆ | huN
    · exact mem_union_right _ (mem_biUnion.mpr ⟨u, huB₆, (H.mem_neighborFinset u v).mpr huv⟩)
    · rcases mem_biUnion.mp huN with ⟨b, hbB₆, hub⟩
      exact mem_union_left _ (hclosed b hbB₆ u hub v ((H.mem_neighborFinset u v).mpr huv))
  have hwalk : ∀ {u v : V} (p : H.Walk u v), u ∈ S → v ∈ S := by
    intro u v p
    induction p with
    | nil => exact id
    | cons hadj p' ih => exact fun hu => ih (hstep hu hadj)
  obtain ⟨b₀, hb₀⟩ := hne
  have hb₀S : b₀ ∈ S := mem_union_left _ hb₀
  have hS_univ : ∀ v : V, v ∈ S := fun v =>
    let ⟨p⟩ := hconn b₀ v
    hwalk p hb₀S
  refine ⟨A, B, hdisj, hcov, hbip, fun a haA => ?_⟩
  rcases mem_union.mp (hS_univ a) with haB₆ | haN
  · exact False.elim (Finset.disjoint_left.mp hdisj haA (mem_filter.mp haB₆).1)
  · rcases mem_biUnion.mp haN with ⟨b, hbB₆, hab_mem⟩
    have hba : H.Adj b a := (H.mem_neighborFinset b a).mp hab_mem
    have hdb : H.degree b = 6 := (mem_filter.mp hbB₆).2
    have hsum := (degree_add_degree_le_oreDegree H hba).trans hore
    omega

private theorem insertEdge_of_badImage_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {S : Finset (Sym2 V)} {e₀ : Sym2 V} (_he₀ : e₀ ∉ S) {k : ℕ}
    {c : ↥S → Fin k} (hc : IsStrongOn G S k c)
    (hlt : ∀ [DecidablePred (fun s : ↥S => EdgesConflict G e₀ s.1)],
      #((univ.filter (fun s : ↥S => EdgesConflict G e₀ s.1)).image c) < k) :
    ∃ c' : ↥(insert e₀ S) → Fin k, IsStrongOn G (insert e₀ S) k c' := by
  classical
  let badSub : Finset ↥S := univ.filter (fun s => EdgesConflict G e₀ s.1)
  have himg_lt : #(badSub.image c) < #(univ : Finset (Fin k)) := by
    simpa [badSub] using hlt
  obtain ⟨col₀, _, hcol₀⟩ := exists_mem_notMem_of_card_lt_card himg_lt
  let c' : ↥(insert e₀ S) → Fin k := fun e =>
    if h : e.1 = e₀ then col₀
    else c ⟨e.1, (mem_insert.mp e.2).resolve_left h⟩
  refine ⟨c', fun e₁ e₂ hconf => ?_⟩
  by_cases h₁ : e₁.1 = e₀
  · by_cases h₂ : e₂.1 = e₀
    · exact False.elim (hconf.1 (h₁.trans h₂.symm))
    · simp only [c', h₁, h₂, ↓reduceDIte]
      intro heq
      let s₂ : ↥S := ⟨e₂.1, (mem_insert.mp e₂.2).resolve_left h₂⟩
      have hs₂ : s₂ ∈ badSub := mem_filter.mpr ⟨mem_univ _, h₁ ▸ hconf⟩
      exact hcol₀ (heq ▸ mem_image_of_mem c hs₂)
  · by_cases h₂ : e₂.1 = e₀
    · simp only [c', h₁, h₂, ↓reduceDIte]
      intro heq
      let s₁ : ↥S := ⟨e₁.1, (mem_insert.mp e₁.2).resolve_left h₁⟩
      have hs₁ : s₁ ∈ badSub := mem_filter.mpr ⟨mem_univ _, h₂ ▸ hconf.symm⟩
      exact hcol₀ (heq.symm ▸ mem_image_of_mem c hs₁)
    · simp only [c', h₁, h₂, ↓reduceDIte]
      exact hc ⟨e₁.1, (mem_insert.mp e₁.2).resolve_left h₁⟩
        ⟨e₂.1, (mem_insert.mp e₂.2).resolve_left h₂⟩ hconf

/-- **Theorem `T2`**: every finite simple bipartite graph `G` with `HasSideBoundedBipartition G 3`
and `oreDegree G ≤ 8` is strongly `16`-edge-colorable, given the `(3, 5)` `15`-coloring bound
`h_hyz5`. -/
theorem strong_colorable_16_of_side_three_and_oreDegree_le_eight
    (h_hyz5 : ∀ {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (A B : Finset W), Disjoint A B → (∀ v : W, v ∈ A ∨ v ∈ B) →
      (∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) →
      (∀ a ∈ A, H.degree a ≤ 3) → (∀ b ∈ B, H.degree b ≤ 5) →
      ∃ c : H.edgeFinset → Fin 15, IsStrongEdgeColoring H 15 c)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hside : HasSideBoundedBipartition G 3) (hore : oreDegree G ≤ 8) :
    ∃ c : G.edgeFinset → Fin 16, IsStrongEdgeColoring G 16 c := by
  classical
  suffices hgen : ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      #H.edgeFinset = m → HasSideBoundedBipartition H 3 → oreDegree H ≤ 8 →
      ∃ c : H.edgeFinset → Fin 16, IsStrongEdgeColoring H 16 c from
    hgen #G.edgeFinset G rfl hside hore
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro H _ hm hsideH horeH
    by_cases hleaf : ∃ x : V, H.degree x = 1
    · obtain ⟨x, hx1⟩ := hleaf
      obtain ⟨b, hxb⟩ := (H.degree_pos_iff_exists_adj x).mp (by omega)
      have hlt : #(conflictFinset H s(x, b)) < 16 := by
        simpa using conflictFinset_card_lt_of_degree_eq_one H hsideH.isBipartite horeH hx1 hxb
      let H' := H.deleteIncidenceSet x
      have hm' : #H'.edgeFinset < m := by
        rw [← hm]
        refine card_lt_card ⟨edgeFinset_mono (H.deleteIncidenceSet_le x), ?_⟩
        intro hsub
        have hmem : s(x, b) ∈ H'.edgeFinset := hsub (mem_edgeFinset.mpr hxb)
        rw [mem_edgeFinset, H.edgeSet_deleteIncidenceSet x] at hmem
        exact hmem.2 ⟨hxb, Sym2.mem_mk_left x b⟩
      have hcol' := ih #H'.edgeFinset hm' H' rfl
        (hsideH.mono_graph (H.deleteIncidenceSet_le x))
        ((oreDegree_deleteIncidenceSet_le H x).trans horeH)
      exact extend_coloring_of_degree_eq_one H hx1 hxb hlt hcol'
    · push Not at hleaf
      rcases hsideH with ⟨A, B, hdisj, hcov, hbip, hdegA⟩
      have hdeg_le6 : ∀ w : V, H.degree w ≤ 6 := by
        intro w
        by_cases hw0 : H.degree w = 0
        · omega
        · obtain ⟨z, hwz⟩ := (H.degree_pos_iff_exists_adj w).mp (by omega)
          have hz_pos := hwz.degree_pos_right
          have hz_ne1 := hleaf z
          have hsum := (degree_add_degree_le_oreDegree H hwz).trans horeH
          omega
      let B₆ : Finset V := B.filter (fun b => H.degree b = 6)
      by_cases hclosed : ∀ b ∈ B₆, ∀ x ∈ H.neighborFinset b, ∀ b' ∈ H.neighborFinset x, b' ∈ B₆
      · let S : Finset V := B₆ ∪ B₆.biUnion (fun b => H.neighborFinset b)
        have hS_step : ∀ {u v : V}, u ∈ S → H.Adj u v → v ∈ S := by
          intro u v hu huv
          rcases mem_union.mp hu with huB₆ | huN
          · exact mem_union_right _
              (mem_biUnion.mpr ⟨u, huB₆, (H.mem_neighborFinset u v).mpr huv⟩)
          · rcases mem_biUnion.mp huN with ⟨b, hbB₆, hub⟩
            exact mem_union_left _
              (hclosed b hbB₆ u hub v ((H.mem_neighborFinset u v).mpr huv))
        let T : Finset V := univ \ S
        let H₁ : SimpleGraph ↥S := H.induce (S : Set V)
        let H₂ : SimpleGraph ↥T := H.induce (T : Set V)
        have hdeg₁_le : ∀ u : ↥S, H₁.degree u ≤ H.degree u.1 := by
          intro u
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
          have hinj : Set.InjOn (fun z : ↥S => z.1) ((H₁.neighborFinset u) : Set ↥S) :=
            fun _ _ _ _ h => Subtype.ext h
          rw [← card_image_of_injOn hinj]
          refine card_le_card (fun z hz => ?_)
          rcases mem_image.mp hz with ⟨z', hz', rfl⟩
          exact (H.mem_neighborFinset u.1 z'.1).mpr ((H₁.mem_neighborFinset u z').mp hz')
        have hdeg₂_le : ∀ u : ↥T, H₂.degree u ≤ H.degree u.1 := by
          intro u
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
          have hinj : Set.InjOn (fun z : ↥T => z.1) ((H₂.neighborFinset u) : Set ↥T) :=
            fun _ _ _ _ h => Subtype.ext h
          rw [← card_image_of_injOn hinj]
          refine card_le_card (fun z hz => ?_)
          rcases mem_image.mp hz with ⟨z', hz', rfl⟩
          exact (H.mem_neighborFinset u.1 z'.1).mpr ((H₂.mem_neighborFinset u z').mp hz')
        have hside₁ : HasSideBoundedBipartition H₁ 2 := by
          let A₁ : Finset ↥S := univ.filter (fun u : ↥S => u.1 ∈ A)
          let B₁ : Finset ↥S := univ.filter (fun u : ↥S => u.1 ∈ B)
          refine ⟨A₁, B₁, ?_, ?_, ?_, ?_⟩
          · rw [Finset.disjoint_left]
            intro u huA huB
            exact Finset.disjoint_left.mp hdisj (mem_filter.mp huA).2 (mem_filter.mp huB).2
          · intro u
            rcases hcov u.1 with hA | hB
            · exact Or.inl (mem_filter.mpr ⟨mem_univ u, hA⟩)
            · exact Or.inr (mem_filter.mpr ⟨mem_univ u, hB⟩)
          · intro u v huv
            rcases hbip u.1 v.1 huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
            · exact Or.inl ⟨mem_filter.mpr ⟨mem_univ u, huA⟩, mem_filter.mpr ⟨mem_univ v, hvB⟩⟩
            · exact Or.inr ⟨mem_filter.mpr ⟨mem_univ u, huB⟩, mem_filter.mpr ⟨mem_univ v, hvA⟩⟩
          · intro a ha
            have haA : a.1 ∈ A := (mem_filter.mp ha).2
            rcases mem_union.mp a.2 with haB₆ | haN
            · exact False.elim (Finset.disjoint_left.mp hdisj haA (mem_filter.mp haB₆).1)
            · rcases mem_biUnion.mp haN with ⟨b, hbB₆, hab_mem⟩
              have hba : H.Adj b a.1 := (H.mem_neighborFinset b a.1).mp hab_mem
              have hdb : H.degree b = 6 := (mem_filter.mp hbB₆).2
              have hsum := (degree_add_degree_le_oreDegree H hba).trans horeH
              have hle := hdeg₁_le a
              omega
        obtain ⟨c₁₀, hc₁₀⟩ := adnan_wang_of_min_part_maxDegree_le_two_proof H₁ hside₁
        have hore₁ : oreDegree H₁ ≤ 8 := (oreDegree_induce_le H (S : Set V)).trans horeH
        have hsq₁ : (oreDegree H₁) ^ 2 / 4 ≤ 16 := by
          have hle64 : (oreDegree H₁) ^ 2 ≤ 64 := by
            have := Nat.mul_le_mul hore₁ hore₁
            simpa [pow_two] using this
          omega
        obtain ⟨c₁, hc₁⟩ := hc₁₀.mono_colors hsq₁
        let A₂ : Finset ↥T := univ.filter (fun u : ↥T => u.1 ∈ A)
        let B₂ : Finset ↥T := univ.filter (fun u : ↥T => u.1 ∈ B)
        have hdisj₂ : Disjoint A₂ B₂ := by
          rw [Finset.disjoint_left]
          intro u huA huB
          exact Finset.disjoint_left.mp hdisj (mem_filter.mp huA).2 (mem_filter.mp huB).2
        have hcov₂ : ∀ u : ↥T, u ∈ A₂ ∨ u ∈ B₂ := by
          intro u
          rcases hcov u.1 with hA | hB
          · exact Or.inl (mem_filter.mpr ⟨mem_univ u, hA⟩)
          · exact Or.inr (mem_filter.mpr ⟨mem_univ u, hB⟩)
        have hbip₂ : ∀ u v : ↥T, H₂.Adj u v → (u ∈ A₂ ∧ v ∈ B₂) ∨ (u ∈ B₂ ∧ v ∈ A₂) := by
          intro u v huv
          rcases hbip u.1 v.1 huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
          · exact Or.inl ⟨mem_filter.mpr ⟨mem_univ u, huA⟩, mem_filter.mpr ⟨mem_univ v, hvB⟩⟩
          · exact Or.inr ⟨mem_filter.mpr ⟨mem_univ u, huB⟩, mem_filter.mpr ⟨mem_univ v, hvA⟩⟩
        have hA₂ : ∀ a ∈ A₂, H₂.degree a ≤ 3 := fun a ha =>
          (hdeg₂_le a).trans (hdegA a.1 (mem_filter.mp ha).2)
        have hB₂ : ∀ b ∈ B₂, H₂.degree b ≤ 5 := by
          intro b hb
          have hbB : b.1 ∈ B := (mem_filter.mp hb).2
          have hb_notS : b.1 ∉ S := (mem_sdiff.mp b.2).2
          have hb_ne6 : H.degree b.1 ≠ 6 := fun h6 =>
            hb_notS (mem_union_left _ (mem_filter.mpr ⟨hbB, h6⟩))
          have hle6 := hdeg_le6 b.1
          have hleH := hdeg₂_le b
          omega
        obtain ⟨c₂₀, hc₂₀⟩ := bipartite_strong_colorable_ulift H₂ A₂ B₂ hdisj₂ hcov₂ hbip₂ hA₂ hB₂
          h_hyz5
        obtain ⟨c₂, hc₂⟩ := hc₂₀.mono_colors (by decide : 15 ≤ 16)
        have hedge_end : ∀ e : H.edgeFinset, ∃ u v : V, H.Adj u v ∧ e.1 = s(u, v) := by
          intro ⟨e, he⟩
          induction e using Sym2.ind with
          | _ u v => exact ⟨u, v, mem_edgeFinset.mp he, rfl⟩
        let uEnd (e : H.edgeFinset) : V := Classical.choose (hedge_end e)
        let vEnd (e : H.edgeFinset) : V := Classical.choose (Classical.choose_spec (hedge_end e))
        have huv_spec : ∀ e : H.edgeFinset, H.Adj (uEnd e) (vEnd e) ∧ e.1 = s(uEnd e, vEnd e) :=
          fun e => Classical.choose_spec (Classical.choose_spec (hedge_end e))
        have hmem_S_iff : ∀ (e : H.edgeFinset) {w : V}, w ∈ e.1 → (w ∈ S ↔ uEnd e ∈ S) := by
          intro e w hw
          rcases huv_spec e with ⟨hadj, heq⟩
          rw [heq] at hw
          rcases Sym2.mem_iff.mp hw with rfl | rfl
          · exact Iff.rfl
          · exact ⟨fun hv => hS_step hv hadj.symm, fun hu => hS_step hu hadj⟩
        let toH₁ (e : H.edgeFinset) (huS : uEnd e ∈ S) : H₁.edgeFinset :=
          have hvS : vEnd e ∈ S := hS_step huS (huv_spec e).1
          ⟨s(⟨uEnd e, huS⟩, ⟨vEnd e, hvS⟩), mem_edgeFinset.mpr (huv_spec e).1⟩
        let toH₂ (e : H.edgeFinset) (huS : uEnd e ∉ S) : H₂.edgeFinset :=
          have huT : uEnd e ∈ T := mem_sdiff.mpr ⟨mem_univ _, huS⟩
          have hvT : vEnd e ∈ T := mem_sdiff.mpr
            ⟨mem_univ _, fun hvS => huS (hS_step hvS (huv_spec e).1.symm)⟩
          ⟨s(⟨uEnd e, huT⟩, ⟨vEnd e, hvT⟩), mem_edgeFinset.mpr (huv_spec e).1⟩
        let col (e : H.edgeFinset) : Fin 16 :=
          if huS : uEnd e ∈ S then c₁ (toH₁ e huS) else c₂ (toH₂ e huS)
        refine ⟨col, fun e₁ e₂ hconf => ?_⟩
        rcases hconf with ⟨hne, x, hx, y, hy, hxy⟩
        have hx_iff := hmem_S_iff e₁ hx
        have hy_iff := hmem_S_iff e₂ hy
        have hsame : uEnd e₁ ∈ S ↔ uEnd e₂ ∈ S := by
          rw [← hx_iff, ← hy_iff]
          rcases hxy with rfl | hadj
          · exact Iff.rfl
          · exact ⟨fun hxS => hS_step hxS hadj, fun hyS => hS_step hyS hadj.symm⟩
        by_cases hu₁S : uEnd e₁ ∈ S
        · have hu₂S : uEnd e₂ ∈ S := hsame.mp hu₁S
          simp only [col, hu₁S, hu₂S, ↓reduceDIte]
          apply hc₁ (toH₁ e₁ hu₁S) (toH₁ e₂ hu₂S)
          have hxS : x ∈ S := hx_iff.mpr hu₁S
          have hyS : y ∈ S := hy_iff.mpr hu₂S
          have hne₁ : (toH₁ e₁ hu₁S).1 ≠ (toH₁ e₂ hu₂S).1 := by
            intro heq
            have hmap := congrArg (Sym2.map (fun z : ↥S => z.1)) heq
            change s(uEnd e₁, vEnd e₁) = s(uEnd e₂, vEnd e₂) at hmap
            exact hne ((huv_spec e₁).2.trans (hmap.trans (huv_spec e₂).2.symm))
          have hx_mem₁ : (⟨x, hxS⟩ : ↥S) ∈ (toH₁ e₁ hu₁S).1 := by
            have hx_pair : x ∈ s(uEnd e₁, vEnd e₁) := (huv_spec e₁).2 ▸ hx
            rcases Sym2.mem_iff.mp hx_pair with hxu | hxv
            · exact Sym2.mem_iff.mpr (Or.inl (Subtype.ext hxu))
            · exact Sym2.mem_iff.mpr (Or.inr (Subtype.ext hxv))
          have hy_mem₁ : (⟨y, hyS⟩ : ↥S) ∈ (toH₁ e₂ hu₂S).1 := by
            have hy_pair : y ∈ s(uEnd e₂, vEnd e₂) := (huv_spec e₂).2 ▸ hy
            rcases Sym2.mem_iff.mp hy_pair with hyu | hyv
            · exact Sym2.mem_iff.mpr (Or.inl (Subtype.ext hyu))
            · exact Sym2.mem_iff.mpr (Or.inr (Subtype.ext hyv))
          refine ⟨hne₁, ⟨x, hxS⟩, hx_mem₁, ⟨y, hyS⟩, hy_mem₁, ?_⟩
          rcases hxy with rfl | hadj
          · exact Or.inl rfl
          · exact Or.inr hadj
        · have hu₂S : uEnd e₂ ∉ S := fun h => hu₁S (hsame.mpr h)
          simp only [col, hu₁S, hu₂S, ↓reduceDIte]
          apply hc₂ (toH₂ e₁ hu₁S) (toH₂ e₂ hu₂S)
          have hxT : x ∈ T := mem_sdiff.mpr ⟨mem_univ x, fun h => hu₁S (hx_iff.mp h)⟩
          have hyT : y ∈ T := mem_sdiff.mpr ⟨mem_univ y, fun h => hu₂S (hy_iff.mp h)⟩
          have hne₂ : (toH₂ e₁ hu₁S).1 ≠ (toH₂ e₂ hu₂S).1 := by
            intro heq
            have hmap := congrArg (Sym2.map (fun z : ↥T => z.1)) heq
            change s(uEnd e₁, vEnd e₁) = s(uEnd e₂, vEnd e₂) at hmap
            exact hne ((huv_spec e₁).2.trans (hmap.trans (huv_spec e₂).2.symm))
          have hx_mem₂ : (⟨x, hxT⟩ : ↥T) ∈ (toH₂ e₁ hu₁S).1 := by
            have hx_pair : x ∈ s(uEnd e₁, vEnd e₁) := (huv_spec e₁).2 ▸ hx
            rcases Sym2.mem_iff.mp hx_pair with hxu | hxv
            · exact Sym2.mem_iff.mpr (Or.inl (Subtype.ext hxu))
            · exact Sym2.mem_iff.mpr (Or.inr (Subtype.ext hxv))
          have hy_mem₂ : (⟨y, hyT⟩ : ↥T) ∈ (toH₂ e₂ hu₂S).1 := by
            have hy_pair : y ∈ s(uEnd e₂, vEnd e₂) := (huv_spec e₂).2 ▸ hy
            rcases Sym2.mem_iff.mp hy_pair with hyu | hyv
            · exact Sym2.mem_iff.mpr (Or.inl (Subtype.ext hyu))
            · exact Sym2.mem_iff.mpr (Or.inr (Subtype.ext hyv))
          refine ⟨hne₂, ⟨x, hxT⟩, hx_mem₂, ⟨y, hyT⟩, hy_mem₂, ?_⟩
          rcases hxy with rfl | hadj
          · exact Or.inl rfl
          · exact Or.inr hadj
      · push Not at hclosed
        obtain ⟨b, hbB₆, x₁, hx₁_nb, b'₁, hb'₁_nx, hb'₁_notB₆⟩ := hclosed
        rcases mem_filter.mp hbB₆ with ⟨hbB, hdb6⟩
        have hbx₁ : H.Adj b x₁ := (H.mem_neighborFinset b x₁).mp hx₁_nb
        have hx₁b : H.Adj x₁ b := hbx₁.symm
        have hx₁A : x₁ ∈ A := by
          rcases hbip x₁ b hx₁b with ⟨h, _⟩ | ⟨_, hbA⟩
          · exact h
          · exact False.elim (Finset.disjoint_left.mp hdisj hbA hbB)
        have hx₁_deg2 : H.degree x₁ = 2 := by
          have hx_pos := hx₁b.degree_pos_left
          have hx_ne1 := hleaf x₁
          have hsum := (degree_add_degree_le_oreDegree H hx₁b).trans horeH
          omega
        have hx₁b'₁ : H.Adj x₁ b'₁ := (H.mem_neighborFinset x₁ b'₁).mp hb'₁_nx
        have hb'₁B : b'₁ ∈ B := by
          rcases hbip x₁ b'₁ hx₁b'₁ with ⟨_, h⟩ | ⟨hx₁B, _⟩
          · exact h
          · exact False.elim (Finset.disjoint_left.mp hdisj hx₁A hx₁B)
        have hdb'₁_le5 : H.degree b'₁ ≤ 5 := by
          have hne6 : H.degree b'₁ ≠ 6 := fun h6 =>
            hb'₁_notB₆ (mem_filter.mpr ⟨hb'₁B, h6⟩)
          have hle6 := hdeg_le6 b'₁
          omega
        have hbb'₁ : b ≠ b'₁ := fun heq => by
          rw [heq] at hdb6
          omega
        have hNx₁ : H.neighborFinset x₁ = {b, b'₁} := by
          symm
          apply eq_of_subset_of_card_le
          · intro w hw
            rcases mem_insert.mp hw with rfl | hw'
            · exact (H.mem_neighborFinset x₁ w).mpr hx₁b
            · rw [mem_singleton.mp hw']
              exact hb'₁_nx
          · rw [card_neighborFinset_eq_degree, hx₁_deg2, card_pair hbb'₁]
        let H' := H.deleteIncidenceSet x₁
        have hm' : #H'.edgeFinset < m := by
          rw [← hm]
          refine card_lt_card ⟨edgeFinset_mono (H.deleteIncidenceSet_le x₁), ?_⟩
          intro hsub
          have hmem : s(x₁, b) ∈ H'.edgeFinset := hsub (mem_edgeFinset.mpr hx₁b)
          rw [mem_edgeFinset, H.edgeSet_deleteIncidenceSet x₁] at hmem
          exact hmem.2 ⟨hx₁b, Sym2.mem_mk_left x₁ b⟩
        have hsideH' : HasSideBoundedBipartition H' 3 :=
          HasSideBoundedBipartition.mono_graph (H.deleteIncidenceSet_le x₁)
            ⟨A, B, hdisj, hcov, hbip, hdegA⟩
        obtain ⟨c₀, hc₀⟩ := ih #H'.edgeFinset hm' H' rfl hsideH'
          ((oreDegree_deleteIncidenceSet_le H x₁).trans horeH)
        let Fconf : Finset H'.edgeFinset :=
          univ.filter (fun g => EdgesConflict H s(x₁, b'₁) g.1)
        let Ib : Finset H'.edgeFinset := univ.filter (fun g => b ∈ g.1)
        have hIb_sub_F : Ib ⊆ Fconf := by
          intro g hg
          have hbg : b ∈ g.1 := (mem_filter.mp hg).2
          have hg_set : g.1 ∈ H'.edgeSet := mem_edgeFinset.mp g.2
          rw [H.edgeSet_deleteIncidenceSet x₁] at hg_set
          have hne_fg : s(x₁, b'₁) ≠ g.1 := by
            intro heq
            exact hg_set.2 ⟨hg_set.1, heq ▸ Sym2.mem_mk_left x₁ b'₁⟩
          exact mem_filter.mpr ⟨mem_univ g,
            ⟨hne_fg, x₁, Sym2.mem_mk_left x₁ b'₁, b, hbg, Or.inr hx₁b⟩⟩
        have hNb_H' : H'.neighborFinset b = (H.neighborFinset b).erase x₁ := by
          ext y
          simp only [mem_neighborFinset, H', H.deleteIncidenceSet_adj, mem_erase]
          constructor
          · rintro ⟨hby, _, hyx₁⟩
            exact ⟨hyx₁, hby⟩
          · rintro ⟨hyx₁, hby⟩
            refine ⟨hby, ?_, hyx₁⟩
            rintro rfl
            exact Finset.disjoint_left.mp hdisj hx₁A hbB
        have hdeg_b_H' : H'.degree b = 5 := by
          rw [← card_neighborFinset_eq_degree, hNb_H', card_erase_of_mem hx₁_nb,
            card_neighborFinset_eq_degree, hdb6]
        have hc₀_inj_Ib : Set.InjOn c₀ (Ib : Set H'.edgeFinset) := by
          intro g₁ hg₁ g₂ hg₂ heq
          by_contra hne
          apply hc₀ g₁ g₂ ?_ heq
          exact ⟨fun h => hne (Subtype.ext h), b, (mem_filter.mp hg₁).2,
            b, (mem_filter.mp hg₂).2, Or.inl rfl⟩
        have hF_sdiff_le12 : #(Fconf \ Ib) ≤ 12 := by
          let Rb : Finset (Sym2 V) := ((H.neighborFinset b'₁).erase x₁).biUnion
            (fun y => H'.incidenceFinset y)
          let Fsd : Finset H'.edgeFinset := Fconf \ Ib
          have hinj : Set.InjOn (fun g : H'.edgeFinset => g.1) (Fsd : Set H'.edgeFinset) :=
            fun _ _ _ _ h => Subtype.ext h
          have himg_sub : Fsd.image (fun g => g.1) ⊆ Rb := by
            intro f hf
            rcases mem_image.mp hf with ⟨g, hg_sd, rfl⟩
            rcases mem_sdiff.mp hg_sd with ⟨hgF, hg_notIb⟩
            have hg_conf : EdgesConflict H s(x₁, b'₁) g.1 := (mem_filter.mp hgF).2
            have hbg_not : b ∉ g.1 := fun h => hg_notIb (mem_filter.mpr ⟨mem_univ g, h⟩)
            have hg_set : g.1 ∈ H'.edgeSet := mem_edgeFinset.mp g.2
            have hxg_not : x₁ ∉ g.1 := by
              intro hx
              rw [H.edgeSet_deleteIncidenceSet x₁] at hg_set
              exact hg_set.2 ⟨hg_set.1, hx⟩
            rcases (edgesConflict_adj_iff_mem_neighborUnion H hx₁b'₁ g.1).mp hg_conf with
              ⟨_, w, hwg, hwu⟩
            rcases mem_union.mp hwu with hwx | hwb'
            · rw [hNx₁] at hwx
              rcases mem_insert.mp hwx with rfl | hwb'_eq
              · exact False.elim (hbg_not hwg)
              · rw [mem_singleton.mp hwb'_eq] at hwg
                rcases g with ⟨gv, hgv⟩
                induction gv using Sym2.ind with
                | _ u v =>
                  have huv' : H'.Adj u v := hg_set
                  have huv : H.Adj u v := H.deleteIncidenceSet_le x₁ huv'
                  obtain hb'u | hb'v := Sym2.mem_iff.mp hwg
                  · subst hb'u
                    have hvx : v ≠ x₁ := fun h => hxg_not (h ▸ Sym2.mem_mk_right b'₁ v)
                    refine mem_biUnion.mpr ⟨v, mem_erase.mpr ⟨hvx,
                      (H.mem_neighborFinset b'₁ v).mpr huv⟩, ?_⟩
                    exact (H'.mem_incidenceFinset (e := s(b'₁, v))).mpr
                      ⟨huv', Sym2.mem_mk_right b'₁ v⟩
                  · subst hb'v
                    have hux : u ≠ x₁ := fun h => hxg_not (h ▸ Sym2.mem_mk_left u b'₁)
                    refine mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨hux,
                      (H.mem_neighborFinset b'₁ u).mpr huv.symm⟩, ?_⟩
                    exact (H'.mem_incidenceFinset (e := s(u, b'₁))).mpr
                      ⟨huv', Sym2.mem_mk_left u b'₁⟩
            · have hwx_ne : w ≠ x₁ := fun h => hxg_not (h ▸ hwg)
              refine mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨hwx_ne, hwb'⟩, ?_⟩
              exact (H'.mem_incidenceFinset (e := g.1)).mpr ⟨hg_set, hwg⟩
          have hRb_le12 : #Rb ≤ 12 := by
            have hx₁_in_b'₁ : x₁ ∈ H.neighborFinset b'₁ :=
              (H.mem_neighborFinset b'₁ x₁).mpr hx₁b'₁.symm
            have hcard_er : #((H.neighborFinset b'₁).erase x₁) ≤ 4 := by
              rw [card_erase_of_mem hx₁_in_b'₁, card_neighborFinset_eq_degree]
              omega
            have hEach3 : ∀ y ∈ (H.neighborFinset b'₁).erase x₁, #(H'.incidenceFinset y) ≤ 3 := by
              intro y hy
              have hyb' : H.Adj b'₁ y := (H.mem_neighborFinset b'₁ y).mp (mem_of_mem_erase hy)
              have hyA : y ∈ A := by
                rcases hbip b'₁ y hyb' with ⟨hb'A, _⟩ | ⟨_, h⟩
                · exact False.elim (Finset.disjoint_left.mp hdisj hb'A hb'₁B)
                · exact h
              rw [H'.card_incidenceFinset_eq_degree]
              exact (H'.degree_le_of_le (H.deleteIncidenceSet_le x₁)).trans (hdegA y hyA)
            calc #Rb ≤ ∑ y ∈ (H.neighborFinset b'₁).erase x₁, #(H'.incidenceFinset y) :=
                  card_biUnion_le
              _ ≤ ∑ _y ∈ (H.neighborFinset b'₁).erase x₁, 3 := Finset.sum_le_sum hEach3
              _ = #((H.neighborFinset b'₁).erase x₁) * 3 := by simp
              _ ≤ 12 := by omega
          change #Fsd ≤ 12
          rw [← card_image_of_injOn hinj]
          exact (card_le_card himg_sub).trans hRb_le12
        have hex_recol : ∃ c₀' : H'.edgeFinset → Fin 16,
            IsStrongEdgeColoring H' 16 c₀' ∧ #(Fconf.image c₀') < 16 := by
          by_cases hlt16 : #(Fconf.image c₀) < 16
          · exact ⟨c₀, hc₀, hlt16⟩
          · have heq16 : #(Fconf.image c₀) = 16 := by
              have hle16 : #(Fconf.image c₀) ≤ #(univ : Finset (Fin 16)) :=
                card_le_card (subset_univ _)
              rw [card_fin] at hle16
              omega
            let U₁ : Finset (Fin 16) := Ib.image c₀
            let U₂ : Finset (Fin 16) := (Fconf \ Ib).image c₀
            have hU_union : U₁ ∪ U₂ = Fconf.image c₀ := by
              rw [← image_union, union_sdiff_of_subset hIb_sub_F]
            have hU₂_le12 : #U₂ ≤ 12 := card_image_le.trans hF_sdiff_le12
            have hU_sdiff_pos : (U₁ \ U₂).Nonempty := by
              refine card_pos.mp ?_
              have hun := card_le_card (s := U₁ ∪ U₂) (t := (U₁ \ U₂) ∪ U₂) (by
                intro z hz
                rcases mem_union.mp hz with hz1 | hz2
                · by_cases hz2' : z ∈ U₂
                  · exact mem_union_right _ hz2'
                  · exact mem_union_left _ (mem_sdiff.mpr ⟨hz1, hz2'⟩)
                · exact mem_union_right _ hz2)
              have hle_sum := hun.trans (card_union_le (U₁ \ U₂) U₂)
              rw [hU_union, heq16] at hle_sum
              omega
            obtain ⟨col₀, hcol₀_sd⟩ := hU_sdiff_pos
            rcases mem_sdiff.mp hcol₀_sd with ⟨hcol₀_U₁, hcol₀_notU₂⟩
            obtain ⟨g₀, hg₀_Ib, hg₀_col⟩ := mem_image.mp hcol₀_U₁
            have hbg₀ : b ∈ g₀.1 := (mem_filter.mp hg₀_Ib).2
            have hg₀_cf_le14 : #(conflictFinset H' g₀.1) ≤ 14 := by
              have hg₀_set : g₀.1 ∈ H'.edgeSet := mem_edgeFinset.mp g₀.2
              obtain ⟨x₂, hx₂b', hg₀_eq⟩ : ∃ x₂ : V, H'.Adj x₂ b ∧ g₀.1 = s(x₂, b) := by
                rcases g₀ with ⟨gv, hgv⟩
                induction gv using Sym2.ind with
                | _ u v =>
                  have huv' : H'.Adj u v := hg₀_set
                  rcases Sym2.mem_iff.mp hbg₀ with rfl | rfl
                  · exact ⟨v, huv'.symm, Sym2.eq_swap⟩
                  · exact ⟨u, huv', rfl⟩
              have hx₂b : H.Adj x₂ b := H.deleteIncidenceSet_le x₁ hx₂b'
              have hx₂A : x₂ ∈ A := by
                rcases hbip x₂ b hx₂b with ⟨h, _⟩ | ⟨_, hbA⟩
                · exact h
                · exact False.elim (Finset.disjoint_left.mp hdisj hbA hbB)
              have hx₂_le2_H : H.degree x₂ ≤ 2 := by
                have hsum := (degree_add_degree_le_oreDegree H hx₂b).trans horeH
                omega
              have hx₂_le2_H' : H'.degree x₂ ≤ 2 :=
                (H'.degree_le_of_le (H.deleteIncidenceSet_le x₁)).trans hx₂_le2_H
              have hx₂_pos_H' : 1 ≤ H'.degree x₂ := hx₂b'.degree_pos_left
              have hbipH' : H'.IsBipartite :=
                HasSideBoundedBipartition.isBipartite hsideH'
              have horeH' : oreDegree H' ≤ 8 :=
                (oreDegree_deleteIncidenceSet_le H x₁).trans horeH
              rw [hg₀_eq]
              by_cases hx₂_eq1 : H'.degree x₂ = 1
              · have hle1 := conflictFinset_card_le_of_degree_eq_one H' hbipH' horeH'
                  hx₂_eq1 hx₂b'
                rw [hdeg_b_H'] at hle1
                omega
              · have hx₂_eq2 : H'.degree x₂ = 2 := by omega
                have hb_in_Nx₂ : b ∈ H'.neighborFinset x₂ :=
                  (H'.mem_neighborFinset x₂ b).mpr hx₂b'
                have hcard_er1 : #((H'.neighborFinset x₂).erase b) = 1 := by
                  rw [card_erase_of_mem hb_in_Nx₂, card_neighborFinset_eq_degree, hx₂_eq2]
                obtain ⟨b'₂, hb'₂_er⟩ := card_eq_one.mp hcard_er1
                have hb'₂_mem : b'₂ ∈ (H'.neighborFinset x₂).erase b := by simp [hb'₂_er]
                have hbb'₂ : b ≠ b'₂ := (mem_erase.mp hb'₂_mem).1.symm
                have hx₂b'₂ : H'.Adj x₂ b'₂ :=
                  (H'.mem_neighborFinset x₂ b'₂).mp (mem_of_mem_erase hb'₂_mem)
                have hNx₂ : H'.neighborFinset x₂ = {b, b'₂} := by
                  ext w
                  simp only [mem_insert, mem_singleton]
                  constructor
                  · intro hw
                    by_cases hwb : w = b
                    · exact Or.inl hwb
                    · have : w ∈ (H'.neighborFinset x₂).erase b := mem_erase.mpr ⟨hwb, hw⟩
                      rw [hb'₂_er] at this
                      exact Or.inr (mem_singleton.mp this)
                  · rintro (rfl | rfl)
                    · exact hb_in_Nx₂
                    · exact mem_of_mem_erase hb'₂_mem
                have hbip_H' : ∀ u v, H'.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) :=
                  fun u v huv => hbip u v (H.deleteIncidenceSet_le x₁ huv)
                have hlem3 := conflictFinset_card_le_of_degree_eq_two H' hdisj hbip_H'
                  hx₂A hbB hbb'₂ hNx₂
                have hinter_pos : 1 ≤ #(H'.neighborFinset b'₂ ∩ H'.neighborFinset b) := by
                  refine card_pos.mpr ⟨x₂, mem_inter.mpr ⟨?_, ?_⟩⟩
                  · exact (H'.mem_neighborFinset b'₂ x₂).mpr hx₂b'₂.symm
                  · exact (H'.mem_neighborFinset b x₂).mpr hx₂b'.symm
                have hsum_b : ∑ y ∈ H'.neighborFinset b, H'.degree y ≤ 10 := by
                  have hle2_each : ∀ y ∈ H'.neighborFinset b, H'.degree y ≤ 2 := by
                    intro y hy
                    have hby : H.Adj b y :=
                      H.deleteIncidenceSet_le x₁ ((H'.mem_neighborFinset b y).mp hy)
                    have hsum := (degree_add_degree_le_oreDegree H hby).trans horeH
                    have hle := H'.degree_le_of_le (H.deleteIncidenceSet_le x₁) (v := y)
                    omega
                  calc ∑ y ∈ H'.neighborFinset b, H'.degree y
                      ≤ ∑ _y ∈ H'.neighborFinset b, 2 := Finset.sum_le_sum hle2_each
                    _ = H'.degree b * 2 := by simp
                    _ = 10 := by rw [hdeg_b_H']
                have hdb'₂_le6 : H'.degree b'₂ ≤ 6 :=
                  (H'.degree_le_of_le (H.deleteIncidenceSet_le x₁)).trans (hdeg_le6 b'₂)
                omega
            let badG₀ : Finset H'.edgeFinset :=
              univ.filter (fun h => EdgesConflict H' g₀.1 h.1)
            have hbadG₀_le14 : #badG₀ ≤ 14 := by
              refine le_trans ?_ hg₀_cf_le14
              have hinj : Set.InjOn (fun h : H'.edgeFinset => h.1) (badG₀ : Set _) :=
                fun _ _ _ _ h => Subtype.ext h
              rw [← card_image_of_injOn hinj]
              refine card_le_card (fun f hf => ?_)
              rcases mem_image.mp hf with ⟨h, hh, rfl⟩
              exact (mem_conflictFinset H' g₀.1 h.1).mpr ⟨h.2, (mem_filter.mp hh).2⟩
            let forbid : Finset (Fin 16) := insert col₀ (badG₀.image c₀)
            have hforbid_lt16 : #forbid < #(univ : Finset (Fin 16)) := by
              have h1 := card_insert_le col₀ (badG₀.image c₀)
              have h2 := card_image_le (s := badG₀) (f := c₀)
              dsimp only [forbid]
              rw [card_fin]
              omega
            obtain ⟨col_new, _, hcol_new_not⟩ := exists_mem_notMem_of_card_lt_card hforbid_lt16
            have hnew_ne_col₀ : col_new ≠ col₀ := fun h =>
              hcol_new_not (h ▸ mem_insert_self col₀ _)
            have hnew_not_bad : col_new ∉ badG₀.image c₀ := fun h =>
              hcol_new_not (mem_insert_of_mem h)
            let c₀' : H'.edgeFinset → Fin 16 := fun h =>
              if h = g₀ then col_new else c₀ h
            have hc₀'_valid : IsStrongEdgeColoring H' 16 c₀' := by
              intro h₁ h₂ hconf'
              by_cases hh₁ : h₁ = g₀
              · by_cases hh₂ : h₂ = g₀
                · exact False.elim (hconf'.1 (congrArg Subtype.val (hh₁.trans hh₂.symm)))
                · simp only [c₀', hh₁, hh₂, ↓reduceIte]
                  intro heq
                  have hh₂_bad : h₂ ∈ badG₀ := mem_filter.mpr ⟨mem_univ h₂, hh₁ ▸ hconf'⟩
                  exact hnew_not_bad (heq ▸ mem_image_of_mem c₀ hh₂_bad)
              · by_cases hh₂ : h₂ = g₀
                · simp only [c₀', hh₁, hh₂, ↓reduceIte]
                  intro heq
                  have hh₁_bad : h₁ ∈ badG₀ := mem_filter.mpr ⟨mem_univ h₁, hh₂ ▸ hconf'.symm⟩
                  exact hnew_not_bad (heq.symm ▸ mem_image_of_mem c₀ hh₁_bad)
                · simp only [c₀', hh₁, hh₂, ↓reduceIte]
                  exact hc₀ h₁ h₂ hconf'
            have hcol₀_absent : col₀ ∉ Fconf.image c₀' := by
              intro hmem
              rcases mem_image.mp hmem with ⟨g, hgF, hg_eq⟩
              by_cases hgg₀ : g = g₀
              · simp only [c₀', hgg₀, ↓reduceIte] at hg_eq
                exact hnew_ne_col₀ hg_eq
              · simp only [c₀', hgg₀, ↓reduceIte] at hg_eq
                by_cases hgIb : g ∈ Ib
                · exact hgg₀ (hc₀_inj_Ib hgIb hg₀_Ib (hg_eq.trans hg₀_col.symm))
                · exact hcol₀_notU₂ (hg_eq ▸ mem_image_of_mem c₀ (mem_sdiff.mpr ⟨hgF, hgIb⟩))
            have hlt16' : #(Fconf.image c₀') < 16 := by
              have hlt_u : #(Fconf.image c₀') < #(univ : Finset (Fin 16)) :=
                card_lt_card ⟨subset_univ _, fun hsub => hcol₀_absent (hsub (mem_univ col₀))⟩
              simpa using hlt_u
            exact ⟨c₀', hc₀'_valid, hlt16'⟩
        obtain ⟨c₀', hc₀'_valid, hF_lt16⟩ := hex_recol
        have hon₀ : IsStrongOn H H'.edgeFinset 16 c₀' :=
          IsStrongOn.of_deleteIncidenceSet H x₁ hc₀'_valid
        have hf_notMem : s(x₁, b'₁) ∉ H'.edgeFinset := by
          rw [mem_edgeFinset, H.edgeSet_deleteIncidenceSet x₁]
          intro h
          exact h.2 ⟨hx₁b'₁, Sym2.mem_mk_left x₁ b'₁⟩
        obtain ⟨c₁, hc₁⟩ := insertEdge_of_badImage_lt H hf_notMem hon₀
          (fun [DecidablePred (fun s : H'.edgeFinset => EdgesConflict H s(x₁, b'₁) s.1)] => by
            have heq_filt :
                univ.filter (fun s : H'.edgeFinset => EdgesConflict H s(x₁, b'₁) s.1) = Fconf := by
              ext g
              simp [Fconf]
            rw [heq_filt]
            exact hF_lt16)
        have hS₁_sub : insert s(x₁, b'₁) H'.edgeFinset ⊆ H.edgeFinset := by
          intro g hg
          rcases mem_insert.mp hg with rfl | hg'
          · exact mem_edgeFinset.mpr hx₁b'₁
          · exact edgeFinset_mono (H.deleteIncidenceSet_le x₁) hg'
        have he_notMem : s(x₁, b) ∉ insert s(x₁, b'₁) H'.edgeFinset := by
          rw [mem_insert, not_or]
          refine ⟨?_, ?_⟩
          · intro heq
            rcases Sym2.eq_iff.mp heq with ⟨_, hbb'_eq⟩ | ⟨hxb'_eq, _⟩
            · exact hbb'₁ hbb'_eq
            · exact Finset.disjoint_left.mp hdisj hx₁A (hxb'_eq ▸ hb'₁B)
          · rw [mem_edgeFinset, H.edgeSet_deleteIncidenceSet x₁]
            intro h
            exact h.2 ⟨hx₁b, Sym2.mem_mk_left x₁ b⟩
        have he_lt16 : #(conflictFinset H s(x₁, b)) < 16 := by
          have hlem3 := conflictFinset_card_le_of_degree_eq_two H hdisj hbip hx₁A hbB hbb'₁ hNx₁
          have hinter_pos : 1 ≤ #(H.neighborFinset b'₁ ∩ H.neighborFinset b) := by
            refine card_pos.mpr ⟨x₁, mem_inter.mpr ⟨?_, hx₁_nb⟩⟩
            exact (H.mem_neighborFinset b'₁ x₁).mpr hx₁b'₁.symm
          have hsum_b : ∑ y ∈ H.neighborFinset b, H.degree y ≤ 12 := by
            have hle2_each : ∀ y ∈ H.neighborFinset b, H.degree y ≤ 2 := by
              intro y hy
              have hby : H.Adj b y := (H.mem_neighborFinset b y).mp hy
              have hsum := (degree_add_degree_le_oreDegree H hby).trans horeH
              omega
            calc ∑ y ∈ H.neighborFinset b, H.degree y
                ≤ ∑ _y ∈ H.neighborFinset b, 2 := Finset.sum_le_sum hle2_each
              _ = H.degree b * 2 := by simp
              _ = 12 := by rw [hdb6]
          omega
        obtain ⟨c₂, hc₂⟩ := hc₁.insertEdge_of_conflictFinset_lt H hS₁_sub he_notMem he_lt16
        have heq_set :
            insert s(x₁, b) (insert s(x₁, b'₁) H'.edgeFinset) = H.edgeFinset := by
          ext g
          simp only [mem_insert, mem_edgeFinset, H', H.edgeSet_deleteIncidenceSet x₁,
            Set.mem_sdiff]
          constructor
          · rintro (rfl | rfl | ⟨hg, _⟩)
            · exact hx₁b
            · exact hx₁b'₁
            · exact hg
          · intro hg
            by_cases hgx : g ∈ H.incidenceSet x₁
            · rcases hgx with ⟨_, hxg⟩
              induction g using Sym2.ind with
              | _ u v =>
                have huv : H.Adj u v := hg
                obtain hxu | hxv := Sym2.mem_iff.mp hxg
                · subst hxu
                  have hv_mem : v ∈ ({b, b'₁} : Finset V) :=
                    hNx₁ ▸ (H.mem_neighborFinset x₁ v).mpr huv
                  rcases mem_insert.mp hv_mem with rfl | hvb'
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl (by rw [mem_singleton.mp hvb']))
                · subst hxv
                  have hu_mem : u ∈ ({b, b'₁} : Finset V) :=
                    hNx₁ ▸ (H.mem_neighborFinset x₁ u).mpr huv.symm
                  rcases mem_insert.mp hu_mem with rfl | hub'
                  · exact Or.inl Sym2.eq_swap
                  · exact Or.inr (Or.inl (by rw [mem_singleton.mp hub', Sym2.eq_swap]))
            · exact Or.inr (Or.inr ⟨hg, hgx⟩)
        have hmem_ins2 : ∀ e : H.edgeFinset,
            (e : Sym2 V) ∈ insert s(x₁, b) (insert s(x₁, b'₁) H'.edgeFinset) := by
          intro e
          rw [heq_set]
          exact e.2
        refine ⟨fun e => c₂ ⟨e.1, hmem_ins2 e⟩, fun e₁ e₂ hconf => ?_⟩
        exact hc₂ ⟨e₁.1, hmem_ins2 e₁⟩ ⟨e₂.1, hmem_ins2 e₂⟩ hconf

end BipartiteStrongEdge
