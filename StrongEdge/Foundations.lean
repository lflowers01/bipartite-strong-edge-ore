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
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Foundational Reductions and Conflict Bounds for `BipartiteStrongEdge`

Establishes the shared structural infrastructure for `arXiv:2612.15484`:
1. Symmetry, irreflexivity, subgraph monotonicity, induced-subgraph invariance, and
   vertex-incidence-deletion invariance of `EdgesConflict`.
2. Partial strong edge colorings (`IsStrongOn`), single-edge greedy insertion, monotonicity of
   `oreDegree` and `HasSideBoundedBipartition`, and universe-polymorphic reduction to connected
   `SimpleGraph (Fin n)` components.
3. Tseng's conflict-counting bound (Lemma 1), leaf reduction `d = 1` (Lemma 2), and degree-two
   conflict reduction `d = 2` (Lemma 3).
4. Complete strong `(oreDegree G) ^ 2 / 4`-coloring proofs for `oreDegree G <= 4` and
   (given the `(A₁, A₂)`-optimized `4 * q` decomposition hypothesis) `12 <= oreDegree G`.
-/

public section

namespace BipartiteStrongEdge

open Finset SimpleGraph

/-! ## 1. Conflict Monotonicity, Subgraph Invariance, and Partial Colorings -/

theorem EdgesConflict.irrefl {V : Type*} (G : SimpleGraph V) (e : Sym2 V) :
    ¬ EdgesConflict G e e :=
  fun h => h.1 rfl

theorem EdgesConflict.symm {V : Type*} {G : SimpleGraph V} {e₁ e₂ : Sym2 V}
    (h : EdgesConflict G e₁ e₂) : EdgesConflict G e₂ e₁ := by
  rcases h with ⟨hne, u, hu, v, hv, huv⟩
  refine ⟨hne.symm, v, hv, u, hu, ?_⟩
  rcases huv with rfl | hadj
  · exact Or.inl rfl
  · exact Or.inr hadj.symm

theorem edgesConflict_comm {V : Type*} (G : SimpleGraph V) (e₁ e₂ : Sym2 V) :
    EdgesConflict G e₁ e₂ ↔ EdgesConflict G e₂ e₁ :=
  ⟨EdgesConflict.symm, EdgesConflict.symm⟩

theorem EdgesConflict.mono {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    {e₁ e₂ : Sym2 V} (h : EdgesConflict H e₁ e₂) : EdgesConflict G e₁ e₂ := by
  rcases h with ⟨hne, u, hu, v, hv, huv⟩
  refine ⟨hne, u, hu, v, hv, ?_⟩
  rcases huv with rfl | hadj
  · exact Or.inl rfl
  · exact Or.inr (hle hadj)

theorem EdgesConflict.induce_iff {V : Type*} (G : SimpleGraph V) (s : Set V)
    (e₁ e₂ : Sym2 s) :
    EdgesConflict (G.induce s) e₁ e₂ ↔
      EdgesConflict G (e₁.map Subtype.val) (e₂.map Subtype.val) := by
  constructor
  · rintro ⟨hne, u, hu, v, hv, huv⟩
    refine ⟨fun heq => hne (Sym2.map.injective Subtype.val_injective heq),
      u.1, Sym2.mem_map.mpr ⟨u, hu, rfl⟩, v.1, Sym2.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
    rcases huv with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr hadj
  · rintro ⟨hne, u, hu, v, hv, huv⟩
    rcases Sym2.mem_map.mp hu with ⟨u', hu', rfl⟩
    rcases Sym2.mem_map.mp hv with ⟨v', hv', rfl⟩
    refine ⟨fun heq => hne (congrArg (Sym2.map Subtype.val) heq), u', hu', v', hv', ?_⟩
    rcases huv with heq | hadj
    · exact Or.inl (Subtype.ext heq)
    · exact Or.inr hadj

theorem edgesConflict_deleteIncidenceSet_iff {V : Type*} (G : SimpleGraph V) (x : V)
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ (G.deleteIncidenceSet x).edgeSet)
    (he₂ : e₂ ∈ (G.deleteIncidenceSet x).edgeSet) :
    EdgesConflict (G.deleteIncidenceSet x) e₁ e₂ ↔ EdgesConflict G e₁ e₂ := by
  refine ⟨EdgesConflict.mono (G.deleteIncidenceSet_le x), ?_⟩
  rintro ⟨hne, u, hu, v, hv, huv⟩
  rw [G.edgeSet_deleteIncidenceSet x] at he₁ he₂
  have hux : u ≠ x := by
    rintro rfl
    exact he₁.2 ⟨he₁.1, hu⟩
  have hvx : v ≠ x := by
    rintro rfl
    exact he₂.2 ⟨he₂.1, hv⟩
  refine ⟨hne, u, hu, v, hv, ?_⟩
  rcases huv with rfl | hadj
  · exact Or.inl rfl
  · exact Or.inr ((G.deleteIncidenceSet_adj).mpr ⟨hadj, hux, hvx⟩)

theorem IsStrongEdgeColoring.mono_colors {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k k' : ℕ} (hk : k ≤ k')
    {c : G.edgeFinset → Fin k} (hc : IsStrongEdgeColoring G k c) :
    ∃ c' : G.edgeFinset → Fin k', IsStrongEdgeColoring G k' c' := by
  refine ⟨fun e => Fin.castLE hk (c e), fun e₁ e₂ hconf heq => ?_⟩
  have hval : (c e₁).1 = (c e₂).1 := congrArg (fun z : Fin k' => z.1) heq
  exact hc e₁ e₂ hconf (Fin.ext hval)

theorem strong_colorable_of_edgeFinset_eq_empty {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hempty : G.edgeFinset = ∅) (k : ℕ) :
    ∃ c : G.edgeFinset → Fin k, IsStrongEdgeColoring G k c := by
  refine ⟨fun e => False.elim (notMem_empty e.1 (hempty ▸ e.2)),
    fun e₁ => False.elim (notMem_empty e₁.1 (hempty ▸ e₁.2))⟩

theorem strong_colorable_of_card_edgeFinset_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hcard : #G.edgeFinset ≤ k) :
    ∃ c : G.edgeFinset → Fin k, IsStrongEdgeColoring G k c := by
  have eqv := Fintype.equivFin G.edgeFinset
  have hcard' : Fintype.card G.edgeFinset ≤ k := by
    rw [Fintype.card_coe]
    exact hcard
  refine ⟨fun e => Fin.castLE hcard' (eqv e), fun e₁ e₂ hconf heq => ?_⟩
  have hval : (eqv e₁).1 = (eqv e₂).1 := congrArg (fun z : Fin k => z.1) heq
  exact hconf.1 (congrArg Subtype.val (eqv.injective (Fin.ext hval)))

/-- The `Finset` of edges of `G` that conflict with `e`. -/
@[expose] noncomputable def conflictFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (EdgesConflict G e)

@[simp]
theorem mem_conflictFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e f : Sym2 V) :
    f ∈ conflictFinset G e ↔ f ∈ G.edgeFinset ∧ EdgesConflict G e f := by
  classical
  simp [conflictFinset]

/-- A partial strong `k`-coloring on an edge subset `S` using conflicts of the ambient `G`. -/
@[expose] def IsStrongOn {V : Type*} (G : SimpleGraph V) (S : Finset (Sym2 V))
    (k : ℕ) (c : ↥S → Fin k) : Prop :=
  ∀ e₁ e₂ : ↥S, EdgesConflict G e₁.1 e₂.1 → c e₁ ≠ c e₂

theorem isStrongOn_edgeFinset_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (c : G.edgeFinset → Fin k) :
    IsStrongOn G G.edgeFinset k c ↔ IsStrongEdgeColoring G k c :=
  Iff.rfl

theorem IsStrongOn.of_deleteIncidenceSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) {k : ℕ}
    {c : (G.deleteIncidenceSet x).edgeFinset → Fin k}
    (hc : IsStrongEdgeColoring (G.deleteIncidenceSet x) k c) :
    IsStrongOn G (G.deleteIncidenceSet x).edgeFinset k c := by
  intro e₁ e₂ hconf
  apply hc e₁ e₂
  exact (edgesConflict_deleteIncidenceSet_iff G x
    (mem_edgeFinset.mp e₁.2) (mem_edgeFinset.mp e₂.2)).mpr hconf

theorem IsStrongOn.insertEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {S : Finset (Sym2 V)} {e₀ : Sym2 V} (_he₀ : e₀ ∉ S) {k : ℕ}
    {c : ↥S → Fin k} (hc : IsStrongOn G S k c)
    (hdeg : ∀ [DecidablePred (EdgesConflict G e₀)], #(S.filter (EdgesConflict G e₀)) < k) :
    ∃ c' : ↥(insert e₀ S) → Fin k, IsStrongOn G (insert e₀ S) k c' := by
  classical
  let badSub : Finset ↥S := univ.filter (fun s => EdgesConflict G e₀ s.1)
  have hbad_card : #badSub ≤ #(S.filter (EdgesConflict G e₀)) := by
    have hinj : Set.InjOn (fun s : ↥S => s.1) (badSub : Set ↥S) :=
      fun _ _ _ _ h => Subtype.ext h
    rw [← card_image_of_injOn hinj]
    refine card_le_card (fun x hx => ?_)
    rcases mem_image.mp hx with ⟨s, hs, rfl⟩
    exact mem_filter.mpr ⟨s.2, (mem_filter.mp hs).2⟩
  have himg_lt : #(badSub.image c) < #(univ : Finset (Fin k)) := by
    simpa using lt_of_le_of_lt (card_image_le.trans hbad_card) hdeg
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

theorem IsStrongOn.insertEdge_of_conflictFinset_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset)
    {e₀ : Sym2 V} (he₀ : e₀ ∉ S) {k : ℕ} {c : ↥S → Fin k} (hc : IsStrongOn G S k c)
    (hlt : #(conflictFinset G e₀) < k) :
    ∃ c' : ↥(insert e₀ S) → Fin k, IsStrongOn G (insert e₀ S) k c' := by
  refine hc.insertEdge G he₀ (fun [DecidablePred (EdgesConflict G e₀)] => ?_)
  refine lt_of_le_of_lt ?_ hlt
  refine card_le_card (fun f hf => ?_)
  rw [mem_filter] at hf
  exact (mem_conflictFinset G e₀ f).mpr ⟨hS hf.1, hf.2⟩

/-! ## 2. `oreDegree`, `HasSideBoundedBipartition`, and Connected `Fin n` Reduction -/

theorem two_mul_sq (n : ℕ) : (2 * n) ^ 2 = 4 * (n * n) := by
  calc (2 * n) ^ 2 = (n + n) * (n + n) := by rw [pow_two, Nat.two_mul]
    _ = n * n + n * n + (n * n + n * n) := by rw [Nat.add_mul, Nat.mul_add]
    _ = 4 * (n * n) := by omega

theorem two_mul_add_one_sq (n : ℕ) : (2 * n + 1) ^ 2 = 4 * (n * n + n) + 1 := by
  calc (2 * n + 1) ^ 2 = (2 * n + 1) * (2 * n + 1) := pow_two _
    _ = (2 * n) ^ 2 + 2 * n + (2 * n + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul, ← pow_two]
    _ = 4 * (n * n + n) + 1 := by
        rw [two_mul_sq, Nat.mul_add]
        omega

theorem degree_add_degree_le_oreDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) :
    G.degree u + G.degree v ≤ oreDegree G := by
  have he : s(u, v) ∈ G.edgeFinset := mem_edgeFinset.mpr hadj
  exact le_sup (f := fun e => Sym2.lift ⟨fun x y => G.degree x + G.degree y,
    fun x y => Nat.add_comm (G.degree x) (G.degree y)⟩ e) he

theorem two_le_oreDegree_of_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) :
    2 ≤ oreDegree G := by
  have hu : 1 ≤ G.degree u := hadj.degree_pos_left
  have hv : 1 ≤ G.degree v := hadj.degree_pos_right
  have hsum := degree_add_degree_le_oreDegree G hadj
  omega

theorem oreDegree_eq_zero_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    oreDegree G = 0 ↔ G.edgeFinset = ∅ := by
  constructor
  · intro h0
    by_contra hne
    obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hne
    induction e using Sym2.ind with
    | _ u v =>
      have h2 := two_le_oreDegree_of_adj G (mem_edgeFinset.mp he)
      omega
  · intro hempty
    simp [oreDegree, hempty]

theorem oreDegree_ne_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : oreDegree G ≠ 1 := by
  by_cases hempty : G.edgeFinset = ∅
  · rw [(oreDegree_eq_zero_iff G).mpr hempty]
    decide
  · obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hempty
    induction e using Sym2.ind with
    | _ u v =>
      have h2 := two_le_oreDegree_of_adj G (mem_edgeFinset.mp he)
      omega

theorem oreDegree_mono {V : Type*} [Fintype V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (hle : H ≤ G) :
    oreDegree H ≤ oreDegree G := by
  unfold oreDegree
  refine Finset.sup_le (fun e he => ?_)
  induction e using Sym2.ind with
  | _ u v =>
    have hadjH : H.Adj u v := mem_edgeFinset.mp he
    have hadjG : G.Adj u v := hle hadjH
    have hdu : H.degree u ≤ G.degree u := H.degree_le_of_le hle
    have hdv : H.degree v ≤ G.degree v := H.degree_le_of_le hle
    exact (Nat.add_le_add hdu hdv).trans (degree_add_degree_le_oreDegree G hadjG)

theorem oreDegree_deleteEdges_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Set (Sym2 V))
    [DecidablePred (· ∈ s)] :
    oreDegree (G.deleteEdges s) ≤ oreDegree G :=
  oreDegree_mono (G.deleteEdges_le s)

theorem oreDegree_deleteIncidenceSet_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    oreDegree (G.deleteIncidenceSet x) ≤ oreDegree G :=
  oreDegree_mono (G.deleteIncidenceSet_le x)

theorem oreDegree_induce_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Set V) [Fintype s] :
    oreDegree (G.induce s) ≤ oreDegree G := by
  unfold oreDegree
  refine Finset.sup_le (fun e he => ?_)
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u.1 v.1 := mem_edgeFinset.mp he
    have hdeg : ∀ w : s, (G.induce s).degree w ≤ G.degree w.1 := by
      intro w
      classical
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      have hinj : Set.InjOn (fun z : s => z.1) (((G.induce s).neighborFinset w) : Set s) :=
        fun _ _ _ _ h => Subtype.ext h
      rw [← card_image_of_injOn hinj]
      refine card_le_card (fun z hz => ?_)
      rcases mem_image.mp hz with ⟨z', hz', rfl⟩
      exact (G.mem_neighborFinset w.1 z'.1).mpr (((G.induce s).mem_neighborFinset w z').mp hz')
    exact (Nat.add_le_add (hdeg u) (hdeg v)).trans (degree_add_degree_le_oreDegree G hadj)

theorem HasSideBoundedBipartition.mono_graph {V : Type*} [Fintype V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (hle : H ≤ G)
    {p : ℕ} (h : HasSideBoundedBipartition G p) :
    HasSideBoundedBipartition H p := by
  rcases h with ⟨A, B, hdisj, hcov, hbip, hdeg⟩
  exact ⟨A, B, hdisj, hcov, fun u v hadj => hbip u v (hle hadj),
    fun a ha => (H.degree_le_of_le hle).trans (hdeg a ha)⟩

theorem HasSideBoundedBipartition.mono_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p q : ℕ} (hpq : p ≤ q)
    (h : HasSideBoundedBipartition G p) : HasSideBoundedBipartition G q := by
  rcases h with ⟨A, B, hdisj, hcov, hbip, hdeg⟩
  exact ⟨A, B, hdisj, hcov, hbip, fun a ha => (hdeg a ha).trans hpq⟩

theorem HasSideBoundedBipartition.isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℕ}
    (h : HasSideBoundedBipartition G p) : G.IsBipartite := by
  rcases h with ⟨A, B, hdisj, _, hbip, _⟩
  have hbw : G.IsBipartiteWith (A : Set V) (B : Set V) :=
    ⟨Finset.disjoint_coe.mpr hdisj, fun _ _ hadj => hbip _ _ hadj⟩
  exact hbw.isBipartite

/-- Universe-polymorphic reduction of strong `k`-edge-colorability to connected `Fin n` graphs
preserving exact vertex degrees, `oreDegree` upper bounds, bipartiteness, and
`HasSideBoundedBipartition`. -/
theorem strong_colorable_of_connected_fin {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hconn : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → oreDegree H ≤ oreDegree G →
      (G.IsBipartite → H.IsBipartite) →
      (∀ p, HasSideBoundedBipartition G p → HasSideBoundedBipartition H p) →
      ∃ c : H.edgeFinset → Fin k, IsStrongEdgeColoring H k c) :
    ∃ c : G.edgeFinset → Fin k, IsStrongEdgeColoring G k c := by
  classical
  let SubC (C : G.ConnectedComponent) := {v : V // G.connectedComponentMk v = C}
  let nC (C : G.ConnectedComponent) := Fintype.card (SubC C)
  let eqvC (C : G.ConnectedComponent) : SubC C ≃ Fin (nC C) := Fintype.equivFin (SubC C)
  let GC (C : G.ConnectedComponent) : SimpleGraph (Fin (nC C)) :=
    G.comap (fun i => ((eqvC C).symm i).1)
  have hwalk_lift : ∀ {x y : V} (p : G.Walk x y) (C : G.ConnectedComponent)
      (hx : G.connectedComponentMk x = C) (hy : G.connectedComponentMk y = C),
      (GC C).Reachable (eqvC C ⟨x, hx⟩) (eqvC C ⟨y, hy⟩) := by
    intro x y p
    induction p with
    | nil => intro C _ _; exact Reachable.rfl
    | @cons u w z hadj p' ih =>
      intro C hu hz
      have hw : G.connectedComponentMk w = C := by
        rw [← hu]
        exact Quot.sound ⟨Walk.cons hadj.symm Walk.nil⟩
      have hadj' : (GC C).Adj (eqvC C ⟨u, hu⟩) (eqvC C ⟨w, hw⟩) := by
        change G.Adj ((eqvC C).symm (eqvC C ⟨u, hu⟩)).1 ((eqvC C).symm (eqvC C ⟨w, hw⟩)).1
        simp [hadj]
      exact hadj'.reachable.trans (ih C hw hz)
  have hGC_conn : ∀ C : G.ConnectedComponent, (GC C).Connected := by
    intro C
    have hne : Nonempty (Fin (nC C)) := by
      refine ConnectedComponent.ind (fun v => ?_) C
      exact ⟨eqvC (G.connectedComponentMk v) ⟨v, rfl⟩⟩
    refine @Connected.mk _ (GC C) (fun i j => ?_) hne
    let u := (eqvC C).symm i
    let w := (eqvC C).symm j
    have hreach : G.Reachable u.1 w.1 := ConnectedComponent.exact (u.2.trans w.2.symm)
    obtain ⟨p⟩ := hreach
    have hl := hwalk_lift p C u.2 w.2
    simpa [u, w] using hl
  have hGC_deg : ∀ (C : G.ConnectedComponent) (i : Fin (nC C)),
      (GC C).degree i = G.degree ((eqvC C).symm i).1 := by
    intro C i
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j _ => ((eqvC C).symm j).1) ?_ ?_ ?_
    · intro j hj
      exact (G.mem_neighborFinset _ _).mpr (((GC C).mem_neighborFinset _ _).mp hj)
    · intro j₁ _ j₂ _ heq
      exact (eqvC C).symm.injective (Subtype.ext heq)
    · intro w hw
      have hadj : G.Adj ((eqvC C).symm i).1 w := (G.mem_neighborFinset _ _).mp hw
      have hwC : G.connectedComponentMk w = C := by
        rw [← ((eqvC C).symm i).2]
        exact Quot.sound ⟨Walk.cons hadj.symm Walk.nil⟩
      refine ⟨eqvC C ⟨w, hwC⟩, ?_, by simp⟩
      rw [(GC C).mem_neighborFinset]
      change G.Adj ((eqvC C).symm i).1 ((eqvC C).symm (eqvC C ⟨w, hwC⟩)).1
      simpa using hadj
  have hGC_ore : ∀ C : G.ConnectedComponent, oreDegree (GC C) ≤ oreDegree G := by
    intro C
    unfold oreDegree
    refine Finset.sup_le (fun e he => ?_)
    induction e using Sym2.ind with
    | _ i j =>
      have hadj : G.Adj ((eqvC C).symm i).1 ((eqvC C).symm j).1 := mem_edgeFinset.mp he
      change (GC C).degree i + (GC C).degree j ≤ _
      rw [hGC_deg C i, hGC_deg C j]
      exact degree_add_degree_le_oreDegree G hadj
  have hGC_bip : ∀ C : G.ConnectedComponent, G.IsBipartite → (GC C).IsBipartite := by
    intro C ⟨col⟩
    refine ⟨⟨fun i => col ((eqvC C).symm i).1, ?_⟩⟩
    intro i j hadj
    exact col.valid hadj
  have hGC_side : ∀ (C : G.ConnectedComponent) (p : ℕ),
      HasSideBoundedBipartition G p → HasSideBoundedBipartition (GC C) p := by
    intro C p ⟨A, B, hdisj, hcov, hbip, hdeg⟩
    let A' : Finset (Fin (nC C)) := univ.filter (fun i => ((eqvC C).symm i).1 ∈ A)
    let B' : Finset (Fin (nC C)) := univ.filter (fun i => ((eqvC C).symm i).1 ∈ B)
    refine ⟨A', B', ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro i hiA hiB
      exact Finset.disjoint_left.mp hdisj (mem_filter.mp hiA).2 (mem_filter.mp hiB).2
    · intro i
      rcases hcov ((eqvC C).symm i).1 with hA | hB
      · exact Or.inl (mem_filter.mpr ⟨mem_univ i, hA⟩)
      · exact Or.inr (mem_filter.mpr ⟨mem_univ i, hB⟩)
    · intro i j hadj
      rcases hbip _ _ hadj with ⟨hA, hB⟩ | ⟨hB, hA⟩
      · exact Or.inl ⟨mem_filter.mpr ⟨mem_univ i, hA⟩, mem_filter.mpr ⟨mem_univ j, hB⟩⟩
      · exact Or.inr ⟨mem_filter.mpr ⟨mem_univ i, hB⟩, mem_filter.mpr ⟨mem_univ j, hA⟩⟩
    · intro i hi
      rw [hGC_deg C i]
      exact hdeg _ (mem_filter.mp hi).2
  have hcolC : ∀ C : G.ConnectedComponent,
      ∃ c : (GC C).edgeFinset → Fin k, IsStrongEdgeColoring (GC C) k c :=
    fun C => hconn (nC C) (GC C) (hGC_conn C) (hGC_ore C) (hGC_bip C) (hGC_side C)
  choose cC hcC using hcolC
  have hedge_end : ∀ e : G.edgeFinset, ∃ u v : V, G.Adj u v ∧ e.1 = s(u, v) := by
    intro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨u, v, mem_edgeFinset.mp he, rfl⟩
  let compOf (e : G.edgeFinset) : G.ConnectedComponent :=
    G.connectedComponentMk (Classical.choose (hedge_end e))
  have hmem_comp : ∀ (e : G.edgeFinset) {w : V}, w ∈ e.1 →
      G.connectedComponentMk w = compOf e := by
    intro e w hw
    obtain ⟨v, hadj, heq⟩ := Classical.choose_spec (hedge_end e)
    rw [heq] at hw
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · rfl
    · exact Quot.sound ⟨Walk.cons hadj.symm Walk.nil⟩
  let liftEdge (e : G.edgeFinset) (C : G.ConnectedComponent) (hC : compOf e = C) :
      (GC C).edgeFinset :=
    let u := Classical.choose (hedge_end e)
    let v := Classical.choose (Classical.choose_spec (hedge_end e))
    have hvspec := Classical.choose_spec (Classical.choose_spec (hedge_end e))
    have huC : G.connectedComponentMk u = C := hC
    have hvC : G.connectedComponentMk v = C :=
      (hmem_comp e (hvspec.2 ▸ Sym2.mem_mk_right u v)).trans hC
    ⟨s(eqvC C ⟨u, huC⟩, eqvC C ⟨v, hvC⟩), by
      rw [mem_edgeFinset]
      change G.Adj ((eqvC C).symm (eqvC C ⟨u, huC⟩)).1 ((eqvC C).symm (eqvC C ⟨v, hvC⟩)).1
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hvspec.1⟩
  have hlift_map : ∀ (e : G.edgeFinset) (C : G.ConnectedComponent) (hC : compOf e = C),
      ((liftEdge e C hC).1).map (fun i => ((eqvC C).symm i).1) = e.1 := by
    intro e C hC
    let u := Classical.choose (hedge_end e)
    let v := Classical.choose (Classical.choose_spec (hedge_end e))
    have hvspec := Classical.choose_spec (Classical.choose_spec (hedge_end e))
    have huC : G.connectedComponentMk u = C := hC
    have hvC : G.connectedComponentMk v = C :=
      (hmem_comp e (hvspec.2 ▸ Sym2.mem_mk_right u v)).trans hC
    change s(((eqvC C).symm (eqvC C ⟨u, huC⟩)).1, ((eqvC C).symm (eqvC C ⟨v, hvC⟩)).1) = e.1
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hvspec.2.symm
  let evalCol (e : G.edgeFinset) (C : G.ConnectedComponent) (hC : compOf e = C) : Fin k :=
    cC C (liftEdge e C hC)
  have heval_eq : ∀ (e : G.edgeFinset) (C : G.ConnectedComponent) (hC : compOf e = C),
      evalCol e (compOf e) rfl = evalCol e C hC := by
    intro e C hC
    cases hC
    rfl
  refine ⟨fun e => evalCol e (compOf e) rfl, fun e₁ e₂ hconf => ?_⟩
  dsimp only
  rcases hconf with ⟨hne, x, hx, y, hy, hxy⟩
  have hCeq : compOf e₁ = compOf e₂ := by
    rw [← hmem_comp e₁ hx, ← hmem_comp e₂ hy]
    rcases hxy with rfl | hadj
    · rfl
    · exact Quot.sound ⟨Walk.cons hadj Walk.nil⟩
  rw [heval_eq e₂ (compOf e₁) hCeq.symm]
  let C := compOf e₁
  have hC₁ : compOf e₁ = C := rfl
  have hC₂ : compOf e₂ = C := hCeq.symm
  apply hcC C (liftEdge e₁ C hC₁) (liftEdge e₂ C hC₂)
  have hxC : G.connectedComponentMk x = C := (hmem_comp e₁ hx).trans hC₁
  have hyC : G.connectedComponentMk y = C := (hmem_comp e₂ hy).trans hC₂
  have hne' : (liftEdge e₁ C hC₁).1 ≠ (liftEdge e₂ C hC₂).1 := by
    intro heq
    apply hne
    rw [← hlift_map e₁ C hC₁, ← hlift_map e₂ C hC₂, heq]
  have hmem_lift : ∀ (e : G.edgeFinset) (hC : compOf e = C) {w : V} (hw : w ∈ e.1)
      (hwC : G.connectedComponentMk w = C), eqvC C ⟨w, hwC⟩ ∈ (liftEdge e C hC).1 := by
    intro e hC w hw hwC
    have hmap : w ∈ ((liftEdge e C hC).1).map (fun i => ((eqvC C).symm i).1) := by
      rwa [hlift_map e C hC]
    rcases Sym2.mem_map.mp hmap with ⟨i, hi, hiw⟩
    have hi_eq : eqvC C ⟨w, hwC⟩ = i := by
      apply (eqvC C).symm.injective
      ext
      simpa using hiw.symm
    exact hi_eq ▸ hi
  refine ⟨hne', eqvC C ⟨x, hxC⟩, hmem_lift e₁ hC₁ hx hxC,
    eqvC C ⟨y, hyC⟩, hmem_lift e₂ hC₂ hy hyC, ?_⟩
  rcases hxy with rfl | hadj
  · exact Or.inl rfl
  · right
    change G.Adj ((eqvC C).symm (eqvC C ⟨x, hxC⟩)).1 ((eqvC C).symm (eqvC C ⟨y, hyC⟩)).1
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hadj

/-! ## 3. Tseng Lemmas 1, 2, and 3 -/

theorem edgesConflict_adj_iff_mem_neighborUnion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x b : V} (hxb : G.Adj x b) (e : Sym2 V) :
    EdgesConflict G s(x, b) e ↔
      e ≠ s(x, b) ∧ ∃ w ∈ e, w ∈ G.neighborFinset x ∪ G.neighborFinset b := by
  constructor
  · rintro ⟨hne, u, hu, v, hv, huv⟩
    refine ⟨hne.symm, v, hv, ?_⟩
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · rcases huv with rfl | hadj
      · exact mem_union_right _ ((G.mem_neighborFinset b u).mpr hxb.symm)
      · exact mem_union_left _ ((G.mem_neighborFinset u v).mpr hadj)
    · rcases huv with rfl | hadj
      · exact mem_union_left _ ((G.mem_neighborFinset x u).mpr hxb)
      · exact mem_union_right _ ((G.mem_neighborFinset u v).mpr hadj)
  · rintro ⟨hne, w, hw, hwu⟩
    refine ⟨hne.symm, ?_⟩
    rcases mem_union.mp hwu with hwx | hwb
    · exact ⟨x, Sym2.mem_mk_left x b, w, hw, Or.inr ((G.mem_neighborFinset x w).mp hwx)⟩
    · exact ⟨b, Sym2.mem_mk_right x b, w, hw, Or.inr ((G.mem_neighborFinset b w).mp hwb)⟩

/-- **Tseng Lemma 1**: Bipartite degree-sum upper bound on `#(conflictFinset G s(x, b))`. -/
theorem conflictFinset_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hdisj : Disjoint A B)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    {x b : V} (hx : x ∈ A) (hb : b ∈ B) (hxb : G.Adj x b) :
    #(conflictFinset G s(x, b)) + 1 ≤
      (∑ y ∈ G.neighborFinset b, G.degree y) +
        ∑ c ∈ (G.neighborFinset x).erase b,
          (G.degree c - #(G.neighborFinset c ∩ G.neighborFinset b)) := by
  let E₁ : Finset (Sym2 V) := (G.neighborFinset b).biUnion (fun y => G.incidenceFinset y)
  let E₂ : Finset (Sym2 V) := ((G.neighborFinset x).erase b).biUnion
    (fun c => (G.neighborFinset c \ G.neighborFinset b).image (fun y => s(y, c)))
  have hxb_E₁ : s(x, b) ∈ E₁ := by
    refine mem_biUnion.mpr ⟨x, (G.mem_neighborFinset b x).mpr hxb.symm, ?_⟩
    exact (G.mem_incidenceFinset (e := s(x, b))).mpr ⟨hxb, Sym2.mem_mk_left x b⟩
  have hxb_not_conf : s(x, b) ∉ conflictFinset G s(x, b) := by
    simp [EdgesConflict.irrefl]
  have hNb_sub : G.neighborFinset b ⊆ A := by
    intro y hy
    rcases hbip b y ((G.mem_neighborFinset b y).mp hy) with ⟨hbA, _⟩ | ⟨_, hyA⟩
    · exact False.elim (Finset.disjoint_left.mp hdisj hbA hb)
    · exact hyA
  have hNx_sub : G.neighborFinset x ⊆ B := by
    intro c hc
    rcases hbip x c ((G.mem_neighborFinset x c).mp hc) with ⟨_, hcB⟩ | ⟨hxB, _⟩
    · exact hcB
    · exact False.elim (Finset.disjoint_left.mp hdisj hx hxB)
  have hsub : insert s(x, b) (conflictFinset G s(x, b)) ⊆ E₁ ∪ E₂ := by
    intro f hf
    rcases mem_insert.mp hf with rfl | hf_conf
    · exact mem_union_left _ hxb_E₁
    · rcases (mem_conflictFinset G s(x, b) f).mp hf_conf with ⟨hf_edge, hf_c⟩
      rcases (edgesConflict_adj_iff_mem_neighborUnion G hxb f).mp hf_c with ⟨_, w, hwf, hwu⟩
      induction f using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := mem_edgeFinset.mp hf_edge
        have horient : ∃ y c, y ∈ A ∧ c ∈ B ∧ G.Adj y c ∧ s(u, v) = s(y, c) := by
          rcases hbip u v huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
          · exact ⟨u, v, huA, hvB, huv, rfl⟩
          · exact ⟨v, u, hvA, huB, huv.symm, Sym2.eq_swap⟩
        rcases horient with ⟨y, c, hyA, hcB, hyc, heq_yc⟩
        rw [heq_yc] at hwf ⊢
        by_cases hyb : y ∈ G.neighborFinset b
        · refine mem_union_left _ (mem_biUnion.mpr ⟨y, hyb, ?_⟩)
          exact (G.mem_incidenceFinset (e := s(y, c))).mpr ⟨hyc, Sym2.mem_mk_left y c⟩
        · refine mem_union_right _ (mem_biUnion.mpr ⟨c, ?_, ?_⟩)
          · have hcx : c ∈ G.neighborFinset x := by
              obtain hwy | hwc := Sym2.mem_iff.mp hwf
              · subst hwy
                rcases mem_union.mp hwu with hwx | hwb
                · exact False.elim (Finset.disjoint_left.mp hdisj hyA (hNx_sub hwx))
                · exact False.elim (hyb hwb)
              · subst hwc
                rcases mem_union.mp hwu with hwx | hwb
                · exact hwx
                · exact False.elim (Finset.disjoint_left.mp hdisj (hNb_sub hwb) hcB)
            have hcb : c ≠ b := by
              rintro rfl
              exact hyb ((G.mem_neighborFinset c y).mpr hyc.symm)
            exact mem_erase.mpr ⟨hcb, hcx⟩
          · refine mem_image.mpr ⟨y, ?_, rfl⟩
            exact mem_sdiff.mpr ⟨(G.mem_neighborFinset c y).mpr hyc.symm, hyb⟩
  have hcard_ins : #(conflictFinset G s(x, b)) + 1 ≤ #E₁ + #E₂ := by
    rw [← card_insert_of_notMem hxb_not_conf]
    exact (card_le_card hsub).trans (card_union_le E₁ E₂)
  have hE₁ : #E₁ ≤ ∑ y ∈ G.neighborFinset b, G.degree y := by
    refine card_biUnion_le.trans (Finset.sum_le_sum (fun y _ => ?_))
    simp
  have hE₂ : #E₂ ≤ ∑ c ∈ (G.neighborFinset x).erase b,
      (G.degree c - #(G.neighborFinset c ∩ G.neighborFinset b)) := by
    refine card_biUnion_le.trans (Finset.sum_le_sum (fun c _ => ?_))
    refine card_image_le.trans ?_
    have hsd := card_sdiff_add_card_inter (G.neighborFinset c) (G.neighborFinset b)
    have hdegc : #(G.neighborFinset c) = G.degree c := G.card_neighborFinset_eq_degree c
    omega
  exact hcard_ins.trans (Nat.add_le_add hE₁ hE₂)

/-- **Tseng Lemma 2 (conflict bound)**: if `G.degree x = 1` and `G.Adj x b` in a bipartite graph
with `oreDegree G ≤ θ₀`, then
`#(conflictFinset G s(x, b)) ≤ (G.degree b - 1) * (θ₀ - G.degree b)`. -/
theorem conflictFinset_card_le_of_degree_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbipG : G.IsBipartite)
    {θ₀ : ℕ} (hore : oreDegree G ≤ θ₀) {x b : V} (hx1 : G.degree x = 1) (hxb : G.Adj x b) :
    #(conflictFinset G s(x, b)) ≤ (G.degree b - 1) * (θ₀ - G.degree b) := by
  classical
  obtain ⟨s, t, hbw⟩ := hbipG.exists_isBipartiteWith
  let A₀ : Finset V := univ.filter (fun v => v ∈ s)
  let B₀ : Finset V := univ.filter (fun v => v ∈ t)
  have hA₀ : ∀ v : V, v ∈ A₀ ↔ v ∈ s := fun v => by simp [A₀]
  have hB₀ : ∀ v : V, v ∈ B₀ ↔ v ∈ t := fun v => by simp [B₀]
  have hdisj₀ : Disjoint A₀ B₀ := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    exact Set.disjoint_left.mp hbw.disjoint ((hA₀ v).mp hvA) ((hB₀ v).mp hvB)
  have hpart : ∃ A B : Finset V, Disjoint A B ∧
      (∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) ∧ x ∈ A ∧ b ∈ B := by
    rcases hbw.mem_of_adj hxb with ⟨hxs, hbt⟩ | ⟨hxt, hbs⟩
    · refine ⟨A₀, B₀, hdisj₀, ?_, (hA₀ x).mpr hxs, (hB₀ b).mpr hbt⟩
      intro u v huv
      rcases hbw.mem_of_adj huv with ⟨hus, hvt⟩ | ⟨hut, hvs⟩
      · exact Or.inl ⟨(hA₀ u).mpr hus, (hB₀ v).mpr hvt⟩
      · exact Or.inr ⟨(hB₀ u).mpr hut, (hA₀ v).mpr hvs⟩
    · refine ⟨B₀, A₀, hdisj₀.symm, ?_, (hB₀ x).mpr hxt, (hA₀ b).mpr hbs⟩
      intro u v huv
      rcases hbw.mem_of_adj huv with ⟨hus, hvt⟩ | ⟨hut, hvs⟩
      · exact Or.inr ⟨(hA₀ u).mpr hus, (hB₀ v).mpr hvt⟩
      · exact Or.inl ⟨(hB₀ u).mpr hut, (hA₀ v).mpr hvs⟩
  rcases hpart with ⟨A, B, hdisj, hbip, hxA, hbB⟩
  have hlem1 := conflictFinset_card_le G hdisj hbip hxA hbB hxb
  have hNx_eq : G.neighborFinset x = {b} := by
    have hcard1 : #(G.neighborFinset x) = 1 := by simpa using hx1
    obtain ⟨w, hw⟩ := card_eq_one.mp hcard1
    have hbm : b ∈ G.neighborFinset x := (G.mem_neighborFinset x b).mpr hxb
    rw [hw] at hbm ⊢
    rw [mem_singleton.mp hbm]
  have herase_empty : (G.neighborFinset x).erase b = ∅ := by
    rw [hNx_eq, erase_singleton]
  rw [herase_empty, sum_empty, Nat.add_zero] at hlem1
  have hxb_mem : x ∈ G.neighborFinset b := (G.mem_neighborFinset b x).mpr hxb.symm
  have hsum_split : ∑ y ∈ G.neighborFinset b, G.degree y =
      G.degree x + ∑ y ∈ (G.neighborFinset b).erase x, G.degree y :=
    (add_sum_erase (G.neighborFinset b) (fun y => G.degree y) hxb_mem).symm
  have hsum_rem : ∑ y ∈ (G.neighborFinset b).erase x, G.degree y ≤
      (G.degree b - 1) * (θ₀ - G.degree b) := by
    have hle_each : ∀ y ∈ (G.neighborFinset b).erase x, G.degree y ≤ θ₀ - G.degree b := by
      intro y hy
      have hby : G.Adj b y := (G.mem_neighborFinset b y).mp (mem_of_mem_erase hy)
      have hsum_by := (degree_add_degree_le_oreDegree G hby).trans hore
      omega
    have hcard_er : #((G.neighborFinset b).erase x) = G.degree b - 1 := by
      rw [card_erase_of_mem hxb_mem, card_neighborFinset_eq_degree]
    calc ∑ y ∈ (G.neighborFinset b).erase x, G.degree y
        ≤ ∑ _y ∈ (G.neighborFinset b).erase x, (θ₀ - G.degree b) := Finset.sum_le_sum hle_each
      _ = #((G.neighborFinset b).erase x) * (θ₀ - G.degree b) := by simp
      _ = (G.degree b - 1) * (θ₀ - G.degree b) := by rw [hcard_er]
  omega

private theorem four_mul_le_add_sq (a c : ℕ) : 4 * (a * c) ≤ (a + c) ^ 2 := by
  rcases le_total a c with hac | hca
  · set d : ℕ := c - a
    have hc : c = a + d := by omega
    rw [hc]
    simp only [pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_comm d a]
    omega
  · set d : ℕ := a - c
    have ha : a = c + d := by omega
    rw [ha]
    simp only [pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_comm d c]
    omega

/-- **Tseng Lemma 2 (strict `< θ₀^2 / 4` reducibility)**: every pendant edge in a bipartite graph
with `oreDegree G ≤ θ₀` has strictly fewer than `θ₀ ^ 2 / 4` conflicting edges. -/
theorem conflictFinset_card_lt_of_degree_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbipG : G.IsBipartite)
    {θ₀ : ℕ} (hore : oreDegree G ≤ θ₀) {x b : V} (hx1 : G.degree x = 1) (hxb : G.Adj x b) :
    #(conflictFinset G s(x, b)) < θ₀ ^ 2 / 4 := by
  have hle := conflictFinset_card_le_of_degree_eq_one G hbipG hore hx1 hxb
  have hdb_pos : 1 ≤ G.degree b := hxb.degree_pos_right
  have hsum : G.degree x + G.degree b ≤ θ₀ :=
    (degree_add_degree_le_oreDegree G hxb).trans hore
  have hθ2 : 2 ≤ θ₀ := by omega
  set a : ℕ := G.degree b - 1
  set c : ℕ := θ₀ - G.degree b
  have hac : a + c = θ₀ - 1 := by omega
  have hamgm : 4 * (a * c) ≤ (θ₀ - 1) ^ 2 := hac ▸ four_mul_le_add_sq a c
  have hdiv_lt : (θ₀ - 1) ^ 2 / 4 < θ₀ ^ 2 / 4 := by
    rcases Nat.even_or_odd θ₀ with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · set d : ℕ := m - 1
      have hm : m = d + 1 := by omega
      have h1 : m + m - 1 = 2 * d + 1 := by omega
      have h2 : m + m = 2 * (d + 1) := by omega
      rw [h1, h2, two_mul_add_one_sq d, two_mul_sq (d + 1)]
      have hexp : (d + 1) * (d + 1) = d * d + 2 * d + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      rw [hexp]
      omega
    · have hm : 1 ≤ m := by omega
      have h1 : 2 * m + 1 - 1 = 2 * m := by omega
      rw [h1, two_mul_sq m, two_mul_add_one_sq m]
      omega
  have hac_div : a * c ≤ (θ₀ - 1) ^ 2 / 4 := by omega
  exact lt_of_le_of_lt (hle.trans hac_div) hdiv_lt

/-- Leaf-deletion coloring extension: if `G.degree x = 1` and `G.deleteIncidenceSet x` is strongly
`k`-colorable with `#(conflictFinset G s(x, b)) < k`, then `G` is strongly `k`-colorable. -/
theorem extend_coloring_of_degree_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x b : V} (hx1 : G.degree x = 1) (hxb : G.Adj x b)
    {k : ℕ} (hlt : #(conflictFinset G s(x, b)) < k)
    (hcol : ∃ c₀ : (G.deleteIncidenceSet x).edgeFinset → Fin k,
      IsStrongEdgeColoring (G.deleteIncidenceSet x) k c₀) :
    ∃ c : G.edgeFinset → Fin k, IsStrongEdgeColoring G k c := by
  obtain ⟨c₀, hc₀⟩ := hcol
  have hon₀ : IsStrongOn G (G.deleteIncidenceSet x).edgeFinset k c₀ :=
    IsStrongOn.of_deleteIncidenceSet G x hc₀
  have hsub : (G.deleteIncidenceSet x).edgeFinset ⊆ G.edgeFinset :=
    edgeFinset_mono (G.deleteIncidenceSet_le x)
  have hnotMem : s(x, b) ∉ (G.deleteIncidenceSet x).edgeFinset := by
    rw [mem_edgeFinset, G.edgeSet_deleteIncidenceSet x]
    intro h
    exact h.2 ⟨hxb, Sym2.mem_mk_left x b⟩
  obtain ⟨c₁, hc₁⟩ := hon₀.insertEdge_of_conflictFinset_lt G hsub hnotMem hlt
  have hNx_eq : G.neighborFinset x = {b} := by
    have hcard1 : #(G.neighborFinset x) = 1 := by simpa using hx1
    obtain ⟨w, hw⟩ := card_eq_one.mp hcard1
    have hbm : b ∈ G.neighborFinset x := (G.mem_neighborFinset x b).mpr hxb
    rw [hw] at hbm ⊢
    rw [mem_singleton.mp hbm]
  have heq_set : insert s(x, b) (G.deleteIncidenceSet x).edgeFinset = G.edgeFinset := by
    ext f
    simp only [mem_insert, mem_edgeFinset, G.edgeSet_deleteIncidenceSet x, Set.mem_sdiff]
    constructor
    · rintro (rfl | ⟨hf, _⟩)
      · exact hxb
      · exact hf
    · intro hf
      by_cases hfx : f ∈ G.incidenceSet x
      · left
        rcases hfx with ⟨_, hxf⟩
        induction f using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := hf
          obtain hxu | hxv := Sym2.mem_iff.mp hxf
          · subst hxu
            have hvb : v = b := mem_singleton.mp (hNx_eq ▸ (G.mem_neighborFinset x v).mpr huv)
            rw [hvb]
          · subst hxv
            have hub : u = b :=
              mem_singleton.mp (hNx_eq ▸ (G.mem_neighborFinset x u).mpr huv.symm)
            rw [hub, Sym2.eq_swap]
      · exact Or.inr ⟨hf, hfx⟩
  have hmem_ins : ∀ e : G.edgeFinset,
      (e : Sym2 V) ∈ insert s(x, b) (G.deleteIncidenceSet x).edgeFinset := by
    intro e
    rw [heq_set]
    exact e.2
  refine ⟨fun e => c₁ ⟨e.1, hmem_ins e⟩, fun e₁ e₂ hconf => ?_⟩
  exact hc₁ ⟨e₁.1, hmem_ins e₁⟩ ⟨e₂.1, hmem_ins e₂⟩ hconf

/-- **Tseng Lemma 3**: conflict bound for an edge `s(x, b)` at a degree-`2` vertex `x` with
`G.neighborFinset x = {b, b'}`. -/
theorem conflictFinset_card_le_of_degree_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hdisj : Disjoint A B)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    {x b b' : V} (hx : x ∈ A) (hb : b ∈ B) (hbb' : b ≠ b')
    (hNx : G.neighborFinset x = {b, b'}) :
    #(conflictFinset G s(x, b)) + 1 ≤
      (∑ y ∈ G.neighborFinset b, G.degree y) +
        (G.degree b' - #(G.neighborFinset b' ∩ G.neighborFinset b)) := by
  have hxb : G.Adj x b := (G.mem_neighborFinset x b).mp (by simp [hNx])
  have hlem1 := conflictFinset_card_le G hdisj hbip hx hb hxb
  have herase : (G.neighborFinset x).erase b = {b'} := by
    rw [hNx]
    ext w
    simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · exact False.elim (hne rfl)
      · rfl
    · rintro rfl
      exact ⟨hbb'.symm, Or.inr rfl⟩
  rw [herase, sum_singleton] at hlem1
  exact hlem1

/-- **Tseng Lemma 3 (`θ₀ ≥ 9` arithmetic reduction)**: when `9 ≤ θ₀`, `oreDegree G ≤ θ₀`,
`G.degree b = θ₀ - 2`, and `G.degree b' ≤ θ₀ - 2`, the edge `s(x, b)` has strictly fewer than
`θ₀ ^ 2 / 4` conflicts. -/
theorem conflictFinset_card_lt_of_degree_eq_two_ge_nine {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hdisj : Disjoint A B)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    {θ₀ : ℕ} (hθ9 : 9 ≤ θ₀) (hore : oreDegree G ≤ θ₀)
    {x b b' : V} (hx : x ∈ A) (hb : b ∈ B) (hbb' : b ≠ b')
    (hNx : G.neighborFinset x = {b, b'})
    (hdb : G.degree b = θ₀ - 2) (hdb' : G.degree b' ≤ θ₀ - 2) :
    #(conflictFinset G s(x, b)) < θ₀ ^ 2 / 4 := by
  have hlem3 := conflictFinset_card_le_of_degree_eq_two G hdisj hbip hx hb hbb' hNx
  have hxb : G.Adj x b := (G.mem_neighborFinset x b).mp (by simp [hNx])
  have hxb' : G.Adj x b' := (G.mem_neighborFinset x b').mp (by simp [hNx])
  have hinter_pos : 1 ≤ #(G.neighborFinset b' ∩ G.neighborFinset b) := by
    refine card_pos.mpr ⟨x, mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact (G.mem_neighborFinset b' x).mpr hxb'.symm
    · exact (G.mem_neighborFinset b x).mpr hxb.symm
  have hsum_b : ∑ y ∈ G.neighborFinset b, G.degree y ≤ (θ₀ - 2) * 2 := by
    have hle_each : ∀ y ∈ G.neighborFinset b, G.degree y ≤ 2 := by
      intro y hy
      have hby : G.Adj b y := (G.mem_neighborFinset b y).mp hy
      have hsum := (degree_add_degree_le_oreDegree G hby).trans hore
      omega
    calc ∑ y ∈ G.neighborFinset b, G.degree y
        ≤ ∑ _y ∈ G.neighborFinset b, 2 := Finset.sum_le_sum hle_each
      _ = G.degree b * 2 := by simp
      _ = (θ₀ - 2) * 2 := by rw [hdb]
  have hcf_le : #(conflictFinset G s(x, b)) ≤ 3 * θ₀ - 8 := by omega
  have hquad : 4 * (3 * θ₀ - 7) ≤ θ₀ ^ 2 := by
    set d : ℕ := θ₀ - 9
    have hθ_eq : θ₀ = d + 9 := by omega
    rw [hθ_eq]
    simp only [pow_two, Nat.add_mul, Nat.mul_add]
    omega
  omega

/-! ## 4. Small Ore-Degree (`θ ≤ 4`) and Large Ore-Degree (`θ ≥ 12`) Regimes -/

private theorem strong_colorable_four_of_bipartite_deg_le_two
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hdisj : Disjoint A B)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hA : ∀ a ∈ A, G.degree a ≤ 2) (hB : ∀ b ∈ B, G.degree b ≤ 2) :
    ∃ c : G.edgeFinset → Fin 4, IsStrongEdgeColoring G 4 c := by
  let bsing (φ : G.edgeFinset → Fin 2) : Prop :=
    ∀ b ∈ B, ∀ e₁ e₂ : G.edgeFinset, b ∈ e₁.1 → b ∈ e₂.1 → φ e₁ = φ e₂ → e₁ = e₂
  have hex_ends : ∀ e : G.edgeFinset, ∃ a b, a ∈ A ∧ b ∈ B ∧ G.Adj a b ∧ e.1 = s(a, b) := by
    intro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := mem_edgeFinset.mp he
      rcases hbip u v huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
      · exact ⟨u, v, huA, hvB, huv, rfl⟩
      · exact ⟨v, u, hvA, huB, huv.symm, Sym2.eq_swap⟩
  let aEnd (e : G.edgeFinset) : V := Classical.choose (hex_ends e)
  let bEnd (e : G.edgeFinset) : V := Classical.choose (Classical.choose_spec (hex_ends e))
  have hend_spec : ∀ e : G.edgeFinset,
      aEnd e ∈ A ∧ bEnd e ∈ B ∧ G.Adj (aEnd e) (bEnd e) ∧ e.1 = s(aEnd e, bEnd e) :=
    fun e => Classical.choose_spec (Classical.choose_spec (hex_ends e))
  have haEnd_eq : ∀ (e : G.edgeFinset) {a : V}, a ∈ A → a ∈ e.1 → a = aEnd e := by
    intro e a haA hae
    rcases hend_spec e with ⟨_, hbB, _, heq⟩
    rw [heq] at hae
    rcases Sym2.mem_iff.mp hae with rfl | rfl
    · rfl
    · exact False.elim (Finset.disjoint_left.mp hdisj haA hbB)
  have hbEnd_eq : ∀ (e : G.edgeFinset) {b : V}, b ∈ B → b ∈ e.1 → b = bEnd e := by
    intro e b hbB hbe
    rcases hend_spec e with ⟨haA, _, _, heq⟩
    rw [heq] at hbe
    rcases Sym2.mem_iff.mp hbe with rfl | rfl
    · exact False.elim (Finset.disjoint_left.mp hdisj haA hbB)
    · rfl
  have hex_bsing : ∃ φ : G.edgeFinset → Fin 2, bsing φ := by
    let toInc (b : V) (x : {e : G.edgeFinset // b ∈ e.1}) : G.incidenceFinset b :=
      ⟨x.1.1, (G.mem_incidenceFinset (e := x.1.1)).mpr ⟨mem_edgeFinset.mp x.1.2, x.2⟩⟩
    let locEqv (b : V) : {e : G.edgeFinset // b ∈ e.1} ≃ Fin (G.degree b) := by
      refine (Fintype.equivFin _).trans (finCongr ?_)
      rw [← G.card_incidenceFinset_eq_degree b]
      rw [Fintype.card_of_bijective (f := toInc b)]
      · simp
      · refine ⟨fun x₁ x₂ h => ?_, fun y => ?_⟩
        · have hval : (toInc b x₁).1 = (toInc b x₂).1 := congrArg Subtype.val h
          exact Subtype.ext (Subtype.ext hval)
        · have hy : y.1 ∈ G.incidenceSet b := (G.mem_incidenceFinset (e := y.1)).mp y.2
          exact ⟨⟨⟨y.1, mem_edgeFinset.mpr hy.1⟩, hy.2⟩, rfl⟩
    let localLabel (b : V) (e : G.edgeFinset) : Fin 2 :=
      if hb : b ∈ B ∧ b ∈ e.1 then Fin.castLE (hB b hb.1) (locEqv b ⟨e, hb.2⟩) else 0
    let φ₀ : G.edgeFinset → Fin 2 := fun e => localLabel (bEnd e) e
    refine ⟨φ₀, fun b hb e₁ e₂ he₁ he₂ hφ => ?_⟩
    have hb₁ : bEnd e₁ = b := (hbEnd_eq e₁ hb he₁).symm
    have hb₂ : bEnd e₂ = b := (hbEnd_eq e₂ hb he₂).symm
    change localLabel (bEnd e₁) e₁ = localLabel (bEnd e₂) e₂ at hφ
    rw [hb₁, hb₂] at hφ
    have hbh₁ : b ∈ B ∧ b ∈ e₁.1 := ⟨hb, he₁⟩
    have hbh₂ : b ∈ B ∧ b ∈ e₂.1 := ⟨hb, he₂⟩
    simp only [localLabel, hbh₁, hbh₂] at hφ
    have hval : (locEqv b ⟨e₁, he₁⟩).1 = (locEqv b ⟨e₂, he₂⟩).1 :=
      congrArg (fun z : Fin 2 => z.1) hφ
    have hinj := (locEqv b).injective (Fin.ext hval)
    exact congrArg Subtype.val hinj
  classical
  let dupPred (φ : G.edgeFinset → Fin 2) (a : V) : Prop :=
    G.degree a = 2 ∧ ∀ e₁ e₂ : G.edgeFinset, a ∈ e₁.1 → a ∈ e₂.1 → φ e₁ = φ e₂
  let dupSet (φ : G.edgeFinset → Fin 2) : Finset V := A.filter (dupPred φ)
  let validSet : Finset (G.edgeFinset → Fin 2) := univ.filter bsing
  have hvalid_ne : validSet.Nonempty := by
    obtain ⟨φ₀, hφ₀⟩ := hex_bsing
    exact ⟨φ₀, mem_filter.mpr ⟨mem_univ φ₀, hφ₀⟩⟩
  let score : (G.edgeFinset → Fin 2) → ℕ := fun ψ => #(dupSet ψ)
  obtain ⟨φ, hφ_mem, hφ_eq⟩ :=
    mem_image.mp (max'_mem (validSet.image score) (hvalid_ne.image score))
  have hφ_bsing : bsing φ := (mem_filter.mp hφ_mem).2
  have hφ_max : ∀ ψ, bsing ψ → #(dupSet ψ) ≤ #(dupSet φ) := by
    intro ψ hψ
    change score ψ ≤ score φ
    rw [hφ_eq]
    exact le_max' _ _ (mem_image_of_mem score (mem_filter.mpr ⟨mem_univ ψ, hψ⟩))
  have hswap : ∀ (e : G.edgeFinset), aEnd e ∉ dupSet φ →
      ∀ a' ∈ G.neighborFinset (bEnd e), a' ≠ aEnd e →
      ∀ e' : G.edgeFinset, a' ∈ e'.1 → φ e' ≠ φ e := by
    intro e hnot_dup a' ha' hne_a e' ha'e' hφ_eq_i
    rcases hend_spec e with ⟨haA, hbB, _, he_eq⟩
    have hadj_a'b : G.Adj a' (bEnd e) := ((G.mem_neighborFinset (bEnd e) a').mp ha').symm
    have ha'A : a' ∈ A := by
      rcases hbip a' (bEnd e) hadj_a'b with ⟨h, _⟩ | ⟨_, hbA⟩
      · exact h
      · exact False.elim (Finset.disjoint_left.mp hdisj hbA hbB)
    let eb' : G.edgeFinset := ⟨s(a', bEnd e), mem_edgeFinset.mpr hadj_a'b⟩
    have he_ne_eb' : eb' ≠ e := by
      intro heq
      have ha'_in : a' ∈ e.1 := heq ▸ Sym2.mem_mk_left a' (bEnd e)
      exact hne_a (haEnd_eq e ha'A ha'_in)
    have hb_in_e : bEnd e ∈ e.1 := he_eq ▸ Sym2.mem_mk_right _ _
    have hb_in_eb' : bEnd e ∈ eb'.1 := Sym2.mem_mk_right a' (bEnd e)
    have hφ_eb'_ne : φ eb' ≠ φ e :=
      fun h => he_ne_eb' (hφ_bsing (bEnd e) hbB eb' e hb_in_eb' hb_in_e h)
    have he'_ne_eb' : e' ≠ eb' := fun h => hφ_eb'_ne (h ▸ hφ_eq_i)
    have he'_ne_e : e' ≠ e := fun h => hne_a (haEnd_eq e ha'A (h ▸ ha'e'))
    have hdeg_a'2 : G.degree a' = 2 := by
      have hle2 : G.degree a' ≤ 2 := hA a' ha'A
      have hsub2 : ({eb'.1, e'.1} : Finset (Sym2 V)) ⊆ G.incidenceFinset a' := by
        intro f hf
        rcases mem_insert.mp hf with rfl | hf'
        · exact (G.mem_incidenceFinset (e := eb'.1)).mpr ⟨hadj_a'b, Sym2.mem_mk_left _ _⟩
        · rw [mem_singleton.mp hf']
          exact (G.mem_incidenceFinset (e := e'.1)).mpr ⟨mem_edgeFinset.mp e'.2, ha'e'⟩
      have hne_val : eb'.1 ≠ e'.1 := fun h => he'_ne_eb' (Subtype.ext h.symm)
      have h2le : 2 ≤ #(G.incidenceFinset a') := by
        simpa [card_pair hne_val] using card_le_card hsub2
      rw [card_incidenceFinset_eq_degree] at h2le
      omega
    have ha'_not_dup : a' ∉ dupSet φ := by
      intro hmem
      have heq_ee' : φ eb' = φ e' := (mem_filter.mp hmem).2.2 eb' e' (Sym2.mem_mk_left _ _) ha'e'
      exact hφ_eb'_ne (heq_ee'.trans hφ_eq_i)
    let ψ : G.edgeFinset → Fin 2 := fun x =>
      if x = e then φ eb' else if x = eb' then φ e else φ x
    have hψ_e : ψ e = φ eb' := by simp [ψ]
    have hψ_eb' : ψ eb' = φ e := by simp [ψ, he_ne_eb']
    have hψ_other : ∀ x : G.edgeFinset, x ≠ e → x ≠ eb' → ψ x = φ x := by
      intro x hxe hxeb
      simp [ψ, hxe, hxeb]
    have hb_only : ∀ (x : G.edgeFinset) {b₀ : V}, b₀ ∈ B → b₀ ∈ x.1 →
        (x = e ∨ x = eb') → b₀ = bEnd e := by
      intro x b₀ hb₀ hbx hor
      rcases hor with rfl | rfl
      · exact hbEnd_eq x hb₀ hbx
      · rcases Sym2.mem_iff.mp hbx with rfl | rfl
        · exact False.elim (Finset.disjoint_left.mp hdisj ha'A hb₀)
        · rfl
    have hψ_bsing : bsing ψ := by
      intro b₀ hb₀ x₁ x₂ hx₁ hx₂ hψeq
      by_cases hb₀_eq : b₀ = bEnd e
      · subst hb₀_eq
        by_cases h1e : x₁ = e
        · rw [h1e, hψ_e] at hψeq
          by_cases h2e : x₂ = e
          · exact h1e.trans h2e.symm
          · by_cases h2eb : x₂ = eb'
            · rw [h2eb, hψ_eb'] at hψeq
              exact False.elim (he_ne_eb' (hφ_bsing _ hb₀ eb' e hb_in_eb' hb_in_e hψeq))
            · rw [hψ_other x₂ h2e h2eb] at hψeq
              exact False.elim (h2eb (hφ_bsing _ hb₀ eb' x₂ hb_in_eb' hx₂ hψeq).symm)
        · by_cases h1eb : x₁ = eb'
          · rw [h1eb, hψ_eb'] at hψeq
            by_cases h2e : x₂ = e
            · rw [h2e, hψ_e] at hψeq
              exact False.elim (he_ne_eb' (hφ_bsing _ hb₀ eb' e hb_in_eb' hb_in_e hψeq.symm))
            · by_cases h2eb : x₂ = eb'
              · exact h1eb.trans h2eb.symm
              · rw [hψ_other x₂ h2e h2eb] at hψeq
                exact False.elim (h2e (hφ_bsing _ hb₀ e x₂ hb_in_e hx₂ hψeq).symm)
          · rw [hψ_other x₁ h1e h1eb] at hψeq
            by_cases h2e : x₂ = e
            · rw [h2e, hψ_e] at hψeq
              exact False.elim (h1eb (hφ_bsing _ hb₀ x₁ eb' hx₁ hb_in_eb' hψeq))
            · by_cases h2eb : x₂ = eb'
              · rw [h2eb, hψ_eb'] at hψeq
                exact False.elim (h1e (hφ_bsing _ hb₀ x₁ e hx₁ hb_in_e hψeq))
              · rw [hψ_other x₂ h2e h2eb] at hψeq
                exact hφ_bsing _ hb₀ x₁ x₂ hx₁ hx₂ hψeq
      · have hx₁_ne_e : x₁ ≠ e := fun h => hb₀_eq (hb_only x₁ hb₀ hx₁ (Or.inl h))
        have hx₁_ne_eb' : x₁ ≠ eb' := fun h => hb₀_eq (hb_only x₁ hb₀ hx₁ (Or.inr h))
        have hx₂_ne_e : x₂ ≠ e := fun h => hb₀_eq (hb_only x₂ hb₀ hx₂ (Or.inl h))
        have hx₂_ne_eb' : x₂ ≠ eb' := fun h => hb₀_eq (hb_only x₂ hb₀ hx₂ (Or.inr h))
        rw [hψ_other x₁ hx₁_ne_e hx₁_ne_eb', hψ_other x₂ hx₂_ne_e hx₂_ne_eb'] at hψeq
        exact hφ_bsing b₀ hb₀ x₁ x₂ hx₁ hx₂ hψeq
    have hdup_sub : insert a' (dupSet φ) ⊆ dupSet ψ := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz_dup
      · refine mem_filter.mpr ⟨ha'A, hdeg_a'2, fun x₁ x₂ hx₁ hx₂ => ?_⟩
        have hpair : ({eb'.1, e'.1} : Finset (Sym2 V)) = G.incidenceFinset z := by
          apply eq_of_subset_of_card_le
          · intro f hf
            rcases mem_insert.mp hf with rfl | hf'
            · exact (G.mem_incidenceFinset (e := eb'.1)).mpr ⟨hadj_a'b, Sym2.mem_mk_left _ _⟩
            · rw [mem_singleton.mp hf']
              exact (G.mem_incidenceFinset (e := e'.1)).mpr ⟨mem_edgeFinset.mp e'.2, ha'e'⟩
          · have hne_val : eb'.1 ≠ e'.1 := fun h => he'_ne_eb' (Subtype.ext h.symm)
            rw [card_incidenceFinset_eq_degree, hdeg_a'2, card_pair hne_val]
        have hmem_pair : ∀ x : G.edgeFinset, z ∈ x.1 → x = eb' ∨ x = e' := by
          intro x hx
          have hinc : x.1 ∈ G.incidenceFinset z :=
            (G.mem_incidenceFinset (e := x.1)).mpr ⟨mem_edgeFinset.mp x.2, hx⟩
          rw [← hpair] at hinc
          rcases mem_insert.mp hinc with h1 | h2
          · exact Or.inl (Subtype.ext h1)
          · exact Or.inr (Subtype.ext (mem_singleton.mp h2))
        have hψ_e' : ψ e' = φ e := (hψ_other e' he'_ne_e he'_ne_eb').trans hφ_eq_i
        rcases hmem_pair x₁ hx₁ with rfl | rfl <;> rcases hmem_pair x₂ hx₂ with rfl | rfl <;>
          simp [hψ_eb', hψ_e']
      · have hzA : z ∈ A := (mem_filter.mp hz_dup).1
        have hzd : dupPred φ z := (mem_filter.mp hz_dup).2
        have hz_ne_a : z ≠ aEnd e := fun h => hnot_dup (h ▸ hz_dup)
        have hz_ne_a' : z ≠ a' := fun h => ha'_not_dup (h ▸ hz_dup)
        refine mem_filter.mpr ⟨hzA, hzd.1, fun x₁ x₂ hx₁ hx₂ => ?_⟩
        have hx₁_ne_e : x₁ ≠ e := fun h => hz_ne_a (haEnd_eq e hzA (h ▸ hx₁))
        have hx₁_ne_eb' : x₁ ≠ eb' := fun h => hz_ne_a' (by
          have : a' = aEnd eb' := haEnd_eq eb' ha'A (Sym2.mem_mk_left _ _)
          exact (haEnd_eq eb' hzA (h ▸ hx₁)).trans this.symm)
        have hx₂_ne_e : x₂ ≠ e := fun h => hz_ne_a (haEnd_eq e hzA (h ▸ hx₂))
        have hx₂_ne_eb' : x₂ ≠ eb' := fun h => hz_ne_a' (by
          have : a' = aEnd eb' := haEnd_eq eb' ha'A (Sym2.mem_mk_left _ _)
          exact (haEnd_eq eb' hzA (h ▸ hx₂)).trans this.symm)
        rw [hψ_other x₁ hx₁_ne_e hx₁_ne_eb', hψ_other x₂ hx₂_ne_e hx₂_ne_eb']
        exact hzd.2 x₁ x₂ hx₁ hx₂
    have hlt_dup : #(dupSet φ) < #(dupSet ψ) := by
      have hcard_ins := card_le_card hdup_sub
      rw [card_insert_of_notMem ha'_not_dup] at hcard_ins
      omega
    exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt_dup (hφ_max ψ hψ_bsing))
  obtain ⟨dupSubCol, hdup_inj⟩ : ∃ f : G.edgeFinset → Fin 2,
      ∀ a ∈ dupSet φ, ∀ e₁ e₂ : G.edgeFinset, a ∈ e₁.1 → a ∈ e₂.1 → f e₁ = f e₂ → e₁ = e₂ := by
    let toIncA (a : V) (x : {e : G.edgeFinset // a ∈ e.1}) : G.incidenceFinset a :=
      ⟨x.1.1, (G.mem_incidenceFinset (e := x.1.1)).mpr ⟨mem_edgeFinset.mp x.1.2, x.2⟩⟩
    let dupEqv : ∀ a ∈ dupSet φ, {e : G.edgeFinset // a ∈ e.1} ≃ Fin 2 := by
      intro a ha
      refine (Fintype.equivFin _).trans (finCongr ?_)
      have hdeg2 : G.degree a = 2 := (mem_filter.mp ha).2.1
      rw [← hdeg2, ← G.card_incidenceFinset_eq_degree a]
      rw [Fintype.card_of_bijective (f := toIncA a)]
      · simp
      · refine ⟨fun x₁ x₂ h => ?_, fun y => ?_⟩
        · have hval : (toIncA a x₁).1 = (toIncA a x₂).1 := congrArg Subtype.val h
          exact Subtype.ext (Subtype.ext hval)
        · have hy : y.1 ∈ G.incidenceSet a := (G.mem_incidenceFinset (e := y.1)).mp y.2
          exact ⟨⟨⟨y.1, mem_edgeFinset.mpr hy.1⟩, hy.2⟩, rfl⟩
    let locA (a : V) (e : G.edgeFinset) : Fin 2 :=
      if h : a ∈ dupSet φ ∧ a ∈ e.1 then dupEqv a h.1 ⟨e, h.2⟩ else 0
    refine ⟨fun e => locA (aEnd e) e, fun a ha e₁ e₂ he₁ he₂ hf => ?_⟩
    have haA : a ∈ A := (mem_filter.mp ha).1
    have ha₁ : aEnd e₁ = a := (haEnd_eq e₁ haA he₁).symm
    have ha₂ : aEnd e₂ = a := (haEnd_eq e₂ haA he₂).symm
    change locA (aEnd e₁) e₁ = locA (aEnd e₂) e₂ at hf
    rw [ha₁, ha₂] at hf
    have hh₁ : a ∈ dupSet φ ∧ a ∈ e₁.1 := ⟨ha, he₁⟩
    have hh₂ : a ∈ dupSet φ ∧ a ∈ e₂.1 := ⟨ha, he₂⟩
    simp only [locA, hh₁, hh₂] at hf
    exact congrArg Subtype.val ((dupEqv a ha).injective hf)
  have hsingle_conf : ∀ (e f : G.edgeFinset), aEnd e ∉ dupSet φ → φ f = φ e →
      EdgesConflict G e.1 f.1 →
      aEnd f ∈ dupSet φ ∧ bEnd f ∈ (G.neighborFinset (aEnd e)).erase (bEnd e) := by
    intro e f he_sing hφf hconf
    rcases hend_spec e with ⟨haA, hbB, hab, he_eq⟩
    rcases hend_spec f with ⟨hafA, hbfB, _, hf_eq⟩
    rw [he_eq] at hconf
    rcases (edgesConflict_adj_iff_mem_neighborUnion G hab f.1).mp hconf with ⟨hne_fe, w, hwf, hwu⟩
    have hef_ne : f ≠ e := fun h => hne_fe (h ▸ he_eq)
    have haf_ne_ae : aEnd f ≠ aEnd e := by
      intro ha_eq
      apply he_sing
      have hpair_eq : ({e.1, f.1} : Finset (Sym2 V)) = G.incidenceFinset (aEnd e) := by
        apply eq_of_subset_of_card_le
        · intro g hg
          rcases mem_insert.mp hg with rfl | hg'
          · exact (G.mem_incidenceFinset (e := e.1)).mpr
              ⟨mem_edgeFinset.mp e.2, he_eq ▸ Sym2.mem_mk_left _ _⟩
          · rw [mem_singleton.mp hg']
            exact (G.mem_incidenceFinset (e := f.1)).mpr
              ⟨mem_edgeFinset.mp f.2, ha_eq ▸ hf_eq ▸ Sym2.mem_mk_left _ _⟩
        · have hne_val : e.1 ≠ f.1 := fun h => hef_ne (Subtype.ext h.symm)
          rw [card_incidenceFinset_eq_degree, card_pair hne_val]
          exact hA (aEnd e) haA
      refine mem_filter.mpr ⟨haA, ?_, ?_⟩
      · have hne_val : e.1 ≠ f.1 := fun h => hef_ne (Subtype.ext h.symm)
        have hc := congrArg Finset.card hpair_eq
        rw [card_pair hne_val, card_incidenceFinset_eq_degree] at hc
        exact hc.symm
      · intro x₁ x₂ hx₁ hx₂
        have hpair : ∀ x : G.edgeFinset, aEnd e ∈ x.1 → x = e ∨ x = f := by
          intro x hx
          have hinc : x.1 ∈ G.incidenceFinset (aEnd e) :=
            (G.mem_incidenceFinset (e := x.1)).mpr ⟨mem_edgeFinset.mp x.2, hx⟩
          rw [← hpair_eq] at hinc
          rcases mem_insert.mp hinc with h1 | h2
          · exact Or.inl (Subtype.ext h1)
          · exact Or.inr (Subtype.ext (mem_singleton.mp h2))
        rcases hpair x₁ hx₁ with rfl | rfl <;> rcases hpair x₂ hx₂ with rfl | rfl <;>
          simp [hφf]
    have hbf_in : bEnd f ∈ (G.neighborFinset (aEnd e)).erase (bEnd e) := by
      rw [hf_eq] at hwf
      rcases Sym2.mem_iff.mp hwf with rfl | rfl
      · rcases mem_union.mp hwu with hwa | hwb
        · exfalso
          rcases hbip (aEnd e) (aEnd f) ((G.mem_neighborFinset _ _).mp hwa) with
            ⟨_, hB'⟩ | ⟨hB', _⟩
          · exact Finset.disjoint_left.mp hdisj hafA hB'
          · exact Finset.disjoint_left.mp hdisj haA hB'
        · exfalso
          exact hswap e he_sing (aEnd f) hwb haf_ne_ae f (hf_eq ▸ Sym2.mem_mk_left _ _) hφf
      · rcases mem_union.mp hwu with hwa | hwb
        · have hne_b : bEnd f ≠ bEnd e := fun hb_eq =>
            hef_ne (hφ_bsing (bEnd e) hbB f e (hb_eq ▸ hf_eq ▸ Sym2.mem_mk_right _ _)
              (he_eq ▸ Sym2.mem_mk_right _ _) hφf)
          exact mem_erase.mpr ⟨hne_b, hwa⟩
        · exfalso
          rcases hbip (bEnd e) (bEnd f) ((G.mem_neighborFinset _ _).mp hwb) with
            ⟨hA', _⟩ | ⟨_, hA'⟩
          · exact Finset.disjoint_left.mp hdisj hA' hbB
          · exact Finset.disjoint_left.mp hdisj hA' hbfB
    have hdf_dup : aEnd f ∈ dupSet φ := by
      by_contra hnot_f
      have hae_nb : aEnd e ∈ G.neighborFinset (bEnd f) :=
        (G.mem_neighborFinset (bEnd f) (aEnd e)).mpr
          (((G.mem_neighborFinset (aEnd e) (bEnd f)).mp (mem_of_mem_erase hbf_in)).symm)
      exact hswap f hnot_f (aEnd e) hae_nb haf_ne_ae.symm e
        (he_eq ▸ Sym2.mem_mk_left _ _) hφf.symm
    exact ⟨hdf_dup, hbf_in⟩
  obtain ⟨subCol, hsub_dup, hsub_sing⟩ : ∃ s : G.edgeFinset → Fin 2,
      (∀ e, aEnd e ∈ dupSet φ → s e = dupSubCol e) ∧
      (∀ e f, aEnd e ∉ dupSet φ → aEnd f ∈ dupSet φ → φ f = φ e →
        EdgesConflict G e.1 f.1 → s e ≠ dupSubCol f) := by
    have hex_one : ∀ e : G.edgeFinset, ∃ col : Fin 2,
        (aEnd e ∈ dupSet φ → col = dupSubCol e) ∧
        (aEnd e ∉ dupSet φ → ∀ f : G.edgeFinset, aEnd f ∈ dupSet φ →
          φ f = φ e → EdgesConflict G e.1 f.1 → col ≠ dupSubCol f) := by
      intro e
      by_cases hd : aEnd e ∈ dupSet φ
      · exact ⟨dupSubCol e, fun _ => rfl, fun hnot => False.elim (hnot hd)⟩
      · let badF : Finset G.edgeFinset :=
          univ.filter (fun f => aEnd f ∈ dupSet φ ∧ φ f = φ e ∧ EdgesConflict G e.1 f.1)
        have hbad_le1 : #badF ≤ 1 := by
          have hcard_er : #((G.neighborFinset (aEnd e)).erase (bEnd e)) ≤ 1 := by
            have hb_mem : bEnd e ∈ G.neighborFinset (aEnd e) :=
              (G.mem_neighborFinset _ _).mpr (hend_spec e).2.2.1
            rw [card_erase_of_mem hb_mem, card_neighborFinset_eq_degree]
            have := hA (aEnd e) (hend_spec e).1
            omega
          refine le_trans ?_ hcard_er
          have hinj : Set.InjOn bEnd (badF : Set G.edgeFinset) := by
            intro f₁ hf₁ f₂ hf₂ hbeq
            rcases (mem_filter.mp hf₁).2 with ⟨_, hφ₁, _⟩
            rcases (mem_filter.mp hf₂).2 with ⟨_, hφ₂, _⟩
            have hbf₂ : bEnd f₁ ∈ f₂.1 := by
              rw [hbeq]
              exact (hend_spec f₂).2.2.2 ▸ Sym2.mem_mk_right _ _
            exact hφ_bsing (bEnd f₁) (hend_spec f₁).2.1 f₁ f₂
              ((hend_spec f₁).2.2.2 ▸ Sym2.mem_mk_right _ _) hbf₂ (hφ₁.trans hφ₂.symm)
          rw [← card_image_of_injOn hinj]
          refine card_le_card (fun b' hb' => ?_)
          rcases mem_image.mp hb' with ⟨f, hf, rfl⟩
          rcases (mem_filter.mp hf).2 with ⟨_, hφf, hcf⟩
          exact (hsingle_conf e f hd hφf hcf).2
        have himg_lt2 : #(badF.image dupSubCol) < #(univ : Finset (Fin 2)) := by
          have := card_image_le (s := badF) (f := dupSubCol)
          have hcard2 : #(univ : Finset (Fin 2)) = 2 := by simp
          omega
        obtain ⟨col, _, hcol_not⟩ := exists_mem_notMem_of_card_lt_card himg_lt2
        refine ⟨col, fun h => False.elim (hd h), fun _ f hdf hφf hcf heq => ?_⟩
        exact hcol_not (heq ▸ mem_image_of_mem dupSubCol
          (mem_filter.mpr ⟨mem_univ f, hdf, hφf, hcf⟩))
    choose s hs₁ hs₂ using hex_one
    exact ⟨s, hs₁, fun e f hd hdf hφf hcf => hs₂ e hd f hdf hφf hcf⟩
  let pack4 (x y : Fin 2) : Fin 4 := ⟨2 * x.1 + y.1, by omega⟩
  refine ⟨fun e => pack4 (φ e) (subCol e), fun e₁ e₂ hconf heq => ?_⟩
  dsimp only [pack4] at heq
  have hval_eq : 2 * (φ e₁).1 + (subCol e₁).1 = 2 * (φ e₂).1 + (subCol e₂).1 :=
    congrArg (fun z : Fin 4 => z.1) heq
  have hφ_lt₁ := (φ e₁).2
  have hφ_lt₂ := (φ e₂).2
  have hs_lt₁ := (subCol e₁).2
  have hs_lt₂ := (subCol e₂).2
  have hφ_eq12 : φ e₁ = φ e₂ := Fin.ext (by omega)
  have hsub_eq : subCol e₁ = subCol e₂ := Fin.ext (by omega)
  by_cases hd₁ : aEnd e₁ ∈ dupSet φ
  · by_cases hd₂ : aEnd e₂ ∈ dupSet φ
    · by_cases ha_eq : aEnd e₁ = aEnd e₂
      · have hs₁ := hsub_dup e₁ hd₁
        have hs₂ := hsub_dup e₂ hd₂
        have hdup_eq : dupSubCol e₁ = dupSubCol e₂ := hs₁.symm.trans (hsub_eq.trans hs₂)
        have he₁_eq := hdup_inj (aEnd e₁) hd₁ e₁ e₂
          ((hend_spec e₁).2.2.2 ▸ Sym2.mem_mk_left _ _)
          (ha_eq ▸ (hend_spec e₂).2.2.2 ▸ Sym2.mem_mk_left _ _) hdup_eq
        exact hconf.1 (congrArg Subtype.val he₁_eq)
      · rcases hend_spec e₁ with ⟨ha₁A, hb₁B, hab₁, he₁_eq⟩
        rcases hend_spec e₂ with ⟨ha₂A, hb₂B, _, he₂_eq⟩
        rw [he₁_eq] at hconf
        rcases (edgesConflict_adj_iff_mem_neighborUnion G hab₁ e₂.1).mp hconf with ⟨_, w, hw, hwu⟩
        rw [he₂_eq] at hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · rcases mem_union.mp hwu with hwa | hwb
          · rcases hbip (aEnd e₁) (aEnd e₂) ((G.mem_neighborFinset _ _).mp hwa) with
              ⟨_, hB'⟩ | ⟨hB', _⟩
            · exact Finset.disjoint_left.mp hdisj ha₂A hB'
            · exact Finset.disjoint_left.mp hdisj ha₁A hB'
          · have hadj21 : G.Adj (aEnd e₂) (bEnd e₁) :=
              ((G.mem_neighborFinset _ _).mp hwb).symm
            let g : G.edgeFinset := ⟨s(aEnd e₂, bEnd e₁), mem_edgeFinset.mpr hadj21⟩
            have hφg : φ g = φ e₂ :=
              (mem_filter.mp hd₂).2.2 g e₂ (Sym2.mem_mk_left _ _)
                (he₂_eq ▸ Sym2.mem_mk_left _ _)
            have hg_eq : g = e₁ :=
              hφ_bsing (bEnd e₁) hb₁B g e₁ (Sym2.mem_mk_right _ _)
                (he₁_eq ▸ Sym2.mem_mk_right _ _) (hφg.trans hφ_eq12.symm)
            exact ha_eq (haEnd_eq e₁ ha₂A (hg_eq ▸ Sym2.mem_mk_left _ _)).symm
        · rcases mem_union.mp hwu with hwa | hwb
          · have hadj12 : G.Adj (aEnd e₁) (bEnd e₂) := (G.mem_neighborFinset _ _).mp hwa
            let g : G.edgeFinset := ⟨s(aEnd e₁, bEnd e₂), mem_edgeFinset.mpr hadj12⟩
            have hφg : φ g = φ e₁ :=
              (mem_filter.mp hd₁).2.2 g e₁ (Sym2.mem_mk_left _ _)
                (he₁_eq ▸ Sym2.mem_mk_left _ _)
            have hg_eq : g = e₂ :=
              hφ_bsing (bEnd e₂) hb₂B g e₂ (Sym2.mem_mk_right _ _)
                (he₂_eq ▸ Sym2.mem_mk_right _ _) (hφg.trans hφ_eq12)
            exact ha_eq (haEnd_eq e₂ ha₁A (hg_eq ▸ Sym2.mem_mk_left _ _))
          · rcases hbip (bEnd e₁) (bEnd e₂) ((G.mem_neighborFinset _ _).mp hwb) with
              ⟨hA', _⟩ | ⟨_, hA'⟩
            · exact Finset.disjoint_left.mp hdisj hA' hb₁B
            · exact Finset.disjoint_left.mp hdisj hA' hb₂B
    · exact hsub_sing e₂ e₁ hd₂ hd₁ hφ_eq12 hconf.symm (hsub_eq.symm.trans (hsub_dup e₁ hd₁))
  · by_cases hd₂ : aEnd e₂ ∈ dupSet φ
    · exact hsub_sing e₁ e₂ hd₁ hd₂ hφ_eq12.symm hconf (hsub_eq.trans (hsub_dup e₂ hd₂))
    · exact hd₂ (hsingle_conf e₁ e₂ hd₁ hφ_eq12.symm hconf).1

theorem strong_colorable_of_side_three_and_oreDegree_le_four
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hside : HasSideBoundedBipartition G 3) (h4 : oreDegree G ≤ 4) :
    ∃ c : G.edgeFinset → Fin ((oreDegree G) ^ 2 / 4),
      IsStrongEdgeColoring G ((oreDegree G) ^ 2 / 4) c := by
  classical
  set θ₀ : ℕ := oreDegree G
  have hne1 : θ₀ ≠ 1 := oreDegree_ne_one G
  by_cases hθ0 : θ₀ = 0
  · have hempty : G.edgeFinset = ∅ := (oreDegree_eq_zero_iff G).mp hθ0
    exact strong_colorable_of_edgeFinset_eq_empty G hempty _
  · have h2le : 2 ≤ θ₀ := by omega
    suffices hgen : ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
        #H.edgeFinset = m → HasSideBoundedBipartition H 3 → oreDegree H ≤ θ₀ →
        ∃ c : H.edgeFinset → Fin (θ₀ ^ 2 / 4), IsStrongEdgeColoring H (θ₀ ^ 2 / 4) c from
      hgen #G.edgeFinset G rfl hside (le_refl θ₀)
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro H _ hm hsideH horeH
      by_cases hleaf : ∃ x : V, H.degree x = 1
      · obtain ⟨x, hx1⟩ := hleaf
        obtain ⟨b, hxb⟩ := (H.degree_pos_iff_exists_adj x).mp (by omega)
        have hlt := conflictFinset_card_lt_of_degree_eq_one H hsideH.isBipartite horeH hx1 hxb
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
        by_cases hemptyH : H.edgeFinset = ∅
        · exact strong_colorable_of_edgeFinset_eq_empty H hemptyH _
        · have hmin2 : ∀ u v, H.Adj u v → 2 ≤ H.degree u ∧ 2 ≤ H.degree v := by
            intro u v huv
            have hu1 := huv.degree_pos_left
            have hv1 := huv.degree_pos_right
            have hu_ne1 := hleaf u
            have hv_ne1 := hleaf v
            omega
          have hθ4 : θ₀ = 4 := by
            obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hemptyH
            induction e using Sym2.ind with
            | _ u v =>
              have huv : H.Adj u v := mem_edgeFinset.mp he
              have ⟨hu2, hv2⟩ := hmin2 u v huv
              have hsum := (degree_add_degree_le_oreDegree H huv).trans horeH
              omega
          have hdeg_le2 : ∀ w : V, H.degree w ≤ 2 := by
            intro w
            by_cases hw0 : H.degree w = 0
            · omega
            · obtain ⟨z, hwz⟩ := (H.degree_pos_iff_exists_adj w).mp (by omega)
              have ⟨_, hz2⟩ := hmin2 w z hwz
              have hsum := (degree_add_degree_le_oreDegree H hwz).trans horeH
              omega
          rcases hsideH with ⟨A, B, hdisj, _, hbip, _⟩
          obtain ⟨c₄, hc₄⟩ := strong_colorable_four_of_bipartite_deg_le_two H hdisj hbip
            (fun a _ => hdeg_le2 a) (fun b _ => hdeg_le2 b)
          have hk4 : 4 ≤ θ₀ ^ 2 / 4 := by rw [hθ4]; decide
          exact hc₄.mono_colors hk4

/-- Universe-polymorphic transport of side-and-opposite degree-bounded bipartite graphs across
`ULift (Fin n)` so hypotheses quantifying over `{W : Type u}` apply to `{V : Type v}`. -/
theorem bipartite_strong_colorable_ulift.{u, v}
    {V : Type v} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (A B : Finset V) (hdisj : Disjoint A B) (hcov : ∀ x : V, x ∈ A ∨ x ∈ B)
    (hbip : ∀ x y, H.Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))
    {p q k : ℕ} (hA : ∀ a ∈ A, H.degree a ≤ p) (hB : ∀ b ∈ B, H.degree b ≤ q)
    (h_target : ∀ {W : Type u} [Fintype W] (HW : SimpleGraph W) [DecidableRel HW.Adj]
      (AW BW : Finset W), Disjoint AW BW → (∀ w : W, w ∈ AW ∨ w ∈ BW) →
      (∀ x y, HW.Adj x y → (x ∈ AW ∧ y ∈ BW) ∨ (x ∈ BW ∧ y ∈ AW)) →
      (∀ a ∈ AW, HW.degree a ≤ p) → (∀ b ∈ BW, HW.degree b ≤ q) →
      ∃ c : HW.edgeFinset → Fin k, IsStrongEdgeColoring HW k c) :
    ∃ c : H.edgeFinset → Fin k, IsStrongEdgeColoring H k c := by
  classical
  let W := ULift.{u} (Fin (Fintype.card V))
  let eqv : V ≃ W := (Fintype.equivFin V).trans Equiv.ulift.symm
  let HW : SimpleGraph W := H.comap eqv.symm
  have hdeg : ∀ w : W, HW.degree w = H.degree (eqv.symm w) := by
    intro w
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun z _ => eqv.symm z) ?_ ?_ ?_
    · intro z hz
      exact (H.mem_neighborFinset _ _).mpr ((HW.mem_neighborFinset w z).mp hz)
    · intro z₁ _ z₂ _ heq
      exact eqv.symm.injective heq
    · intro y hy
      refine ⟨eqv y, ?_, eqv.symm_apply_apply y⟩
      rw [HW.mem_neighborFinset]
      change H.Adj (eqv.symm w) (eqv.symm (eqv y))
      rw [eqv.symm_apply_apply]
      exact (H.mem_neighborFinset _ _).mp hy
  let AW : Finset W := univ.filter (fun w => eqv.symm w ∈ A)
  let BW : Finset W := univ.filter (fun w => eqv.symm w ∈ B)
  have hdisjW : Disjoint AW BW := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    exact Finset.disjoint_left.mp hdisj (mem_filter.mp hwA).2 (mem_filter.mp hwB).2
  have hcovW : ∀ w : W, w ∈ AW ∨ w ∈ BW := by
    intro w
    rcases hcov (eqv.symm w) with hwA | hwB
    · exact Or.inl (mem_filter.mpr ⟨mem_univ w, hwA⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ w, hwB⟩)
  have hbipW : ∀ x y : W, HW.Adj x y → (x ∈ AW ∧ y ∈ BW) ∨ (x ∈ BW ∧ y ∈ AW) := by
    intro x y hxy
    rcases hbip (eqv.symm x) (eqv.symm y) hxy with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
    · exact Or.inl ⟨mem_filter.mpr ⟨mem_univ x, hxA⟩, mem_filter.mpr ⟨mem_univ y, hyB⟩⟩
    · exact Or.inr ⟨mem_filter.mpr ⟨mem_univ x, hxB⟩, mem_filter.mpr ⟨mem_univ y, hyA⟩⟩
  have hAW : ∀ a ∈ AW, HW.degree a ≤ p := fun a ha => by
    rw [hdeg a]; exact hA _ (mem_filter.mp ha).2
  have hBW : ∀ b ∈ BW, HW.degree b ≤ q := fun b hb => by
    rw [hdeg b]; exact hB _ (mem_filter.mp hb).2
  obtain ⟨cW, hcW⟩ := h_target HW AW BW hdisjW hcovW hbipW hAW hBW
  let mapE (e : H.edgeFinset) : HW.edgeFinset :=
    ⟨e.1.map eqv, by
      rcases e with ⟨ev, hev⟩
      induction ev using Sym2.ind with
      | _ x y =>
        rw [mem_edgeFinset]
        change H.Adj (eqv.symm (eqv x)) (eqv.symm (eqv y))
        rw [eqv.symm_apply_apply, eqv.symm_apply_apply]
        exact mem_edgeFinset.mp hev⟩
  refine ⟨fun e => cW (mapE e), fun e₁ e₂ hconf => ?_⟩
  apply hcW (mapE e₁) (mapE e₂)
  rcases hconf with ⟨hne, x, hx, y, hy, hxy⟩
  refine ⟨fun heq => hne (Sym2.map.injective eqv.injective heq),
    eqv x, Sym2.mem_map.mpr ⟨x, hx, rfl⟩, eqv y, Sym2.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
  rcases hxy with rfl | hadj
  · exact Or.inl rfl
  · right
    change H.Adj (eqv.symm (eqv x)) (eqv.symm (eqv y))
    rw [eqv.symm_apply_apply, eqv.symm_apply_apply]
    exact hadj

theorem strong_colorable_of_side_three_and_oreDegree_ge_twelve
    (h_blv : ∀ (q : ℕ) (_hq : 1 ≤ q) {W : Type*} [Fintype W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (A B : Finset W),
      Disjoint A B → (∀ v : W, v ∈ A ∨ v ∈ B) →
      (∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) →
      (∀ a ∈ A, H.degree a ≤ 3) → (∀ b ∈ B, H.degree b ≤ q) →
      ∃ c : H.edgeFinset → Fin (4 * q), IsStrongEdgeColoring H (4 * q) c)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hside : HasSideBoundedBipartition G 3) (h12 : 12 ≤ oreDegree G) :
    ∃ c : G.edgeFinset → Fin ((oreDegree G) ^ 2 / 4),
      IsStrongEdgeColoring G ((oreDegree G) ^ 2 / 4) c := by
  classical
  set θ₀ : ℕ := oreDegree G
  set K : ℕ := θ₀ ^ 2 / 4
  suffices hgen : ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      #H.edgeFinset = m → HasSideBoundedBipartition H 3 → oreDegree H ≤ θ₀ →
      ∃ c : H.edgeFinset → Fin K, IsStrongEdgeColoring H K c from
    hgen #G.edgeFinset G rfl hside (le_refl θ₀)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro H _ hm hsideH horeH
    by_cases hleaf : ∃ x : V, H.degree x = 1
    · obtain ⟨x, hx1⟩ := hleaf
      obtain ⟨b, hxb⟩ := (H.degree_pos_iff_exists_adj x).mp (by omega)
      have hlt : #(conflictFinset H s(x, b)) < K :=
        conflictFinset_card_lt_of_degree_eq_one H hsideH.isBipartite horeH hx1 hxb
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
      have hdegB_sub2 : ∀ b ∈ B, H.degree b ≤ θ₀ - 2 := by
        intro b _
        by_cases hb0 : H.degree b = 0
        · omega
        · obtain ⟨y, hby⟩ := (H.degree_pos_iff_exists_adj b).mp (by omega)
          have hy1 := hby.degree_pos_right
          have hy_ne1 := hleaf y
          have hsum := (degree_add_degree_le_oreDegree H hby).trans horeH
          omega
      by_cases hB_low : ∀ b ∈ B, H.degree b ≤ θ₀ - 3
      · obtain ⟨c₀, hc₀⟩ := bipartite_strong_colorable_ulift H A B hdisj hcov hbip hdegA hB_low
          (h_blv (θ₀ - 3) (by omega))
        have h4q_le_K : 4 * (θ₀ - 3) ≤ K := by
          have hN : 4 * (4 * (θ₀ - 3)) ≤ θ₀ ^ 2 := by
            set d : ℕ := θ₀ - 12
            have hθ_eq : θ₀ = d + 12 := by omega
            rw [hθ_eq]
            simp only [pow_two, Nat.add_mul, Nat.mul_add]
            omega
          dsimp [K]
          omega
        exact hc₀.mono_colors h4q_le_K
      · push Not at hB_low
        obtain ⟨b, hbB, hb_gt⟩ := hB_low
        have hb_le := hdegB_sub2 b hbB
        have hdb : H.degree b = θ₀ - 2 := by omega
        obtain ⟨x, hbx⟩ := (H.degree_pos_iff_exists_adj b).mp (by omega)
        have hxb : H.Adj x b := hbx.symm
        have hxA : x ∈ A := by
          rcases hbip x b hxb with ⟨h, _⟩ | ⟨_, hbA⟩
          · exact h
          · exact False.elim (Finset.disjoint_left.mp hdisj hbA hbB)
        have hx2 : H.degree x = 2 := by
          have hx_pos := hxb.degree_pos_left
          have hx_ne1 := hleaf x
          have hsum := (degree_add_degree_le_oreDegree H hxb).trans horeH
          omega
        have hb_in_Nx : b ∈ H.neighborFinset x := (H.mem_neighborFinset x b).mpr hxb
        have hcard_er1 : #((H.neighborFinset x).erase b) = 1 := by
          rw [card_erase_of_mem hb_in_Nx, card_neighborFinset_eq_degree, hx2]
        obtain ⟨b', hb'_er⟩ := card_eq_one.mp hcard_er1
        have hb'_mem : b' ∈ (H.neighborFinset x).erase b := by simp [hb'_er]
        have hbb' : b ≠ b' := (mem_erase.mp hb'_mem).1.symm
        have hxb' : H.Adj x b' := (H.mem_neighborFinset x b').mp (mem_of_mem_erase hb'_mem)
        have hNx : H.neighborFinset x = {b, b'} := by
          ext w
          simp only [mem_insert, mem_singleton]
          constructor
          · intro hw
            by_cases hwb : w = b
            · exact Or.inl hwb
            · have : w ∈ (H.neighborFinset x).erase b := mem_erase.mpr ⟨hwb, hw⟩
              rw [hb'_er] at this
              exact Or.inr (mem_singleton.mp this)
          · rintro (rfl | rfl)
            · exact hb_in_Nx
            · exact mem_of_mem_erase hb'_mem
        have hb'B : b' ∈ B := by
          rcases hbip x b' hxb' with ⟨_, h⟩ | ⟨hxB, _⟩
          · exact h
          · exact False.elim (Finset.disjoint_left.mp hdisj hxA hxB)
        let H' := H.deleteIncidenceSet x
        have hm' : #H'.edgeFinset < m := by
          rw [← hm]
          refine card_lt_card ⟨edgeFinset_mono (H.deleteIncidenceSet_le x), ?_⟩
          intro hsub
          have hmem : s(x, b) ∈ H'.edgeFinset := hsub (mem_edgeFinset.mpr hxb)
          rw [mem_edgeFinset, H.edgeSet_deleteIncidenceSet x] at hmem
          exact hmem.2 ⟨hxb, Sym2.mem_mk_left x b⟩
        have hsideH' : HasSideBoundedBipartition H' 3 :=
          HasSideBoundedBipartition.mono_graph (H.deleteIncidenceSet_le x)
            ⟨A, B, hdisj, hcov, hbip, hdegA⟩
        obtain ⟨c₀, hc₀⟩ := ih #H'.edgeFinset hm' H' rfl hsideH'
          ((oreDegree_deleteIncidenceSet_le H x).trans horeH)
        have hon₀ : IsStrongOn H H'.edgeFinset K c₀ :=
          IsStrongOn.of_deleteIncidenceSet H x hc₀
        have hf_notMem : s(x, b') ∉ H'.edgeFinset := by
          rw [mem_edgeFinset, H.edgeSet_deleteIncidenceSet x]
          intro h
          exact h.2 ⟨hxb', Sym2.mem_mk_left x b'⟩
        have hf_deg_lt : ∀ [DecidablePred (EdgesConflict H s(x, b'))],
            #(H'.edgeFinset.filter (EdgesConflict H s(x, b'))) < K := by
          intro _
          let Ib : Finset (Sym2 V) := H'.incidenceFinset b
          let Rb : Finset (Sym2 V) := ((H.neighborFinset b').erase x).biUnion
            (fun y => H'.incidenceFinset y)
          have hsub_f : H'.edgeFinset.filter (EdgesConflict H s(x, b')) ⊆ Ib ∪ Rb := by
            intro g hg
            rcases mem_filter.mp hg with ⟨hgH', hg_conf⟩
            have hg_set : g ∈ H'.edgeSet := mem_edgeFinset.mp hgH'
            have hxg_not : x ∉ g := by
              intro hxg
              rw [H.edgeSet_deleteIncidenceSet x] at hg_set
              exact hg_set.2 ⟨hg_set.1, hxg⟩
            rcases (edgesConflict_adj_iff_mem_neighborUnion H hxb' g).mp hg_conf with
              ⟨_, w, hwg, hwu⟩
            rcases mem_union.mp hwu with hwx | hwb'
            · rw [hNx] at hwx
              rcases mem_insert.mp hwx with rfl | hwb'_eq
              · exact mem_union_left _
                  ((H'.mem_incidenceFinset (e := g)).mpr ⟨hg_set, hwg⟩)
              · rw [mem_singleton.mp hwb'_eq] at hwg
                induction g using Sym2.ind with
                | _ u v =>
                  have huv' : H'.Adj u v := hg_set
                  have huv : H.Adj u v := H.deleteIncidenceSet_le x huv'
                  obtain hb'u | hb'v := Sym2.mem_iff.mp hwg
                  · subst hb'u
                    have hvx : v ≠ x := fun h => hxg_not (h ▸ Sym2.mem_mk_right b' v)
                    refine mem_union_right _ (mem_biUnion.mpr ⟨v, ?_, ?_⟩)
                    · exact mem_erase.mpr ⟨hvx, (H.mem_neighborFinset b' v).mpr huv⟩
                    · exact (H'.mem_incidenceFinset (e := s(b', v))).mpr
                        ⟨huv', Sym2.mem_mk_right b' v⟩
                  · subst hb'v
                    have hux : u ≠ x := fun h => hxg_not (h ▸ Sym2.mem_mk_left u b')
                    refine mem_union_right _ (mem_biUnion.mpr ⟨u, ?_, ?_⟩)
                    · exact mem_erase.mpr ⟨hux, (H.mem_neighborFinset b' u).mpr huv.symm⟩
                    · exact (H'.mem_incidenceFinset (e := s(u, b'))).mpr
                        ⟨huv', Sym2.mem_mk_left u b'⟩
            · have hwx_ne : w ≠ x := fun h => hxg_not (h ▸ hwg)
              refine mem_union_right _ (mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨hwx_ne, hwb'⟩, ?_⟩)
              exact (H'.mem_incidenceFinset (e := g)).mpr ⟨hg_set, hwg⟩
          have hIb_card : #Ib ≤ θ₀ - 3 := by
            have hNb_sub : H'.neighborFinset b ⊆ (H.neighborFinset b).erase x := by
              intro y hy
              have hadj' : H'.Adj b y := (H'.mem_neighborFinset b y).mp hy
              rw [H.deleteIncidenceSet_adj] at hadj'
              exact mem_erase.mpr ⟨hadj'.2.2, (H.mem_neighborFinset b y).mpr hadj'.1⟩
            have hxb_Nb : x ∈ H.neighborFinset b := (H.mem_neighborFinset b x).mpr hxb.symm
            have hcard_Nb : #((H.neighborFinset b).erase x) = θ₀ - 3 := by
              rw [card_erase_of_mem hxb_Nb, card_neighborFinset_eq_degree, hdb]
              omega
            calc #Ib = H'.degree b := H'.card_incidenceFinset_eq_degree b
              _ = #(H'.neighborFinset b) := (H'.card_neighborFinset_eq_degree b).symm
              _ ≤ #((H.neighborFinset b).erase x) := card_le_card hNb_sub
              _ = θ₀ - 3 := hcard_Nb
          have hdb'_le := hdegB_sub2 b' hb'B
          have hxb'_Nb' : x ∈ H.neighborFinset b' := (H.mem_neighborFinset b' x).mpr hxb'.symm
          have hRb_card : #Rb ≤ 3 * (θ₀ - 3) ∧ (H.degree b' ≤ θ₀ - 3 → #Rb ≤ 3 * (θ₀ - 4)) ∧
              (H.degree b' = θ₀ - 2 → #Rb ≤ 2 * (θ₀ - 3)) := by
            have hcard_er_b' : #((H.neighborFinset b').erase x) = H.degree b' - 1 := by
              rw [card_erase_of_mem hxb'_Nb', card_neighborFinset_eq_degree]
            have hEach3 : ∀ y ∈ (H.neighborFinset b').erase x, #(H'.incidenceFinset y) ≤ 3 := by
              intro y hy
              have hyb' : H.Adj b' y := (H.mem_neighborFinset b' y).mp (mem_of_mem_erase hy)
              have hyA : y ∈ A := by
                rcases hbip b' y hyb' with ⟨hb'A, _⟩ | ⟨_, h⟩
                · exact False.elim (Finset.disjoint_left.mp hdisj hb'A hb'B)
                · exact h
              rw [H'.card_incidenceFinset_eq_degree]
              exact (H'.degree_le_of_le (H.deleteIncidenceSet_le x)).trans (hdegA y hyA)
            have h3gen : #Rb ≤ (H.degree b' - 1) * 3 := by
              calc #Rb ≤ ∑ y ∈ (H.neighborFinset b').erase x, #(H'.incidenceFinset y) :=
                    card_biUnion_le
                _ ≤ ∑ _y ∈ (H.neighborFinset b').erase x, 3 := Finset.sum_le_sum hEach3
                _ = (H.degree b' - 1) * 3 := by simp [hcard_er_b']
            refine ⟨by omega, fun hle3 => by omega, fun heq2 => ?_⟩
            have hEach2 : ∀ y ∈ (H.neighborFinset b').erase x, #(H'.incidenceFinset y) ≤ 2 := by
              intro y hy
              have hyb' : H.Adj b' y := (H.mem_neighborFinset b' y).mp (mem_of_mem_erase hy)
              have hsum := (degree_add_degree_le_oreDegree H hyb').trans horeH
              rw [H'.card_incidenceFinset_eq_degree]
              have hleH := H'.degree_le_of_le (H.deleteIncidenceSet_le x) (v := y)
              omega
            calc #Rb ≤ ∑ y ∈ (H.neighborFinset b').erase x, #(H'.incidenceFinset y) :=
                  card_biUnion_le
              _ ≤ ∑ _y ∈ (H.neighborFinset b').erase x, 2 := Finset.sum_le_sum hEach2
              _ = (H.degree b' - 1) * 2 := by simp [hcard_er_b']
              _ ≤ 2 * (θ₀ - 3) := by omega
          have htot_le : #Ib + #Rb ≤ 4 * θ₀ - 15 := by
            by_cases hcase : H.degree b' = θ₀ - 2
            · have h2 := hRb_card.2.2 hcase
              omega
            · have h1 := hRb_card.2.1 (by omega)
              omega
          have h4_lt : 4 * θ₀ - 15 < K := by
            have hN : 4 * (4 * θ₀ - 14) ≤ θ₀ ^ 2 := by
              set d : ℕ := θ₀ - 12
              have hθ_eq : θ₀ = d + 12 := by omega
              rw [hθ_eq]
              simp only [pow_two, Nat.add_mul, Nat.mul_add]
              omega
            dsimp [K]
            omega
          exact lt_of_le_of_lt ((card_le_card hsub_f).trans ((card_union_le Ib Rb).trans htot_le))
            h4_lt
        obtain ⟨c₁, hc₁⟩ := hon₀.insertEdge H hf_notMem hf_deg_lt
        have hS₁_sub : insert s(x, b') H'.edgeFinset ⊆ H.edgeFinset := by
          intro g hg
          rcases mem_insert.mp hg with rfl | hg'
          · exact mem_edgeFinset.mpr hxb'
          · exact edgeFinset_mono (H.deleteIncidenceSet_le x) hg'
        have he_notMem : s(x, b) ∉ insert s(x, b') H'.edgeFinset := by
          rw [mem_insert, not_or]
          refine ⟨?_, ?_⟩
          · intro heq
            rcases Sym2.eq_iff.mp heq with ⟨_, hbb'_eq⟩ | ⟨hxb'_eq, _⟩
            · exact hbb' hbb'_eq
            · exact Finset.disjoint_left.mp hdisj hxA (hxb'_eq ▸ hb'B)
          · rw [mem_edgeFinset, H.edgeSet_deleteIncidenceSet x]
            intro h
            exact h.2 ⟨hxb, Sym2.mem_mk_left x b⟩
        have he_lt_K : #(conflictFinset H s(x, b)) < K :=
          conflictFinset_card_lt_of_degree_eq_two_ge_nine H hdisj hbip (by omega) horeH
            hxA hbB hbb' hNx hdb (hdegB_sub2 b' hb'B)
        obtain ⟨c₂, hc₂⟩ := hc₁.insertEdge_of_conflictFinset_lt H hS₁_sub he_notMem he_lt_K
        have heq_set :
            insert s(x, b) (insert s(x, b') H'.edgeFinset) = H.edgeFinset := by
          ext g
          simp only [mem_insert, mem_edgeFinset, H', H.edgeSet_deleteIncidenceSet x,
            Set.mem_sdiff]
          constructor
          · rintro (rfl | rfl | ⟨hg, _⟩)
            · exact hxb
            · exact hxb'
            · exact hg
          · intro hg
            by_cases hgx : g ∈ H.incidenceSet x
            · rcases hgx with ⟨_, hxg⟩
              induction g using Sym2.ind with
              | _ u v =>
                have huv : H.Adj u v := hg
                obtain hxu | hxv := Sym2.mem_iff.mp hxg
                · subst hxu
                  have hv_mem : v ∈ ({b, b'} : Finset V) :=
                    hNx ▸ (H.mem_neighborFinset x v).mpr huv
                  rcases mem_insert.mp hv_mem with rfl | hvb'
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl (by rw [mem_singleton.mp hvb']))
                · subst hxv
                  have hu_mem : u ∈ ({b, b'} : Finset V) :=
                    hNx ▸ (H.mem_neighborFinset x u).mpr huv.symm
                  rcases mem_insert.mp hu_mem with rfl | hub'
                  · exact Or.inl Sym2.eq_swap
                  · exact Or.inr (Or.inl (by rw [mem_singleton.mp hub', Sym2.eq_swap]))
            · exact Or.inr (Or.inr ⟨hg, hgx⟩)
        have hmem_ins2 : ∀ e : H.edgeFinset,
            (e : Sym2 V) ∈ insert s(x, b) (insert s(x, b') H'.edgeFinset) := by
          intro e
          rw [heq_set]
          exact e.2
        refine ⟨fun e => c₂ ⟨e.1, hmem_ins2 e⟩, fun e₁ e₂ hconf => ?_⟩
        exact hc₂ ⟨e₁.1, hmem_ins2 e₁⟩ ⟨e₂.1, hmem_ins2 e₂⟩ hconf

end BipartiteStrongEdge
