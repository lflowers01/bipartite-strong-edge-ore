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
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# `B`-Singular `(3, Δ)` Strong Edge Coloring (`BLV` `4q` & `HYZ` `3q` for `q ≤ 5`)

Proves the Bensmail-Lagoutte-Valicov `(A₁, A₂)`-optimized `4 * q` strong edge coloring (`q ≥ 1`)
and the Huang-Yu-Zhou (`arXiv:1806.07017v1`) `B`-singular `3 * q` strong edge coloring theorem
for `1 ≤ q ≤ 5` on bipartite graphs with left-side maximum degree at most `3`.
-/

public section

open Finset

namespace BipartiteStrongEdge

namespace BSingular3DeltaInternal

/-! ### Section 1: Bipartite Relation Model and Left-Degree-3 Padding -/

/-- Edge set of a finite bipartite relation `R : α → β → Prop`. -/
def bipEdges {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) [DecidableRel R] :
    Finset (α × β) :=
  univ.filter fun p => R p.1 p.2

/-- Right-hand neighborhood of `a : α` under `R`. -/
def bNhds {α β : Type*} [Fintype β] (R : α → β → Prop) [DecidableRel R] (a : α) : Finset β :=
  univ.filter fun b => R a b

/-- Left-hand neighborhood of `b : β` under `R`. -/
def aNhds {α β : Type*} [Fintype α] (R : α → β → Prop) [DecidableRel R] (b : β) : Finset α :=
  univ.filter fun a => R a b

@[simp]
lemma mem_bipEdges {α β : Type*} [Fintype α] [Fintype β] {R : α → β → Prop} [DecidableRel R]
    {p : α × β} : p ∈ bipEdges R ↔ R p.1 p.2 := by
  simp [bipEdges]

@[simp]
lemma mem_bNhds {α β : Type*} [Fintype β] {R : α → β → Prop} [DecidableRel R]
    {a : α} {b : β} : b ∈ bNhds R a ↔ R a b := by
  simp [bNhds]

@[simp]
lemma mem_aNhds {α β : Type*} [Fintype α] {R : α → β → Prop} [DecidableRel R]
    {b : β} {a : α} : a ∈ aNhds R b ↔ R a b := by
  simp [aNhds]

/-- Strong edge conflict on pairs in `bipEdges R`. -/
def BipConflict {α β : Type*} (R : α → β → Prop) (e₁ e₂ : α × β) : Prop :=
  e₁ ≠ e₂ ∧ (R e₁.1 e₂.2 ∨ R e₂.1 e₁.2)

/-- Strong `k`-coloring of `bipEdges R`. -/
def IsBipStrongColoring {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop)
    [DecidableRel R] (k : ℕ) (c : bipEdges R → Fin k) : Prop :=
  ∀ e₁ e₂ : bipEdges R, BipConflict R e₁.1 e₂.1 → c e₁ ≠ c e₂

/-- Reduction from `SimpleGraph V` with bipartition `(A, B)` to `IsBipStrongColoring`. -/
lemma strong_coloring_of_bip_relation
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hdisj : Disjoint A B)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    {k : ℕ} (R0 : A → B → Prop) [DecidableRel R0]
    (hR0 : ∀ (a : A) (b : B), R0 a b ↔ G.Adj a.1 b.1)
    (hc : ∃ c0 : bipEdges R0 → Fin k, IsBipStrongColoring R0 k c0) :
    ∃ c : G.edgeFinset → Fin k, IsStrongEdgeColoring G k c := by
  rcases hc with ⟨c0, hc0⟩
  have hex : ∀ e : G.edgeFinset, ∃ p : bipEdges R0, s(p.1.1.1, p.1.2.1) = e.1 := by
    rintro ⟨e, he⟩
    change ∃ p : bipEdges R0, s(p.1.1.1, p.1.2.1) = e
    rw [SimpleGraph.mem_edgeFinset] at he
    revert he
    refine Sym2.ind (fun u v he => ?_) e
    rw [SimpleGraph.mem_edgeSet] at he
    rcases hbip u v he with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨⟨(⟨u, hu⟩, ⟨v, hv⟩), mem_bipEdges.mpr ((hR0 ⟨u, hu⟩ ⟨v, hv⟩).mpr he)⟩, rfl⟩
    · exact ⟨⟨(⟨v, hv⟩, ⟨u, hu⟩), mem_bipEdges.mpr ((hR0 ⟨v, hv⟩ ⟨u, hu⟩).mpr he.symm)⟩,
        Sym2.eq_swap⟩
  refine ⟨fun e => c0 (hex e).choose, ?_⟩
  intro e₁ e₂ hconf
  set p₁ := (hex e₁).choose
  set p₂ := (hex e₂).choose
  have hp₁ : s(p₁.1.1.1, p₁.1.2.1) = e₁.1 := (hex e₁).choose_spec
  have hp₂ : s(p₂.1.1.1, p₂.1.2.1) = e₂.1 := (hex e₂).choose_spec
  apply hc0 p₁ p₂
  rcases hconf with ⟨hne, u, hu, v, hv, huv⟩
  refine ⟨fun heq => hne (by rw [← hp₁, ← hp₂, heq]), ?_⟩
  rw [← hp₁, Sym2.mem_iff] at hu
  rw [← hp₂, Sym2.mem_iff] at hv
  have hadj₁ : G.Adj p₁.1.1.1 p₁.1.2.1 := (hR0 p₁.1.1 p₁.1.2).mp (mem_bipEdges.mp p₁.2)
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · rcases huv with heq | hadj
    · have ha : p₁.1.1 = p₂.1.1 := Subtype.ext heq
      exact Or.inr ((hR0 p₂.1.1 p₁.1.2).mpr (ha ▸ hadj₁))
    · rcases hbip _ _ hadj with ⟨_, hB⟩ | ⟨hB, _⟩
      · exact False.elim (Finset.disjoint_left.mp hdisj p₂.1.1.2 hB)
      · exact False.elim (Finset.disjoint_left.mp hdisj p₁.1.1.2 hB)
  · rcases huv with heq | hadj
    · exact False.elim (Finset.disjoint_left.mp hdisj p₁.1.1.2 (heq ▸ p₂.1.2.2))
    · exact Or.inl ((hR0 p₁.1.1 p₂.1.2).mpr hadj)
  · rcases huv with heq | hadj
    · exact False.elim (Finset.disjoint_left.mp hdisj p₂.1.1.2 (heq.symm ▸ p₁.1.2.2))
    · exact Or.inr ((hR0 p₂.1.1 p₁.1.2).mpr hadj.symm)
  · rcases huv with heq | hadj
    · have hb : p₁.1.2 = p₂.1.2 := Subtype.ext heq
      exact Or.inl ((hR0 p₁.1.1 p₂.1.2).mpr (hb ▸ hadj₁))
    · rcases hbip _ _ hadj with ⟨hA, _⟩ | ⟨_, hA⟩
      · exact False.elim (Finset.disjoint_left.mp hdisj hA p₁.1.2.2)
      · exact False.elim (Finset.disjoint_left.mp hdisj hA p₂.1.2.2)

lemma card_bNhds_eq_degree_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hdisj : Disjoint A B)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (a : A) : #(bNhds (fun (x : A) (y : B) => G.Adj x.1 y.1) a) = G.degree a.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (bNhds (fun (x : A) (y : B) => G.Adj x.1 y.1) a).map
      ⟨Subtype.val, Subtype.val_injective⟩ = G.neighborFinset a.1 := by
    ext v
    simp only [mem_map, mem_bNhds, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact hb
    · intro hadj
      rcases hbip a.1 v hadj with ⟨_, hv⟩ | ⟨haB, _⟩
      · exact ⟨⟨v, hv⟩, hadj, rfl⟩
      · exact False.elim (Finset.disjoint_left.mp hdisj a.2 haB)
  rw [← heq, card_map]

lemma card_aNhds_eq_degree_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hdisj : Disjoint A B)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (b : B) : #(aNhds (fun (x : A) (y : B) => G.Adj x.1 y.1) b) = G.degree b.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (aNhds (fun (x : A) (y : B) => G.Adj x.1 y.1) b).map
      ⟨Subtype.val, Subtype.val_injective⟩ = G.neighborFinset b.1 := by
    ext u
    simp only [mem_map, mem_aNhds, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha.symm
    · intro hadj
      rcases hbip b.1 u hadj with ⟨hbA, _⟩ | ⟨_, hu⟩
      · exact False.elim (Finset.disjoint_left.mp hdisj hbA b.2)
      · exact ⟨⟨u, hu⟩, hadj.symm, rfl⟩
  rw [← heq, card_map]

/-- Padded right-hand vertex type adding `3 - #(bNhds R0 a)` degree-1 leaves per `a : α`. -/
abbrev PadB {α β : Type*} [Fintype β] (R0 : α → β → Prop) [DecidableRel R0] : Type _ :=
  β ⊕ Σ a : α, Fin (3 - #(bNhds R0 a))

/-- Padded bipartite relation in which every `a : α` has exact degree `3`. -/
def PadR {α β : Type*} [Fintype β] (R0 : α → β → Prop) [DecidableRel R0]
    (a : α) : PadB R0 → Prop
  | .inl b => R0 a b
  | .inr x => a = x.1

instance instDecidableRelPadR {α β : Type*} [DecidableEq α] [Fintype β]
    (R0 : α → β → Prop) [DecidableRel R0] : DecidableRel (PadR R0) :=
  fun a b' => match b' with
  | .inl b => inferInstanceAs (Decidable (R0 a b))
  | .inr x => inferInstanceAs (Decidable (a = x.1))

lemma card_bNhds_padR {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (R0 : α → β → Prop) [DecidableRel R0] (a : α) (ha : #(bNhds R0 a) ≤ 3) :
    #(bNhds (PadR R0) a) = 3 := by
  let eL : β ↪ PadB R0 := ⟨Sum.inl, Sum.inl_injective⟩
  let eR : Fin (3 - #(bNhds R0 a)) ↪ PadB R0 :=
    ⟨fun j => Sum.inr ⟨a, j⟩, fun j₁ j₂ h => by
      injection h with h'
      exact eq_of_heq (Sigma.mk.inj_iff.mp h').2⟩
  have hdisj : Disjoint ((bNhds R0 a).map eL) (univ.map eR) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨b, _, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨j, _, hj⟩
    cases hj
  have heq : bNhds (PadR R0) a = (bNhds R0 a).map eL ∪ univ.map eR := by
    ext x
    cases x with
    | inl b => simp [PadR, eL]
    | inr y =>
      rcases y with ⟨a', j⟩
      simp only [mem_bNhds, PadR, mem_union, mem_map, mem_univ, true_and, eL, eR]
      constructor
      · rintro rfl; exact Or.inr ⟨j, rfl⟩
      · rintro (⟨b, _, hb⟩ | ⟨j₀, hj₀⟩)
        · cases hb
        · injection hj₀ with h'
          exact (Sigma.mk.inj_iff.mp h').1
  rw [heq, card_union_of_disjoint hdisj, card_map, card_map, card_univ, Fintype.card_fin]
  omega

lemma card_aNhds_padR_le {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (R0 : α → β → Prop) [DecidableRel R0] {q : ℕ} (hq : 1 ≤ q)
    (hB : ∀ b : β, #(aNhds R0 b) ≤ q) (b' : PadB R0) :
    #(aNhds (PadR R0) b') ≤ q := by
  cases b' with
  | inl b =>
    have heq : aNhds (PadR R0) (.inl b) = aNhds R0 b := by ext a; simp [PadR]
    rw [heq]; exact hB b
  | inr y =>
    have heq : aNhds (PadR R0) (.inr y) = {y.1} := by ext a; simp [PadR]
    rw [heq, card_singleton]; exact hq

lemma bip_strong_coloring_of_padR {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (R0 : α → β → Prop) [DecidableRel R0] {k : ℕ}
    (hc : ∃ c' : bipEdges (PadR R0) → Fin k, IsBipStrongColoring (PadR R0) k c') :
    ∃ c0 : bipEdges R0 → Fin k, IsBipStrongColoring R0 k c0 := by
  rcases hc with ⟨c', hc'⟩
  let emb : bipEdges R0 → bipEdges (PadR R0) := fun e =>
    ⟨(e.1.1, .inl e.1.2), by simp [PadR, mem_bipEdges.mp e.2]⟩
  refine ⟨fun e => c' (emb e), fun e₁ e₂ hconf => hc' (emb e₁) (emb e₂) ?_⟩
  rcases hconf with ⟨hne, hrel⟩
  refine ⟨fun h => hne ?_, hrel⟩
  have h1 : (emb e₁).1.1 = (emb e₂).1.1 := congrArg Prod.fst h
  have h2 : (emb e₁).1.2 = (emb e₂).1.2 := congrArg Prod.snd h
  exact Prod.ext h1 (Sum.inl.inj h2)

/-- A labeling `φ : bipEdges R → Fin q` is `B`-singular if edges sharing a right endpoint
have distinct colors. -/
def IsBSingular {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) [DecidableRel R]
    (q : ℕ) (φ : bipEdges R → Fin q) : Prop :=
  ∀ e₁ e₂ : bipEdges R, e₁.1.2 = e₂.1.2 → φ e₁ = φ e₂ → e₁ = e₂

lemma exists_isBSingular {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (R : α → β → Prop) [DecidableRel R] {q : ℕ}
    (hB : ∀ b : β, #(aNhds R b) ≤ q) :
    ∃ φ : bipEdges R → Fin q, IsBSingular R q φ := by
  let idxOf : ∀ e : bipEdges R, Fin (Fintype.card (aNhds R e.1.2)) := fun e =>
    (Fintype.equivFin (aNhds R e.1.2)) ⟨e.1.1, mem_aNhds.mpr (mem_bipEdges.mp e.2)⟩
  have hlt : ∀ e : bipEdges R, (idxOf e).1 < q := by
    intro e
    exact lt_of_lt_of_le (idxOf e).2 ((Fintype.card_coe (aNhds R e.1.2)).trans_le (hB e.1.2))
  let φ : bipEdges R → Fin q := fun e => ⟨(idxOf e).1, hlt e⟩
  refine ⟨φ, ?_⟩
  rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ hb hφ
  dsimp at hb
  subst hb
  have hval : (idxOf ⟨(a₁, b₁), h₁⟩).1 = (idxOf ⟨(a₂, b₁), h₂⟩).1 :=
    (congrArg Fin.val hφ : (φ ⟨(a₁, b₁), h₁⟩).1 = (φ ⟨(a₂, b₁), h₂⟩).1)
  have heq := (Fintype.equivFin (aNhds R b₁)).injective (Fin.ext hval)
  have ha : a₁ = a₂ := congrArg Subtype.val heq
  subst ha
  rfl

/-! ### Section 2: Incident Triples, Vertex/Edge Types, and `B`-Singular Swaps -/

/-- Edges of `bipEdges R` incident to left vertex `a : α`. -/
def incEdges {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (R : α → β → Prop) [DecidableRel R] (a : α) : Finset (bipEdges R) :=
  univ.filter fun e => e.1.1 = a

@[simp]
lemma mem_incEdges {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {R : α → β → Prop} [DecidableRel R] {a : α} {e : bipEdges R} :
    e ∈ incEdges R a ↔ e.1.1 = a := by
  simp [incEdges]

lemma card_incEdges {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (R : α → β → Prop) [DecidableRel R] (a : α) :
    #(incEdges R a) = #(bNhds R a) := by
  let emb : {b // b ∈ bNhds R a} ↪ bipEdges R :=
    ⟨fun b => ⟨(a, b.1), mem_bipEdges.mpr (mem_bNhds.mp b.2)⟩,
     fun b₁ b₂ h => Subtype.ext (congrArg (fun e : bipEdges R => e.1.2) h)⟩
  have heq : (bNhds R a).attach.map emb = incEdges R a := by
    ext ⟨⟨a', b'⟩, he⟩
    constructor
    · intro hm
      rcases mem_map.mp hm with ⟨⟨b, _⟩, _, hmk⟩
      exact mem_incEdges.mpr (congrArg (fun x : bipEdges R => x.1.1) hmk).symm
    · intro ha'
      have ha_eq : a' = a := mem_incEdges.mp ha'
      subst ha_eq
      exact mem_map.mpr ⟨⟨b', mem_bNhds.mpr (mem_bipEdges.mp he)⟩, mem_attach _ _, rfl⟩
  rw [← heq, card_map, card_attach]

lemma incEdges_eq_triple_of_mem {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R]
    {a : α} (ha : #(bNhds R a) = 3) {e : bipEdges R} (he : e ∈ incEdges R a) :
    ∃ e₁ e₂ : bipEdges R, e ≠ e₁ ∧ e ≠ e₂ ∧ e₁ ≠ e₂ ∧ incEdges R a = {e, e₁, e₂} := by
  have hc3 : #(incEdges R a) = 3 := (card_incEdges R a).trans ha
  have hc2 : #((incEdges R a).erase e) = 2 := by rw [card_erase_of_mem he, hc3]
  rcases Finset.card_eq_two.mp hc2 with ⟨e₁, e₂, h12, her⟩
  have he1 : e₁ ≠ e := (mem_erase.mp (her ▸ mem_insert_self e₁ {e₂})).1
  have he2 : e₂ ≠ e := (mem_erase.mp (her ▸ mem_insert_of_mem (mem_singleton_self e₂))).1
  refine ⟨e₁, e₂, he1.symm, he2.symm, h12, ?_⟩
  rw [← insert_erase he, her]

/-- Swap colors of two edges sharing a right endpoint `b : β`. -/
def swapAtB {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (φ : bipEdges R → Fin q) (e₁ e₂ : bipEdges R) : bipEdges R → Fin q :=
  fun e => φ (Equiv.swap e₁ e₂ e)

lemma isBSingular_swapAtB {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    {e₁ e₂ : bipEdges R} (hb : e₁.1.2 = e₂.1.2) :
    IsBSingular R q (swapAtB φ e₁ e₂) := by
  have hsnd : ∀ e : bipEdges R, (Equiv.swap e₁ e₂ e).1.2 = e.1.2 := by
    intro e
    by_cases h1 : e = e₁
    · subst h1; simp [hb.symm]
    · by_cases h2 : e = e₂
      · subst h2; simp [hb]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  intro x y hxy hc
  exact (Equiv.swap e₁ e₂).injective (hφ _ _ (by rw [hsnd, hsnd, hxy]) hc)

lemma image_incEdges_swapAtB_of_ne {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (φ : bipEdges R → Fin q) {e₁ e₂ : bipEdges R} {a : α}
    (h1 : a ≠ e₁.1.1) (h2 : a ≠ e₂.1.1) :
    (incEdges R a).image (swapAtB φ e₁ e₂) = (incEdges R a).image φ := by
  ext c
  simp only [mem_image]
  refine exists_congr fun e => and_congr_right fun he => ?_
  have ha : e.1.1 = a := mem_incEdges.mp he
  have ne1 : e ≠ e₁ := fun h => h1 (ha.symm.trans (congrArg (fun x : bipEdges R => x.1.1) h))
  have ne2 : e ≠ e₂ := fun h => h2 (ha.symm.trans (congrArg (fun x : bipEdges R => x.1.1) h))
  simp [swapAtB, Equiv.swap_apply_of_ne_of_ne ne1 ne2]

lemma image_triple {γ δ : Type*} [DecidableEq γ] [DecidableEq δ] (f : γ → δ) (x y z : γ) :
    ({x, y, z} : Finset γ).image f = {f x, f y, f z} := by
  simp

lemma card_triple_eq_one {γ : Type*} [DecidableEq γ] (x y z : γ) :
    #({x, y, z} : Finset γ) = 1 ↔ y = x ∧ z = x := by
  by_cases hyx : y = x <;> by_cases hzx : z = x <;> by_cases hyz : y = z <;>
    simp [hyx, hzx, hyz, Ne.symm]

lemma card_triple_eq_two {γ : Type*} [DecidableEq γ] (x y z : γ) :
    #({x, y, z} : Finset γ) = 2 ↔
      (y = x ∧ z ≠ x) ∨ (y ≠ x ∧ z = x) ∨ (y ≠ x ∧ z ≠ x ∧ y = z) := by
  by_cases hyx : y = x <;> by_cases hzx : z = x <;> by_cases hyz : y = z <;>
    simp [hyx, hzx, hyz, Ne.symm]

/-- Incident edges of `a : α` colored `i` under `φ`. -/
def incIn {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {q : ℕ}
    (R : α → β → Prop) [DecidableRel R] (φ : bipEdges R → Fin q) (i : Fin q) (a : α) :
    Finset (bipEdges R) :=
  (incEdges R a).filter fun e => φ e = i

/-- Type-1 left vertices (all 3 incident edges in the same bucket). -/
def type1Verts {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {q : ℕ}
    (R : α → β → Prop) [DecidableRel R] (φ : bipEdges R → Fin q) : Finset α :=
  univ.filter fun a => #((incEdges R a).image φ) = 1

/-- Type-2 left vertices (incident edges span 2 buckets: 2 paired + 1 lonely). -/
def type2Verts {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {q : ℕ}
    (R : α → β → Prop) [DecidableRel R] (φ : bipEdges R → Fin q) : Finset α :=
  univ.filter fun a => #((incEdges R a).image φ) = 2

@[simp]
lemma mem_type1Verts {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {q : ℕ}
    {R : α → β → Prop} [DecidableRel R] {φ : bipEdges R → Fin q} {a : α} :
    a ∈ type1Verts R φ ↔ #((incEdges R a).image φ) = 1 := by
  simp [type1Verts]

@[simp]
lemma mem_type2Verts {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {q : ℕ}
    {R : α → β → Prop} [DecidableRel R] {φ : bipEdges R → Fin q} {a : α} :
    a ∈ type2Verts R φ ↔ #((incEdges R a).image φ) = 2 := by
  simp [type2Verts]

/-- Lexicographic `(#A₁(φ), #A₂(φ))` potential encoded in `ℕ`. -/
def score2 {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {q : ℕ}
    (R : α → β → Prop) [DecidableRel R] (φ : bipEdges R → Fin q) : ℕ :=
  (Fintype.card α + 1) * #(type1Verts R φ) + #(type2Verts R φ)

lemma score2_lt_of_type1_lt {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {q : ℕ}
    {R : α → β → Prop} [DecidableRel R] {φ ψ : bipEdges R → Fin q}
    (h1 : #(type1Verts R φ) < #(type1Verts R ψ)) : score2 R φ < score2 R ψ := by
  have h2 : #(type2Verts R φ) ≤ Fintype.card α := (card_filter_le _ _).trans (by simp)
  have hmul : (Fintype.card α + 1) * (#(type1Verts R φ) + 1) ≤
      (Fintype.card α + 1) * #(type1Verts R ψ) := Nat.mul_le_mul_left _ h1
  rw [Nat.mul_add, Nat.mul_one] at hmul
  unfold score2
  omega

lemma score2_lt_of_type1_eq_of_type2_lt {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {q : ℕ} {R : α → β → Prop} [DecidableRel R] {φ ψ : bipEdges R → Fin q}
    (h1 : #(type1Verts R φ) = #(type1Verts R ψ))
    (h2 : #(type2Verts R φ) < #(type2Verts R ψ)) : score2 R φ < score2 R ψ := by
  unfold score2; rw [h1]; omega

/-- HYZ Lemma 2.1 + Paired-Star Exclusion: if `e = (a, b)` has `φ e = i` and `a` is not Type 1,
and `f = (u, b)` has `u ≠ a`, then `u` cannot be paired in `i`; and if `a` has only `e` in `i`,
then any `g ∈ incEdges R u` with `φ g = i` forces `u` to be Type 2 with single `i`-edge `g`. -/
lemma one_swap_exclusion {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ)
    {e f : bipEdges R} (hb : e.1.2 = f.1.2) (hau : e.1.1 ≠ f.1.1)
    (ha_not1 : e.1.1 ∉ type1Verts R φ)
    {g : bipEdges R} (hg : g ∈ incEdges R f.1.1) (hgi : φ g = φ e) :
    (#((incEdges R f.1.1).image φ) = 2 ∧ ∀ h ∈ incEdges R f.1.1, φ h = φ e → h = g) ∨
      (∃ e' ∈ incEdges R e.1.1, e' ≠ e ∧ φ e' = φ e) := by
  by_contra! hbad
  rcases hbad with ⟨hu_bad, ha_single⟩
  have hef : e ≠ f := fun h => hau (congrArg (fun x : bipEdges R => x.1.1) h)
  have hfi : φ f ≠ φ e := fun h => hef (hφ f e hb.symm h).symm
  have hfg : f ≠ g := fun h => hfi (h ▸ hgi)
  rcases incEdges_eq_triple_of_mem (hA3 f.1.1) (mem_incEdges.mpr rfl : f ∈ incEdges R f.1.1)
    with ⟨u₁, u₂, hfu1, hfu2, hu12, hinc_u⟩
  have hg_mem : g = u₁ ∨ g = u₂ := by
    have hmem := hg; rw [hinc_u] at hmem; simpa [hfg.symm] using hmem
  wlog hgu1 : g = u₁ generalizing u₁ u₂
  · refine this u₂ u₁ hfu2 hfu1 hu12.symm ?_ hg_mem.symm (hg_mem.resolve_left hgu1)
    rw [hinc_u]; ext x; simp [or_comm]
  subst hgu1
  have hu_not1 : f.1.1 ∉ type1Verts R φ := by
    rw [mem_type1Verts, hinc_u, image_triple, card_triple_eq_one]
    rintro ⟨hgi_eq, _⟩
    exact hfi (hgi_eq.symm.trans hgi)
  let ψ := swapAtB φ e f
  have hψ : IsBSingular R q ψ := isBSingular_swapAtB hφ hb
  have hψ_f : ψ f = φ e := by simp [ψ, swapAtB, Equiv.swap_apply_right]
  have hge : g ≠ e := fun h =>
    hau ((congrArg (fun x : bipEdges R => x.1.1) h).symm.trans (mem_incEdges.mp hg))
  have hψ_g : ψ g = φ e := by
    change φ (Equiv.swap e f g) = φ e
    rw [Equiv.swap_apply_of_ne_of_ne hge hfg.symm, hgi]
  have hu2_u : u₂.1.1 = f.1.1 := mem_incEdges.mp (hinc_u ▸ by simp)
  have hu2e : u₂ ≠ e := fun h =>
    hau ((congrArg (fun x : bipEdges R => x.1.1) h).symm.trans hu2_u)
  have hψ_u2 : ψ u₂ = φ u₂ := by
    change φ (Equiv.swap e f u₂) = φ u₂
    rw [Equiv.swap_apply_of_ne_of_ne hu2e hfu2.symm]
  by_cases hu2i : φ u₂ = φ e
  · have hu_in1 : f.1.1 ∈ type1Verts R ψ := by
      rw [mem_type1Verts, hinc_u, image_triple, hψ_f, hψ_g, hψ_u2, hu2i, card_triple_eq_one]
      exact ⟨rfl, rfl⟩
    have hsub : insert f.1.1 (type1Verts R φ) ⊆ type1Verts R ψ := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw1
      · exact hu_in1
      · have hwe : w ≠ e.1.1 := fun h => ha_not1 (h ▸ hw1)
        have hwf : w ≠ f.1.1 := fun h => hu_not1 (h ▸ hw1)
        rw [mem_type1Verts] at hw1 ⊢
        rwa [image_incEdges_swapAtB_of_ne φ hwe hwf]
    have hlt1 : #(type1Verts R φ) < #(type1Verts R ψ) := by
      calc #(type1Verts R φ) < #(insert f.1.1 (type1Verts R φ)) := by
            rw [card_insert_of_notMem hu_not1]; omega
        _ ≤ #(type1Verts R ψ) := card_le_card hsub
    exact Nat.not_lt.mpr (hmax ψ hψ) (score2_lt_of_type1_lt hlt1)
  · by_cases hu2f : φ u₂ = φ f
    · have hu_c2 : #((incEdges R f.1.1).image φ) = 2 := by
        rw [hinc_u, image_triple, card_triple_eq_two]
        exact Or.inr (Or.inl ⟨hgi.trans_ne hfi.symm, hu2f⟩)
      rcases hu_bad hu_c2 with ⟨h, hh, hhi, hhg⟩
      rw [hinc_u] at hh
      rcases mem_insert.mp hh with rfl | hh
      · exact hfi hhi
      · rcases mem_insert.mp hh with rfl | hh
        · exact hhg rfl
        · exact hu2i ((mem_singleton.mp hh) ▸ hhi)
    · rcases incEdges_eq_triple_of_mem (hA3 e.1.1) (mem_incEdges.mpr rfl : e ∈ incEdges R e.1.1)
        with ⟨a₁, a₂, hea1, hea2, ha12, hinc_a⟩
      have ha1_i : φ a₁ ≠ φ e := ha_single a₁ (hinc_a ▸ by simp) hea1.symm
      have ha2_i : φ a₂ ≠ φ e := ha_single a₂ (hinc_a ▸ by simp) hea2.symm
      have hψ_e : ψ e = φ f := by simp [ψ, swapAtB, Equiv.swap_apply_left]
      have ha1_a : a₁.1.1 = e.1.1 := mem_incEdges.mp (hinc_a ▸ by simp)
      have ha1f : a₁ ≠ f := fun h =>
        hau (ha1_a.symm.trans (congrArg (fun x : bipEdges R => x.1.1) h))
      have hψ_a1 : ψ a₁ = φ a₁ := by
        change φ (Equiv.swap e f a₁) = φ a₁
        rw [Equiv.swap_apply_of_ne_of_ne hea1.symm ha1f]
      have ha2_a : a₂.1.1 = e.1.1 := mem_incEdges.mp (hinc_a ▸ by simp)
      have ha2f : a₂ ≠ f := fun h =>
        hau (ha2_a.symm.trans (congrArg (fun x : bipEdges R => x.1.1) h))
      have hψ_a2 : ψ a₂ = φ a₂ := by
        change φ (Equiv.swap e f a₂) = φ a₂
        rw [Equiv.swap_apply_of_ne_of_ne hea2.symm ha2f]
      have hsub1 : type1Verts R φ ⊆ type1Verts R ψ := by
        intro w hw1
        have hwe : w ≠ e.1.1 := fun h => ha_not1 (h ▸ hw1)
        have hwf : w ≠ f.1.1 := fun h => hu_not1 (h ▸ hw1)
        rw [mem_type1Verts] at hw1 ⊢
        rwa [image_incEdges_swapAtB_of_ne φ hwe hwf]
      rcases Nat.eq_or_lt_of_le (card_le_card hsub1) with heq1 | hlt1
      · have hu_not2 : f.1.1 ∉ type2Verts R φ := by
          rw [mem_type2Verts, hinc_u, image_triple, card_triple_eq_two]
          rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, _, h3⟩)
          · exact hfi (h1.symm.trans hgi)
          · exact hu2f h2
          · exact hu2i (h3.symm.trans hgi)
        have hu_in2 : f.1.1 ∈ type2Verts R ψ := by
          rw [mem_type2Verts, hinc_u, image_triple, hψ_f, hψ_g, hψ_u2, card_triple_eq_two]
          exact Or.inl ⟨rfl, hu2i⟩
        have hsub2 : insert f.1.1 (type2Verts R φ) ⊆ type2Verts R ψ := by
          intro w hw
          rcases mem_insert.mp hw with rfl | hw2
          · exact hu_in2
          · by_cases hwe : w = e.1.1
            · subst hwe
              have ha12_col : φ a₁ = φ a₂ := by
                rw [mem_type2Verts, hinc_a, image_triple, card_triple_eq_two] at hw2
                rcases hw2 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, _, h3⟩
                · exact False.elim (ha1_i h1)
                · exact False.elim (ha2_i h2)
                · exact h3
              by_cases hfa1 : φ f = φ a₁
              · exfalso
                have ha_in1 : e.1.1 ∈ type1Verts R ψ := by
                  rw [mem_type1Verts, hinc_a, image_triple, hψ_e, hψ_a1, hψ_a2, card_triple_eq_one]
                  exact ⟨hfa1.symm, ha12_col.symm.trans hfa1.symm⟩
                have hss : type1Verts R φ ⊂ type1Verts R ψ :=
                  ⟨hsub1, fun h => ha_not1 (h ha_in1)⟩
                exact absurd (card_lt_card hss) (by omega)
              · rw [mem_type2Verts, hinc_a, image_triple, hψ_e, hψ_a1, hψ_a2, card_triple_eq_two]
                exact Or.inr (Or.inr ⟨Ne.symm hfa1,
                  fun h2 => hfa1 (ha12_col.trans h2).symm, ha12_col⟩)
            · have hwf : w ≠ f.1.1 := fun h => hu_not2 (h ▸ hw2)
              rw [mem_type2Verts] at hw2 ⊢
              rwa [image_incEdges_swapAtB_of_ne φ hwe hwf]
        have hlt2 : #(type2Verts R φ) < #(type2Verts R ψ) := by
          calc #(type2Verts R φ) < #(insert f.1.1 (type2Verts R φ)) := by
                rw [card_insert_of_notMem hu_not2]; omega
            _ ≤ #(type2Verts R ψ) := card_le_card hsub2
        exact Nat.not_lt.mpr (hmax ψ hψ) (score2_lt_of_type1_eq_of_type2_lt heq1 hlt2)
      · exact Nat.not_lt.mpr (hmax ψ hψ) (score2_lt_of_type1_lt hlt1)

lemma ne_of_snd_ne {α β : Type*} [Fintype α] [Fintype β] {R : α → β → Prop} [DecidableRel R]
    {x y : bipEdges R} (h : x.1.2 ≠ y.1.2) : x ≠ y :=
  fun heq => h (congrArg (fun z : bipEdges R => z.1.2) heq)

/-- General 2-Swap Lemma (HYZ Lemmas 2.2 & 2.5): if `a` has `{e₀, e₁, e₂}` with `φ e₀ = i` and
`φ e₁ ≠ i, φ e₂ ≠ i`, and `f₁, f₂` are `i`-edges at `e₁.1.2, e₂.1.2`, then at least one of
`f₁.1.1, f₂.1.1` is a Type-1 vertex. -/
lemma two_swap_exclusion {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ)
    {a : α} {e₀ e₁ e₂ f₁ f₂ : bipEdges R} {i : Fin q}
    (hinc_a : incEdges R a = {e₀, e₁, e₂})
    (he01 : e₀ ≠ e₁) (he02 : e₀ ≠ e₂) (he12 : e₁ ≠ e₂)
    (hc0 : φ e₀ = i) (hc1 : φ e₁ ≠ i)
    (hb1 : f₁.1.2 = e₁.1.2) (hb2 : f₂.1.2 = e₂.1.2)
    (hf1i : φ f₁ = i) (hf2i : φ f₂ = i) :
    f₁.1.1 ∈ type1Verts R φ ∨ f₂.1.1 ∈ type1Verts R φ := by
  by_contra! hnot
  rcases hnot with ⟨hf1_not1, hf2_not1⟩
  have ha0 : e₀.1.1 = a := mem_incEdges.mp (hinc_a ▸ by simp)
  have ha1 : e₁.1.1 = a := mem_incEdges.mp (hinc_a ▸ by simp)
  have ha2 : e₂.1.1 = a := mem_incEdges.mp (hinc_a ▸ by simp)
  have hb01 : e₀.1.2 ≠ e₁.1.2 := fun h => he01 (Subtype.ext (Prod.ext (ha0.trans ha1.symm) h))
  have hb02 : e₀.1.2 ≠ e₂.1.2 := fun h => he02 (Subtype.ext (Prod.ext (ha0.trans ha2.symm) h))
  have hb12 : e₁.1.2 ≠ e₂.1.2 := fun h => he12 (Subtype.ext (Prod.ext (ha1.trans ha2.symm) h))
  have ha_not1 : a ∉ type1Verts R φ := by
    rw [mem_type1Verts, hinc_a, image_triple, card_triple_eq_one]
    rintro ⟨h, _⟩; exact hc1 (h.trans hc0)
  let ψ₁ := swapAtB φ e₁ f₁
  let ψ := swapAtB ψ₁ e₂ f₂
  have hψ : IsBSingular R q ψ := isBSingular_swapAtB (isBSingular_swapAtB hφ hb1.symm) hb2.symm
  have hψ0 : ψ e₀ = i := by
    change φ (Equiv.swap e₁ f₁ (Equiv.swap e₂ f₂ e₀)) = i
    rw [Equiv.swap_apply_of_ne_of_ne he02 (ne_of_snd_ne (hb02.trans_eq hb2.symm)),
      Equiv.swap_apply_of_ne_of_ne he01 (ne_of_snd_ne (hb01.trans_eq hb1.symm)), hc0]
  have hψ1 : ψ e₁ = i := by
    change φ (Equiv.swap e₁ f₁ (Equiv.swap e₂ f₂ e₁)) = i
    rw [Equiv.swap_apply_of_ne_of_ne he12 (ne_of_snd_ne (hb12.trans_eq hb2.symm)),
      Equiv.swap_apply_left, hf1i]
  have hψ2 : ψ e₂ = i := by
    change φ (Equiv.swap e₁ f₁ (Equiv.swap e₂ f₂ e₂)) = i
    rw [Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (ne_of_snd_ne (hb2.trans_ne hb12.symm))
        (ne_of_snd_ne (hb2.trans_ne (hb1.trans_ne hb12).symm)), hf2i]
  have ha_in1 : a ∈ type1Verts R ψ := by
    rw [mem_type1Verts, hinc_a, image_triple, hψ0, hψ1, hψ2, card_triple_eq_one]
    exact ⟨rfl, rfl⟩
  have hsub : insert a (type1Verts R φ) ⊆ type1Verts R ψ := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw1
    · exact ha_in1
    · have hwa : w ≠ a := fun h => ha_not1 (h ▸ hw1)
      have hwf1 : w ≠ f₁.1.1 := fun h => hf1_not1 (h ▸ hw1)
      have hwf2 : w ≠ f₂.1.1 := fun h => hf2_not1 (h ▸ hw1)
      rw [mem_type1Verts] at hw1 ⊢
      rwa [image_incEdges_swapAtB_of_ne ψ₁ (ha2.symm ▸ hwa) hwf2,
        image_incEdges_swapAtB_of_ne φ (ha1.symm ▸ hwa) hwf1]
  have hlt1 : #(type1Verts R φ) < #(type1Verts R ψ) := by
    calc #(type1Verts R φ) < #(insert a (type1Verts R φ)) := by
          rw [card_insert_of_notMem ha_not1]; omega
      _ ≤ #(type1Verts R ψ) := card_le_card hsub
  exact Nat.not_lt.mpr (hmax ψ hψ) (score2_lt_of_type1_lt hlt1)

/-! ### Section 3: Functional `lonelyA` Structure (`H_i`) -/

/-- Left vertices whose incident edges in `R` are Type 2 with a single edge in bucket `i`. -/
def lonelyA {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {q : ℕ}
    (R : α → β → Prop) [DecidableRel R] (φ : bipEdges R → Fin q) (i : Fin q) : Finset α :=
  univ.filter fun a => a ∈ type2Verts R φ ∧ #(incIn R φ i a) = 1

/-- The sole `i`-colored incident edge of `a : lonelyA R φ i`. -/
noncomputable def lonelyEdge {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {q : ℕ}
    {R : α → β → Prop} [DecidableRel R] {φ : bipEdges R → Fin q} {i : Fin q}
    (a : lonelyA R φ i) : bipEdges R :=
  (Finset.card_eq_one.mp ((mem_filter.mp a.2).2.2)).choose

lemma incIn_eq_singleton_lonelyEdge {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {q : ℕ} {R : α → β → Prop} [DecidableRel R] {φ : bipEdges R → Fin q} {i : Fin q}
    (a : lonelyA R φ i) : incIn R φ i a.1 = {lonelyEdge a} :=
  (Finset.card_eq_one.mp ((mem_filter.mp a.2).2.2)).choose_spec

lemma lonelyEdge_fst {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {q : ℕ}
    {R : α → β → Prop} [DecidableRel R] {φ : bipEdges R → Fin q} {i : Fin q}
    (a : lonelyA R φ i) : (lonelyEdge a).1.1 = a.1 := by
  have hm : lonelyEdge a ∈ incIn R φ i a.1 := by
    rw [incIn_eq_singleton_lonelyEdge a]; exact mem_singleton_self _
  exact mem_incEdges.mp (mem_filter.mp hm).1

lemma lonelyEdge_color {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {q : ℕ}
    {R : α → β → Prop} [DecidableRel R] {φ : bipEdges R → Fin q} {i : Fin q}
    (a : lonelyA R φ i) : φ (lonelyEdge a) = i := by
  have hm : lonelyEdge a ∈ incIn R φ i a.1 := by
    rw [incIn_eq_singleton_lonelyEdge a]; exact mem_singleton_self _
  exact (mem_filter.mp hm).2

lemma lonelyEdge_eq_of_mem_incEdges {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {q : ℕ} {R : α → β → Prop} [DecidableRel R] {φ : bipEdges R → Fin q} {i : Fin q}
    (a : lonelyA R φ i) {e : bipEdges R} (he : e ∈ incEdges R a.1) (hc : φ e = i) :
    e = lonelyEdge a := by
  have hm : e ∈ incIn R φ i a.1 := mem_filter.mpr ⟨he, hc⟩
  rw [incIn_eq_singleton_lonelyEdge a] at hm
  exact mem_singleton.mp hm

lemma lonelyEdge_snd_injective {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {q : ℕ}
    {R : α → β → Prop} [DecidableRel R] {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    {i : Fin q} {a₁ a₂ : lonelyA R φ i}
    (hb : (lonelyEdge a₁).1.2 = (lonelyEdge a₂).1.2) : a₁ = a₂ := by
  have he : lonelyEdge a₁ = lonelyEdge a₂ :=
    hφ _ _ hb ((lonelyEdge_color a₁).trans (lonelyEdge_color a₂).symm)
  exact Subtype.ext ((lonelyEdge_fst a₁).symm.trans
    ((congrArg (fun x : bipEdges R => x.1.1) he).trans (lonelyEdge_fst a₂)))

lemma lonelyA_parent_unique {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ)
    {i : Fin q} (a p₁ p₂ : lonelyA R φ i)
    (hne1 : p₁ ≠ a) (hr1 : R a.1 (lonelyEdge p₁).1.2)
    (hne2 : p₂ ≠ a) (hr2 : R a.1 (lonelyEdge p₂).1.2) : p₁ = p₂ := by
  by_contra hp12
  let e₀ := lonelyEdge a
  let e₁ : bipEdges R := ⟨(a.1, (lonelyEdge p₁).1.2), mem_bipEdges.mpr hr1⟩
  let e₂ : bipEdges R := ⟨(a.1, (lonelyEdge p₂).1.2), mem_bipEdges.mpr hr2⟩
  have he01 : e₀ ≠ e₁ := fun h =>
    hne1 (lonelyEdge_snd_injective hφ (congrArg (fun x : bipEdges R => x.1.2) h).symm)
  have he02 : e₀ ≠ e₂ := fun h =>
    hne2 (lonelyEdge_snd_injective hφ (congrArg (fun x : bipEdges R => x.1.2) h).symm)
  have he12 : e₁ ≠ e₂ := fun h => by
    have hb12 : e₁.1.2 = e₂.1.2 := congrArg (fun x : bipEdges R => x.1.2) h
    exact hp12 (lonelyEdge_snd_injective hφ hb12)
  have hsub : ({e₀, e₁, e₂} : Finset (bipEdges R)) ⊆ incEdges R a.1 := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_incEdges.mpr (lonelyEdge_fst a)
    · rcases mem_insert.mp hx with rfl | hx
      · exact mem_incEdges.mpr rfl
      · rw [mem_singleton.mp hx]; exact mem_incEdges.mpr rfl
  have hcard3 : #({e₀, e₁, e₂} : Finset (bipEdges R)) = #(incEdges R a.1) := by
    rw [card_incEdges, hA3 a.1]
    simp [he01, he02, he12]
  have hinc_a : incEdges R a.1 = {e₀, e₁, e₂} := (eq_of_subset_of_card_le hsub hcard3.ge).symm
  have hc1 : φ e₁ ≠ i := fun h =>
    he01.symm (lonelyEdge_eq_of_mem_incEdges a (mem_incEdges.mpr rfl) h)
  rcases two_swap_exclusion (f₁ := lonelyEdge p₁) (f₂ := lonelyEdge p₂) hφ hmax hinc_a
      he01 he02 he12 (lonelyEdge_color a) hc1 rfl rfl
      (lonelyEdge_color p₁) (lonelyEdge_color p₂) with h1 | h2
  · rw [lonelyEdge_fst p₁, mem_type1Verts] at h1
    have ht2 : #((incEdges R p₁.1).image φ) = 2 := mem_type2Verts.mp (mem_filter.mp p₁.2).2.1
    omega
  · rw [lonelyEdge_fst p₂, mem_type1Verts] at h2
    have ht2 : #((incEdges R p₂.1).image φ) = 2 := mem_type2Verts.mp (mem_filter.mp p₂.2).2.1
    omega

/-- Partial parent map on `lonelyA R φ i`: `parentA a = some p` iff `p ≠ a` and
`R a (lonelyB p)`. -/
noncomputable def parentA {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {q : ℕ}
    (R : α → β → Prop) [DecidableRel R] (φ : bipEdges R → Fin q) (i : Fin q)
    (a : lonelyA R φ i) : Option (lonelyA R φ i) :=
  if h : ∃ p : lonelyA R φ i, p ≠ a ∧ R a.1 (lonelyEdge p).1.2 then some h.choose else none

lemma parentA_ne_self {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {q : ℕ}
    {R : α → β → Prop} [DecidableRel R] {φ : bipEdges R → Fin q} {i : Fin q}
    (a : lonelyA R φ i) : parentA R φ i a ≠ some a := by
  unfold parentA
  split_ifs with h
  · exact fun heq => h.choose_spec.1 (Option.some.inj heq)
  · simp

lemma parentA_eq_some_iff {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ)
    {i : Fin q} {a p : lonelyA R φ i} :
    parentA R φ i a = some p ↔ p ≠ a ∧ R a.1 (lonelyEdge p).1.2 := by
  unfold parentA
  split_ifs with h
  · constructor
    · intro heq; exact Option.some.inj heq ▸ h.choose_spec
    · rintro ⟨hne, hr⟩
      exact congrArg some (lonelyA_parent_unique hA3 hφ hmax a h.choose p
        h.choose_spec.1 h.choose_spec.2 hne hr)
  · constructor
    · intro hnone; cases hnone
    · intro hp; exact False.elim (h ⟨p, hp⟩)

lemma bipConflict_lonelyEdge_iff {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ)
    {i : Fin q} {a p : lonelyA R φ i} :
    BipConflict R (lonelyEdge a).1 (lonelyEdge p).1 ↔
      parentA R φ i a = some p ∨ parentA R φ i p = some a := by
  rw [parentA_eq_some_iff hA3 hφ hmax, parentA_eq_some_iff hA3 hφ hmax]
  unfold BipConflict
  rw [lonelyEdge_fst a, lonelyEdge_fst p]
  constructor
  · rintro ⟨hne, hr | hr⟩
    · have hpa : p ≠ a := fun h => hne (h ▸ rfl)
      exact Or.inl ⟨hpa, hr⟩
    · have hap : a ≠ p := fun h => hne (h ▸ rfl)
      exact Or.inr ⟨hap, hr⟩
  · rintro (⟨hpa, hr⟩ | ⟨hap, hr⟩)
    · refine ⟨fun h => hpa (Subtype.ext ?_), Or.inl hr⟩
      exact ((lonelyEdge_fst p).symm.trans (congrArg Prod.fst h.symm)).trans (lonelyEdge_fst a)
    · refine ⟨fun h => hap (Subtype.ext ?_), Or.inr hr⟩
      exact ((lonelyEdge_fst a).symm.trans (congrArg Prod.fst h)).trans (lonelyEdge_fst p)

/-! ### Section 4: Bucket Conflict Bounds and Greedy Extension -/

/-- For any `i`-edge `e = (a, b₀)`, at most `2` other `i`-edges `g` satisfy `R a g.1.2`. -/
lemma card_b_other_conflicts_le_two {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    {i : Fin q} (e : bipEdges R) (he : φ e = i) :
    #(univ.filter fun g : bipEdges R => φ g = i ∧ g ≠ e ∧ R e.1.1 g.1.2) ≤ 2 := by
  set S := univ.filter fun g : bipEdges R => φ g = i ∧ g ≠ e ∧ R e.1.1 g.1.2
  have hinj : Set.InjOn (fun g : bipEdges R => g.1.2) ↑S := by
    intro g₁ hg₁ g₂ hg₂ hb
    have h1 : φ g₁ = i := (mem_filter.mp hg₁).2.1
    have h2 : φ g₂ = i := (mem_filter.mp hg₂).2.1
    exact hφ g₁ g₂ hb (h1.trans h2.symm)
  have hsub : S.image (fun g : bipEdges R => g.1.2) ⊆ (bNhds R e.1.1).erase e.1.2 := by
    intro b hb
    rcases mem_image.mp hb with ⟨g, hg, rfl⟩
    rcases (mem_filter.mp hg).2 with ⟨hgi, hge, hrag⟩
    refine mem_erase.mpr ⟨fun hbeq => hge (hφ g e hbeq (hgi.trans he.symm)), mem_bNhds.mpr hrag⟩
  have he_mem : e.1.2 ∈ bNhds R e.1.1 := mem_bNhds.mpr (mem_bipEdges.mp e.2)
  rw [← card_image_of_injOn hinj]
  calc #(S.image fun g : bipEdges R => g.1.2)
      ≤ #((bNhds R e.1.1).erase e.1.2) := card_le_card hsub
    _ = 2 := by rw [card_erase_of_mem he_mem, hA3 e.1.1]

/-- Conflict via `R g.1.1 e.1.2` (`g.1.1 ≠ e.1.1`) forces `g.1.1` to be non-Type-1 and non-paired
in `i`; if `e.1.1` also has `#(incIn R φ i e.1.1) = 1`, then `g.1.1 ∈ lonelyA R φ i` and
`g = lonelyEdge ⟨g.1.1, _⟩`. -/
lemma conflict_via_b_properties {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ)
    {i : Fin q} {e g : bipEdges R} (he : φ e = i) (hg : φ g = i)
    (ha_not1 : e.1.1 ∉ type1Verts R φ)
    (hua : g.1.1 ≠ e.1.1) (hr : R g.1.1 e.1.2) :
    g.1.1 ∉ type1Verts R φ ∧ #(incIn R φ i g.1.1) = 1 ∧
      (#(incIn R φ i e.1.1) = 1 → g.1.1 ∈ lonelyA R φ i) := by
  let f : bipEdges R := ⟨(g.1.1, e.1.2), mem_bipEdges.mpr hr⟩
  have hef : e ≠ f := fun h => hua (congrArg (fun x : bipEdges R => x.1.1) h).symm
  have hfi : φ f ≠ i := fun h => hef (hφ f e rfl (h.trans he.symm)).symm
  have hg_inc : g ∈ incEdges R g.1.1 := mem_incEdges.mpr rfl
  have hu_not1 : g.1.1 ∉ type1Verts R φ := by
    rw [mem_type1Verts]
    intro h1
    rcases Finset.card_eq_one.mp h1 with ⟨c, hc⟩
    have hmf : φ f ∈ (incEdges R g.1.1).image φ :=
      mem_image.mpr ⟨f, mem_incEdges.mpr rfl, rfl⟩
    have hmg : φ g ∈ (incEdges R g.1.1).image φ := mem_image.mpr ⟨g, hg_inc, rfl⟩
    rw [hc] at hmf hmg
    exact hfi ((mem_singleton.mp hmf).trans ((mem_singleton.mp hmg).symm.trans hg))
  have hu_single : ∀ h ∈ incEdges R g.1.1, φ h = i → h = g := by
    intro h hh hhi
    by_contra hhg
    have hfg : f ≠ g := fun heq => hfi (heq ▸ hg)
    have hfh : f ≠ h := fun heq => hfi (heq ▸ hhi)
    have hsub : ({f, g, h} : Finset (bipEdges R)) ⊆ incEdges R g.1.1 := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_incEdges.mpr rfl
      · rcases mem_insert.mp hx with rfl | hx
        · exact hg_inc
        · exact (mem_singleton.mp hx) ▸ hh
    have hc3 : #({f, g, h} : Finset (bipEdges R)) = #(incEdges R g.1.1) := by
      rw [card_incEdges, hA3 g.1.1]; simp [hfg, hfh, Ne.symm hhg]
    have hinc_u : incEdges R g.1.1 = {f, g, h} := (eq_of_subset_of_card_le hsub hc3.ge).symm
    let ψ := swapAtB φ e f
    have hψ : IsBSingular R q ψ := isBSingular_swapAtB hφ rfl
    have hψ_f : ψ f = i := by simp [ψ, swapAtB, Equiv.swap_apply_right, he]
    have hge : g ≠ e := fun heq => hua (congrArg (fun x : bipEdges R => x.1.1) heq)
    have hhe : h ≠ e := fun heq =>
      hua ((mem_incEdges.mp hh).symm.trans (congrArg (fun x : bipEdges R => x.1.1) heq))
    have hψ_g : ψ g = i := by
      change φ (Equiv.swap e f g) = i; rw [Equiv.swap_apply_of_ne_of_ne hge hfg.symm, hg]
    have hψ_h : ψ h = i := by
      change φ (Equiv.swap e f h) = i; rw [Equiv.swap_apply_of_ne_of_ne hhe hfh.symm, hhi]
    have hu_in1 : g.1.1 ∈ type1Verts R ψ := by
      rw [mem_type1Verts, hinc_u, image_triple, hψ_f, hψ_g, hψ_h, card_triple_eq_one]
      exact ⟨rfl, rfl⟩
    have hsub1 : insert g.1.1 (type1Verts R φ) ⊆ type1Verts R ψ := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw1
      · exact hu_in1
      · have hwe : w ≠ e.1.1 := fun heq => ha_not1 (heq ▸ hw1)
        have hwf : w ≠ f.1.1 := fun heq => hu_not1 (heq ▸ hw1)
        rw [mem_type1Verts] at hw1 ⊢
        rwa [image_incEdges_swapAtB_of_ne φ hwe hwf]
    have hlt1 : #(type1Verts R φ) < #(type1Verts R ψ) := by
      calc #(type1Verts R φ) < #(insert g.1.1 (type1Verts R φ)) := by
            rw [card_insert_of_notMem hu_not1]; omega
        _ ≤ #(type1Verts R ψ) := card_le_card hsub1
    exact Nat.not_lt.mpr (hmax ψ hψ) (score2_lt_of_type1_lt hlt1)
  have hinc1 : #(incIn R φ i g.1.1) = 1 := by
    have heq : incIn R φ i g.1.1 = {g} := by
      ext x
      simp only [incIn, mem_filter, mem_singleton]
      exact ⟨fun ⟨hx, hxi⟩ => hu_single x hx hxi, fun h => by subst h; exact ⟨hg_inc, hg⟩⟩
    rw [heq, card_singleton]
  refine ⟨hu_not1, hinc1, fun ha1 => ?_⟩
  rcases one_swap_exclusion hA3 hφ hmax (e := e) (f := f) rfl hua.symm ha_not1 hg_inc
      (hg.trans he.symm) with ⟨hu2, _⟩ | ⟨e', he'_inc, he'_ne, he'_col⟩
  · exact mem_filter.mpr ⟨mem_univ _, mem_type2Verts.mpr hu2, hinc1⟩
  · exfalso
    have he_in : e ∈ incIn R φ i e.1.1 := mem_filter.mpr ⟨mem_incEdges.mpr rfl, he⟩
    have he'_in : e' ∈ incIn R φ i e.1.1 := mem_filter.mpr ⟨he'_inc, he'_col.trans he⟩
    have hle : 2 ≤ #(incIn R φ i e.1.1) := by
      calc 2 = #({e, e'} : Finset (bipEdges R)) := by simp [he'_ne.symm]
        _ ≤ #(incIn R φ i e.1.1) := card_le_card fun x hx => by
          rcases mem_insert.mp hx with rfl | hx
          · exact he_in
          · exact (mem_singleton.mp hx) ▸ he'_in
    omega

/-- Generic greedy strong-coloring extension along a `Fin n`-indexed sequence of edges when each
step sees fewer than `m` already-colored conflicting edges. -/
lemma greedy_extend_seq {E : Type*} [Fintype E] [DecidableEq E]
    (conf : E → E → Prop) [DecidableRel conf]
    (hconf_irrefl : ∀ x, ¬ conf x x) (hconf_symm : ∀ x y, conf x y → conf y x)
    {m : ℕ} (S : Finset E) (c₀ : E → Fin m)
    (hc₀ : ∀ x ∈ S, ∀ y ∈ S, conf x y → c₀ x ≠ c₀ y)
    {n : ℕ} (seq : Fin n ↪ E) (hdisj : ∀ k : Fin n, seq k ∉ S)
    (hdeg : ∀ k : Fin n,
      #(S.filter (fun x => conf (seq k) x) ∪
        (univ.filter fun j : Fin n => j < k ∧ conf (seq k) (seq j)).image seq) < m) :
    ∃ c : E → Fin m, (∀ x ∈ S, c x = c₀ x) ∧
      (∀ x ∈ S ∪ univ.image seq, ∀ y ∈ S ∪ univ.image seq, conf x y → c x ≠ c y) := by
  classical
  suffices ∀ t : ℕ, (ht : t ≤ n) →
      ∃ c : E → Fin m, (∀ x ∈ S, c x = c₀ x) ∧
        (∀ x ∈ S ∪ (univ.filter fun j : Fin n => j.1 < t).image seq,
         ∀ y ∈ S ∪ (univ.filter fun j : Fin n => j.1 < t).image seq,
         conf x y → c x ≠ c y) by
    rcases this n le_rfl with ⟨c, hS, hvalid⟩
    have hall : (univ.filter fun j : Fin n => j.1 < n) = univ := by ext j; simp
    rw [hall] at hvalid
    exact ⟨c, hS, hvalid⟩
  intro t ht
  induction t with
  | zero =>
    refine ⟨c₀, fun _ _ => rfl, ?_⟩
    have hemp : (univ.filter fun j : Fin n => j.1 < 0) = ∅ := by ext j; simp
    rw [hemp, image_empty, union_empty]
    exact hc₀
  | succ t ih =>
    rcases ih (Nat.le_of_succ_le ht) with ⟨c, hS, hvalid⟩
    let k : Fin n := ⟨t, ht⟩
    set prev := S ∪ (univ.filter fun j : Fin n => j.1 < t).image seq
    set nbrs := prev.filter fun x => conf (seq k) x
    have hnbrs_sub : nbrs ⊆ S.filter (fun x => conf (seq k) x) ∪
        (univ.filter fun j : Fin n => j < k ∧ conf (seq k) (seq j)).image seq := by
      intro x hx
      rcases mem_filter.mp hx with ⟨hx_p, hcx⟩
      rcases mem_union.mp hx_p with hxS | hxJ
      · exact mem_union_left _ (mem_filter.mpr ⟨hxS, hcx⟩)
      · rcases mem_image.mp hxJ with ⟨j, hj, rfl⟩
        refine mem_union_right _ (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, ?_, hcx⟩, rfl⟩)
        exact (mem_filter.mp hj).2
    have hcard_lt : #(nbrs.image c) < Fintype.card (Fin m) := by
      rw [Fintype.card_fin]
      exact card_image_le.trans_lt ((card_le_card hnbrs_sub).trans_lt (hdeg k))
    rcases Finset.exists_mem_notMem_of_card_lt_card hcard_lt with ⟨col, _, hcol_not⟩
    let c' : E → Fin m := fun x => if x = seq k then col else c x
    have hk_not_prev : seq k ∉ prev := by
      intro hm
      rcases mem_union.mp hm with hkS | hkJ
      · exact hdisj k hkS
      · rcases mem_image.mp hkJ with ⟨j, hj, hjk⟩
        have heq : j = k := seq.injective hjk
        subst heq
        exact Nat.lt_irrefl _ (mem_filter.mp hj).2
    have hstep : S ∪ (univ.filter fun j : Fin n => j.1 < t + 1).image seq =
        insert (seq k) prev := by
      ext x
      simp only [prev, mem_union, mem_image, mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro (hxS | ⟨j, hjt, rfl⟩)
        · exact Or.inr (Or.inl hxS)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hjt with hlt | heq
          · exact Or.inr (Or.inr ⟨j, hlt, rfl⟩)
          · left; exact congrArg seq (Fin.ext heq)
      · rintro (rfl | hxS | ⟨j, hlt, rfl⟩)
        · exact Or.inr ⟨k, Nat.lt_succ_self t, rfl⟩
        · exact Or.inl hxS
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hlt, rfl⟩
    refine ⟨c', fun x hxS => ?_, ?_⟩
    · have hxk : x ≠ seq k := fun h => hdisj k (h ▸ hxS)
      simp [c', hxk, hS x hxS]
    · rw [hstep]
      intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hxp <;> rcases mem_insert.mp hy with rfl | hyp
      · exact False.elim (hconf_irrefl _ hxy)
      · have hyk : y ≠ seq k := fun h => hk_not_prev (h ▸ hyp)
        simp only [c', ite_true, hyk, ite_false]
        intro heq
        exact hcol_not (mem_image.mpr ⟨y, mem_filter.mpr ⟨hyp, hxy⟩, heq.symm⟩)
      · have hxk : x ≠ seq k := fun h => hk_not_prev (h ▸ hxp)
        simp only [c', hxk, ite_false, ite_true]
        intro heq
        exact hcol_not (mem_image.mpr ⟨x, mem_filter.mpr ⟨hxp, hconf_symm _ _ hxy⟩, heq⟩)
      · have hxk : x ≠ seq k := fun h => hk_not_prev (h ▸ hxp)
        have hyk : y ≠ seq k := fun h => hk_not_prev (h ▸ hyp)
        simp only [c', hxk, hyk, ite_false]
        exact hvalid x hxp y hyp hxy

/-- Greedy extension to a disjoint finset `T` when each `x ∈ T` has `< m` conflicts in `S ∪ T`. -/
lemma greedy_extend_set {E : Type*} [Fintype E] [DecidableEq E]
    (conf : E → E → Prop) [DecidableRel conf]
    (hconf_irrefl : ∀ x, ¬ conf x x) (hconf_symm : ∀ x y, conf x y → conf y x)
    {m : ℕ} (S T : Finset E) (hdisj : Disjoint S T) (c₀ : E → Fin m)
    (hc₀ : ∀ x ∈ S, ∀ y ∈ S, conf x y → c₀ x ≠ c₀ y)
    (hdeg : ∀ x ∈ T, #((S ∪ T).filter (conf x)) < m) :
    ∃ c : E → Fin m, (∀ x ∈ S, c x = c₀ x) ∧
      (∀ x ∈ S ∪ T, ∀ y ∈ S ∪ T, conf x y → c x ≠ c y) := by
  let eqv := (Fintype.equivFin T).symm
  let seq : Fin (Fintype.card T) ↪ E :=
    eqv.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have himg : univ.image seq = T := by
    ext x
    simp only [mem_image, mem_univ, true_and, seq, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨k, rfl⟩; exact (eqv k).2
    · intro hx; exact ⟨eqv.symm ⟨x, hx⟩, by simp⟩
  have hseq_disj : ∀ k, seq k ∉ S := fun k hkS =>
    Finset.disjoint_left.mp hdisj hkS (eqv k).2
  have hseq_deg : ∀ k,
      #(S.filter (fun x => conf (seq k) x) ∪
        (univ.filter fun j => j < k ∧ conf (seq k) (seq j)).image seq) < m := by
    intro k
    refine (card_le_card ?_).trans_lt (hdeg (seq k) (eqv k).2)
    intro x hx
    rcases mem_union.mp hx with hxS | hxJ
    · rcases mem_filter.mp hxS with ⟨hx1, hx2⟩
      exact mem_filter.mpr ⟨mem_union_left _ hx1, hx2⟩
    · rcases mem_image.mp hxJ with ⟨j, hj, rfl⟩
      exact mem_filter.mpr ⟨mem_union_right _ (eqv j).2, (mem_filter.mp hj).2.2⟩
  rcases greedy_extend_seq conf hconf_irrefl hconf_symm S c₀ hc₀ seq hseq_disj hseq_deg
    with ⟨c, hS, hvalid⟩
  rw [himg] at hvalid
  exact ⟨c, hS, hvalid⟩

/-! ### Section 4b: Partial Function Dynamics (`iterOpt`, `isPeriodic`, `treeDepth`) -/

def iterOpt {X : Type*} (f : X → Option X) : ℕ → X → Option X
  | 0, x => some x
  | d + 1, x => match f x with
    | none => none
    | some p => iterOpt f d p

lemma iterOpt_add {X : Type*} (f : X → Option X) (a b : ℕ) (x : X) :
    iterOpt f (a + b) x = (iterOpt f a x).bind (iterOpt f b) := by
  induction a generalizing x with
  | zero => simp [iterOpt]
  | succ a ih =>
    rw [Nat.succ_add]
    cases hfx : f x with
    | none => simp [iterOpt, hfx]
    | some p => simp [iterOpt, hfx, ih p]

lemma iterOpt_one {X : Type*} (f : X → Option X) (x : X) : iterOpt f 1 x = f x := by
  unfold iterOpt; cases f x <;> rfl

lemma iterOpt_mul_period {X : Type*} (f : X → Option X) {k : ℕ} {x : X}
    (hk : iterOpt f k x = some x) (r : ℕ) : iterOpt f (r * k) x = some x := by
  induction r with
  | zero => simp [iterOpt]
  | succ r ih =>
    rw [Nat.succ_mul, iterOpt_add, ih]
    exact hk

def isPeriodic {X : Type*} (f : X → Option X) (x : X) : Prop :=
  ∃ k, 1 ≤ k ∧ iterOpt f k x = some x

lemma isPeriodic_step {X : Type*} {f : X → Option X} {u x : X}
    (hu : isPeriodic f u) (hfu : f u = some x) :
    ∃ m, iterOpt f m x = some u ∧ iterOpt f (m + 1) x = some x := by
  rcases hu with ⟨k, hk1, hku⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  have hmx : iterOpt f m x = some u := by simpa [iterOpt, hfu] using hku
  refine ⟨m, hmx, ?_⟩
  rw [iterOpt_add f m 1 x, hmx]
  exact (iterOpt_one f u).trans hfu

lemma isPeriodic_next {X : Type*} {f : X → Option X} {u x : X}
    (hu : isPeriodic f u) (hfu : f u = some x) : isPeriodic f x := by
  rcases isPeriodic_step hu hfu with ⟨m, _, hmx1⟩
  exact ⟨m + 1, by omega, hmx1⟩

lemma isPeriodic_pred_unique {X : Type*} {f : X → Option X} {u₁ u₂ x : X}
    (h1 : isPeriodic f u₁) (h2 : isPeriodic f u₂)
    (hf1 : f u₁ = some x) (hf2 : f u₂ = some x) : u₁ = u₂ := by
  rcases isPeriodic_step h1 hf1 with ⟨m₁, hm1, hp1⟩
  rcases isPeriodic_step h2 hf2 with ⟨m₂, hm₂, hp2⟩
  have heq_n : m₂ * (m₁ + 1) + m₁ = m₁ * (m₂ + 1) + m₂ := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm m₂ m₁]; omega
  have lhs : iterOpt f (m₂ * (m₁ + 1) + m₁) x = some u₁ := by
    rw [iterOpt_add, iterOpt_mul_period f hp1 m₂]
    exact hm1
  have rhs : iterOpt f (m₁ * (m₂ + 1) + m₂) x = some u₂ := by
    rw [iterOpt_add, iterOpt_mul_period f hp2 m₁]
    exact hm₂
  exact Option.some.inj (lhs.symm.trans (heq_n ▸ rhs))

def isBase {X : Type*} (f : X → Option X) (x : X) : Prop :=
  f x = none ∨ isPeriodic f x

lemma exists_reach_base {X : Type*} [Fintype X] (f : X → Option X) (x : X) :
    ∃ d, d ≤ Fintype.card X ∧ ∃ y, iterOpt f d x = some y ∧ isBase f y := by
  classical
  by_cases hnone : ∃ d ≤ Fintype.card X, iterOpt f d x = none
  · let d₀ := Nat.find hnone
    have hd₀_le : d₀ ≤ Fintype.card X := (Nat.find_spec hnone).1
    have hd₀_eq : iterOpt f d₀ x = none := (Nat.find_spec hnone).2
    have hd₀_ne : d₀ ≠ 0 := fun h => by simp [h, iterOpt] at hd₀_eq
    rcases Nat.exists_eq_succ_of_ne_zero hd₀_ne with ⟨m, hm⟩
    rw [Nat.succ_eq_add_one] at hm
    have hm_lt : m < d₀ := by omega
    have hm_le : m ≤ Fintype.card X := by omega
    have hm_not : ¬(m ≤ Fintype.card X ∧ iterOpt f m x = none) := Nat.find_min hnone hm_lt
    cases hmy : iterOpt f m x with
    | none => exact False.elim (hm_not ⟨hm_le, hmy⟩)
    | some y =>
      refine ⟨m, hm_le, y, hmy, Or.inl ?_⟩
      have h1 : iterOpt f (m + 1) x = f y := by
        rw [iterOpt_add f m 1 x, hmy]
        exact iterOpt_one f y
      rw [← h1, ← hm, hd₀_eq]
  · have hnot : ∀ d ≤ Fintype.card X, iterOpt f d x ≠ none := fun d hd heq => hnone ⟨d, hd, heq⟩
    have hsome : ∀ j : Fin (Fintype.card X + 1), ∃ y, iterOpt f j.1 x = some y := by
      intro j
      cases hj : iterOpt f j.1 x with
      | none => exact False.elim (hnot j.1 (Nat.le_of_lt_succ j.2) hj)
      | some y => exact ⟨y, rfl⟩
    let g : Fin (Fintype.card X + 1) → X := fun j => (hsome j).choose
    have hcard : Fintype.card X < Fintype.card (Fin (Fintype.card X + 1)) := by simp
    rcases Fintype.exists_ne_map_eq_of_card_lt g hcard with ⟨j₁, j₂, hne, hgeq⟩
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact this j₂ j₁ hne.symm hgeq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
    refine ⟨j₁.1, Nat.le_of_lt_succ j₁.2, g j₁, (hsome j₁).choose_spec, Or.inr ?_⟩
    refine ⟨j₂.1 - j₁.1, by omega, ?_⟩
    have hadd : j₁.1 + (j₂.1 - j₁.1) = j₂.1 := Nat.add_sub_of_le (le_of_lt hlt)
    have step := iterOpt_add f j₁.1 (j₂.1 - j₁.1) x
    have hs1 : iterOpt f j₁.1 x = some (g j₁) := (hsome j₁).choose_spec
    have hs2 : iterOpt f j₂.1 x = some (g j₂) := (hsome j₂).choose_spec
    rw [hadd, hs2, hs1] at step
    change some (g j₂) = iterOpt f (j₂.1 - j₁.1) (g j₁) at step
    rw [← hgeq] at step
    exact step.symm

/-! ### Section 4c: Shared Bucket Extension (Paired, Dispersed, Roots, and Tree Layers) -/

lemma bipConflict_irrefl {α β : Type*} [Fintype α] [Fintype β]
    (R : α → β → Prop) [DecidableRel R] (e : bipEdges R) :
    ¬ BipConflict R e.1 e.1 := fun h => h.1 rfl

lemma bipConflict_symm {α β : Type*} [Fintype α] [Fintype β]
    (R : α → β → Prop) [DecidableRel R] (e₁ e₂ : bipEdges R)
    (h : BipConflict R e₁.1 e₂.1) : BipConflict R e₂.1 e₁.1 :=
  ⟨h.1.symm, h.2.symm⟩

/-- Extends a valid `Fin m` (`3 ≤ m`) coloring on triplex edges of bucket `i` to all non-lonely
edges `{e | φ e = i ∧ e.1.1 ∉ lonelyA R φ i}`. -/
lemma extend_triplex_to_nonlonely {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q m : ℕ} (hm : 3 ≤ m)
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ)
    (i : Fin q) (c₀ : bipEdges R → Fin m)
    (hc₀ : ∀ x ∈ univ.filter (fun e => φ e = i ∧ e.1.1 ∈ type1Verts R φ),
           ∀ y ∈ univ.filter (fun e => φ e = i ∧ e.1.1 ∈ type1Verts R φ),
           BipConflict R x.1 y.1 → c₀ x ≠ c₀ y) :
    ∃ c : bipEdges R → Fin m,
      (∀ x ∈ univ.filter (fun e => φ e = i ∧ e.1.1 ∈ type1Verts R φ), c x = c₀ x) ∧
      (∀ x ∈ univ.filter (fun e => φ e = i ∧ e.1.1 ∉ lonelyA R φ i),
       ∀ y ∈ univ.filter (fun e => φ e = i ∧ e.1.1 ∉ lonelyA R φ i),
       BipConflict R x.1 y.1 → c x ≠ c y) := by
  classical
  let conf : bipEdges R → bipEdges R → Prop := fun x y => BipConflict R x.1 y.1
  set S_trip := univ.filter fun e : bipEdges R => φ e = i ∧ e.1.1 ∈ type1Verts R φ
  set T_pair := univ.filter fun e : bipEdges R =>
    φ e = i ∧ e.1.1 ∉ type1Verts R φ ∧ 2 ≤ #(incIn R φ i e.1.1)
  set T_disp := univ.filter fun e : bipEdges R =>
    φ e = i ∧ e.1.1 ∉ type1Verts R φ ∧ #(incIn R φ i e.1.1) = 1 ∧ e.1.1 ∉ lonelyA R φ i
  -- Step 2: Extend `S_trip` to `S_trip ∪ T_pair`
  have hdisj1 : Disjoint S_trip T_pair := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (mem_filter.mp h2).2.2.1 (mem_filter.mp h1).2.2
  have hdeg1 : ∀ e ∈ T_pair, #((S_trip ∪ T_pair).filter (conf e)) < m := by
    intro e he
    rcases (mem_filter.mp he).2 with ⟨hei, ha_not1, _⟩
    have hsub : (S_trip ∪ T_pair).filter (conf e) ⊆
        univ.filter (fun g : bipEdges R => φ g = i ∧ g ≠ e ∧ R e.1.1 g.1.2) := by
      intro g hg
      rcases mem_filter.mp hg with ⟨hg_u, hne_val, hrel⟩
      have hne : g ≠ e := fun h => hne_val (h ▸ rfl)
      have hgi : φ g = i := by
        rcases mem_union.mp hg_u with h1 | h2
        · exact (mem_filter.mp h1).2.1
        · exact (mem_filter.mp h2).2.1
      refine mem_filter.mpr ⟨mem_univ _, hgi, hne, ?_⟩
      rcases hrel with h1 | h2
      · exact h1
      · by_cases hga : g.1.1 = e.1.1
        · exact hga ▸ mem_bipEdges.mp g.2
        · rcases conflict_via_b_properties hA3 hφ hmax hei hgi ha_not1 hga h2
            with ⟨hg_not1, hg_inc1, _⟩
          rcases mem_union.mp hg_u with h1 | h2p
          · exact False.elim (hg_not1 (mem_filter.mp h1).2.2)
          · have := (mem_filter.mp h2p).2.2.2; omega
    exact ((card_le_card hsub).trans (card_b_other_conflicts_le_two hA3 hφ e hei)).trans_lt
      (by omega)
  rcases greedy_extend_set conf (bipConflict_irrefl R) (bipConflict_symm R)
    S_trip T_pair hdisj1 c₀ hc₀ hdeg1 with ⟨c₁, hc₁_ext, hc₁⟩
  -- Step 3: Extend `S_trip ∪ T_pair` to `(S_trip ∪ T_pair) ∪ T_disp`
  have hdisj2 : Disjoint (S_trip ∪ T_pair) T_disp := by
    rw [Finset.disjoint_left]; intro e h12 h3
    rcases (mem_filter.mp h3).2 with ⟨_, hnot1, hinc1, _⟩
    rcases mem_union.mp h12 with h1 | h2
    · exact hnot1 (mem_filter.mp h1).2.2
    · have := (mem_filter.mp h2).2.2.2; omega
  have hdeg2 : ∀ e ∈ T_disp, #(((S_trip ∪ T_pair) ∪ T_disp).filter (conf e)) < m := by
    intro e he
    rcases (mem_filter.mp he).2 with ⟨hei, ha_not1, ha_inc1, _⟩
    have hsub : ((S_trip ∪ T_pair) ∪ T_disp).filter (conf e) ⊆
        univ.filter (fun g : bipEdges R => φ g = i ∧ g ≠ e ∧ R e.1.1 g.1.2) := by
      intro g hg
      rcases mem_filter.mp hg with ⟨hg_u, hne_val, hrel⟩
      have hne : g ≠ e := fun h => hne_val (h ▸ rfl)
      have hg_info : φ g = i ∧ g.1.1 ∉ lonelyA R φ i := by
        rcases mem_union.mp hg_u with h12 | h3
        · rcases mem_union.mp h12 with h1 | h2
          · refine ⟨(mem_filter.mp h1).2.1, fun hl => ?_⟩
            have ht1 := mem_type1Verts.mp (mem_filter.mp h1).2.2
            have ht2 := mem_type2Verts.mp (mem_filter.mp hl).2.1
            omega
          · refine ⟨(mem_filter.mp h2).2.1, fun hl => ?_⟩
            have := (mem_filter.mp h2).2.2.2
            have := (mem_filter.mp hl).2.2
            omega
        · exact ⟨(mem_filter.mp h3).2.1, (mem_filter.mp h3).2.2.2.2⟩
      refine mem_filter.mpr ⟨mem_univ _, hg_info.1, hne, ?_⟩
      rcases hrel with h1 | h2
      · exact h1
      · by_cases hga : g.1.1 = e.1.1
        · exact hga ▸ mem_bipEdges.mp g.2
        · rcases conflict_via_b_properties hA3 hφ hmax hei hg_info.1 ha_not1 hga h2
            with ⟨_, _, hlon⟩
          exact False.elim (hg_info.2 (hlon ha_inc1))
    exact ((card_le_card hsub).trans (card_b_other_conflicts_le_two hA3 hφ e hei)).trans_lt
      (by omega)
  rcases greedy_extend_set conf (bipConflict_irrefl R) (bipConflict_symm R)
    (S_trip ∪ T_pair) T_disp hdisj2 c₁ hc₁ hdeg2 with ⟨c₂, hc₂_ext, hc₂⟩
  have hcov_nonlon : univ.filter (fun e : bipEdges R => φ e = i ∧ e.1.1 ∉ lonelyA R φ i) ⊆
      (S_trip ∪ T_pair) ∪ T_disp := by
    intro e he
    rcases (mem_filter.mp he).2 with ⟨hei, hnot_lon⟩
    by_cases ht1 : e.1.1 ∈ type1Verts R φ
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hei, ht1⟩))
    · have hpos : 1 ≤ #(incIn R φ i e.1.1) := by
        exact Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_incEdges.mpr rfl, hei⟩⟩
      by_cases hge2 : 2 ≤ #(incIn R φ i e.1.1)
      · exact mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨mem_univ _, hei, ht1, hge2⟩))
      · have heq1 : #(incIn R φ i e.1.1) = 1 := by omega
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hei, ht1, heq1, hnot_lon⟩)
  refine ⟨c₂, fun x hx => ?_, fun x hx y hy hxy => hc₂ x (hcov_nonlon hx) y (hcov_nonlon hy) hxy⟩
  exact (hc₂_ext x (mem_union_left _ hx)).trans (hc₁_ext x hx)

/-- Extends a valid `Fin m` (`3 ≤ m`) coloring on non-lonely + periodic lonely edges of bucket `i`
to the entire bucket `{e | φ e = i}` by outward tree-depth layers. -/
lemma extend_nonlonely_and_periodic_to_bucket {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q m : ℕ} (hm : 3 ≤ m)
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ)
    (i : Fin q) (S_per : Finset (bipEdges R))
    (hS_per : ∀ e, e ∈ S_per ↔
      ∃ a : lonelyA R φ i, isPeriodic (parentA R φ i) a ∧ lonelyEdge a = e)
    (c₀ : bipEdges R → Fin m)
    (hc₀ :
      ∀ x ∈ univ.filter (fun e => φ e = i ∧ e.1.1 ∉ lonelyA R φ i) ∪ S_per,
      ∀ y ∈ univ.filter (fun e => φ e = i ∧ e.1.1 ∉ lonelyA R φ i) ∪ S_per,
      BipConflict R x.1 y.1 → c₀ x ≠ c₀ y) :
    ∃ c : bipEdges R → Fin m,
      ∀ x ∈ univ.filter (fun e => φ e = i), ∀ y ∈ univ.filter (fun e => φ e = i),
      BipConflict R x.1 y.1 → c x ≠ c y := by
  classical
  let conf : bipEdges R → bipEdges R → Prop := fun x y => BipConflict R x.1 y.1
  let f := parentA R φ i
  set S_nl := univ.filter fun e : bipEdges R => φ e = i ∧ e.1.1 ∉ lonelyA R φ i
  let reachLe : ℕ → Finset (bipEdges R) := fun d =>
    (univ.filter fun a : lonelyA R φ i =>
      ∃ r ≤ d, ∃ y, iterOpt f r a = some y ∧ isBase f y).image lonelyEdge
  have h_layer : ∀ d : ℕ, ∃ c : bipEdges R → Fin m,
      ∀ x ∈ S_nl ∪ reachLe d, ∀ y ∈ S_nl ∪ reachLe d, conf x y → c x ≠ c y := by
    intro d
    induction d with
    | zero =>
      set T₀ := reachLe 0 \ (S_nl ∪ S_per)
      have hsub_per : S_per ⊆ reachLe 0 := by
        intro e he
        rcases (hS_per e).mp he with ⟨a, hpa, rfl⟩
        exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, 0, le_rfl, a, rfl, Or.inr hpa⟩, rfl⟩
      have hunion0 : (S_nl ∪ S_per) ∪ T₀ = S_nl ∪ reachLe 0 := by
        ext x; simp only [T₀, mem_union, mem_sdiff]
        constructor
        · rintro ((h1 | h2) | ⟨h3, _⟩)
          · exact Or.inl h1
          · exact Or.inr (hsub_per h2)
          · exact Or.inr h3
        · rintro (h1 | h3)
          · exact Or.inl (Or.inl h1)
          · by_cases h12 : x ∈ S_nl ∨ x ∈ S_per
            · exact Or.inl h12
            · exact Or.inr ⟨h3, h12⟩
      have hdeg0 : ∀ e ∈ T₀, #(((S_nl ∪ S_per) ∪ T₀).filter (conf e)) < m := by
        rw [hunion0]
        intro e he
        rcases mem_sdiff.mp he with ⟨he0, he_not⟩
        rcases mem_image.mp he0 with ⟨a, ha0, rfl⟩
        rcases (mem_filter.mp ha0).2 with ⟨r, hr0, y, hry, hyb⟩
        have hr_eq : r = 0 := Nat.eq_zero_of_le_zero hr0
        subst hr_eq
        have hay : y = a := Option.some.inj hry.symm
        subst y
        have ha_nper : ¬ isPeriodic f a := fun hp =>
          he_not (mem_union_right _ ((hS_per _).mpr ⟨a, hp, rfl⟩))
        have ha_not1 : a.1 ∉ type1Verts R φ := by
          have ht2 := mem_type2Verts.mp (mem_filter.mp a.2).2.1
          rw [mem_type1Verts]; omega
        have hsub : (S_nl ∪ reachLe 0).filter (conf (lonelyEdge a)) ⊆
            univ.filter (fun g : bipEdges R =>
              φ g = i ∧ g ≠ lonelyEdge a ∧ R (lonelyEdge a).1.1 g.1.2) := by
          intro g hg
          rcases mem_filter.mp hg with ⟨hg_u, hne_val, hrel⟩
          have hne : g ≠ lonelyEdge a := fun h => hne_val (h ▸ rfl)
          rcases mem_union.mp hg_u with hgnl | hg0
          · rcases (mem_filter.mp hgnl).2 with ⟨hgi, hgnlon⟩
            refine mem_filter.mpr ⟨mem_univ _, hgi, hne, ?_⟩
            rcases hrel with h1 | h2
            · exact h1
            · by_cases hga : g.1.1 = (lonelyEdge a).1.1
              · exact hga ▸ mem_bipEdges.mp g.2
              · rcases conflict_via_b_properties hA3 hφ hmax (lonelyEdge_color a) hgi
                  (by rwa [lonelyEdge_fst]) hga h2 with ⟨_, _, hlon⟩
                have ha1 : #(incIn R φ i (lonelyEdge a).1.1) = 1 := by
                  rw [lonelyEdge_fst]; exact (mem_filter.mp a.2).2.2
                exact False.elim (hgnlon (hlon ha1))
          · rcases mem_image.mp hg0 with ⟨u, hu0, rfl⟩
            refine mem_filter.mpr ⟨mem_univ _, lonelyEdge_color u, hne, ?_⟩
            rcases hrel with h1 | h2
            · exact h1
            · exfalso
              have hua : u ≠ a := fun h => hne (h ▸ rfl)
              rw [lonelyEdge_fst u] at h2
              have hfua : f u = some a := (parentA_eq_some_iff hA3 hφ hmax).mpr ⟨hua.symm, h2⟩
              rcases (mem_filter.mp hu0).2 with ⟨ru, hru0, yu, hryu, hyub⟩
              have hru_z : ru = 0 := Nat.eq_zero_of_le_zero hru0
              subst hru_z
              have hyu_eq : yu = u := Option.some.inj hryu.symm
              subst hyu_eq
              rcases hyub with hfu_n | huper
              · rw [hfua] at hfu_n; cases hfu_n
              · exact ha_nper (isPeriodic_next huper hfua)
        exact ((card_le_card hsub).trans
          (card_b_other_conflicts_le_two hA3 hφ (lonelyEdge a) (lonelyEdge_color a))).trans_lt
          (by omega)
      rcases greedy_extend_set conf (bipConflict_irrefl R) (bipConflict_symm R)
        (S_nl ∪ S_per) T₀ disjoint_sdiff_self_right c₀ hc₀ hdeg0 with ⟨c₁, _, hc₁⟩
      rw [hunion0] at hc₁
      exact ⟨c₁, hc₁⟩
    | succ d ih =>
      rcases ih with ⟨cd, hcd⟩
      set Td := reachLe (d + 1) \ (S_nl ∪ reachLe d)
      have hmono : reachLe d ⊆ reachLe (d + 1) := by
        intro e he
        rcases mem_image.mp he with ⟨a, ha, rfl⟩
        rcases (mem_filter.mp ha).2 with ⟨r, hrd, y, hry, hyb⟩
        exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, r, by omega, y, hry, hyb⟩, rfl⟩
      have huniond : (S_nl ∪ reachLe d) ∪ Td = S_nl ∪ reachLe (d + 1) := by
        ext x; simp only [Td, mem_union, mem_sdiff]
        constructor
        · rintro ((h1 | h2) | ⟨h3, _⟩)
          · exact Or.inl h1
          · exact Or.inr (hmono h2)
          · exact Or.inr h3
        · rintro (h1 | h3)
          · exact Or.inl (Or.inl h1)
          · by_cases h12 : x ∈ S_nl ∨ x ∈ reachLe d
            · exact Or.inl h12
            · exact Or.inr ⟨h3, h12⟩
      have hdegd : ∀ e ∈ Td, #(((S_nl ∪ reachLe d) ∪ Td).filter (conf e)) < m := by
        rw [huniond]
        intro e he
        rcases mem_sdiff.mp he with ⟨hed1, he_notd⟩
        rcases mem_image.mp hed1 with ⟨a, _, rfl⟩
        have ha_not_d : ¬ ∃ r ≤ d, ∃ y, iterOpt f r a = some y ∧ isBase f y := fun hex =>
          he_notd (mem_union_right _ (mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, hex⟩, rfl⟩))
        have ha_not1 : a.1 ∉ type1Verts R φ := by
          have ht2 := mem_type2Verts.mp (mem_filter.mp a.2).2.1
          rw [mem_type1Verts]; omega
        have hsub : (S_nl ∪ reachLe (d + 1)).filter (conf (lonelyEdge a)) ⊆
            univ.filter (fun g : bipEdges R =>
              φ g = i ∧ g ≠ lonelyEdge a ∧ R (lonelyEdge a).1.1 g.1.2) := by
          intro g hg
          rcases mem_filter.mp hg with ⟨hg_u, hne_val, hrel⟩
          have hne : g ≠ lonelyEdge a := fun h => hne_val (h ▸ rfl)
          rcases mem_union.mp hg_u with hgnl | hgd1
          · rcases (mem_filter.mp hgnl).2 with ⟨hgi, hgnlon⟩
            refine mem_filter.mpr ⟨mem_univ _, hgi, hne, ?_⟩
            rcases hrel with h1 | h2
            · exact h1
            · by_cases hga : g.1.1 = (lonelyEdge a).1.1
              · exact hga ▸ mem_bipEdges.mp g.2
              · rcases conflict_via_b_properties hA3 hφ hmax (lonelyEdge_color a) hgi
                  (by rwa [lonelyEdge_fst]) hga h2 with ⟨_, _, hlon⟩
                have ha1 : #(incIn R φ i (lonelyEdge a).1.1) = 1 := by
                  rw [lonelyEdge_fst]; exact (mem_filter.mp a.2).2.2
                exact False.elim (hgnlon (hlon ha1))
          · rcases mem_image.mp hgd1 with ⟨u, hud1, rfl⟩
            refine mem_filter.mpr ⟨mem_univ _, lonelyEdge_color u, hne, ?_⟩
            rcases hrel with h1 | h2
            · exact h1
            · exfalso
              have hua : u ≠ a := fun h => hne (h ▸ rfl)
              rw [lonelyEdge_fst u] at h2
              have hfua : f u = some a := (parentA_eq_some_iff hA3 hφ hmax).mpr ⟨hua.symm, h2⟩
              rcases (mem_filter.mp hud1).2 with ⟨ru, hru, yu, hryu, hyub⟩
              cases ru with
              | zero =>
                have hyu_eq : yu = u := Option.some.inj hryu.symm
                subst hyu_eq
                rcases hyub with hfu_n | huper
                · rw [hfua] at hfu_n; cases hfu_n
                · exact ha_not_d ⟨0, Nat.zero_le d, a, rfl,
                    Or.inr (isPeriodic_next huper hfua)⟩
              | succ ru' =>
                have hraya : iterOpt f ru' a = some yu := by simpa [iterOpt, hfua] using hryu
                exact ha_not_d ⟨ru', by omega, yu, hraya, hyub⟩
        exact ((card_le_card hsub).trans
          (card_b_other_conflicts_le_two hA3 hφ (lonelyEdge a) (lonelyEdge_color a))).trans_lt
          (by omega)
      rcases greedy_extend_set conf (bipConflict_irrefl R) (bipConflict_symm R)
        (S_nl ∪ reachLe d) Td disjoint_sdiff_self_right cd hcd hdegd with ⟨cd1, _, hcd1⟩
      rw [huniond] at hcd1
      exact ⟨cd1, hcd1⟩
  rcases h_layer (Fintype.card (lonelyA R φ i)) with ⟨cfinal, hcfinal⟩
  have hcov : univ.filter (fun e : bipEdges R => φ e = i) ⊆
      S_nl ∪ reachLe (Fintype.card (lonelyA R φ i)) := by
    intro e he
    have hei : φ e = i := (mem_filter.mp he).2
    by_cases ha : e.1.1 ∈ lonelyA R φ i
    · refine mem_union_right _ ?_
      have he_lon : e = lonelyEdge ⟨e.1.1, ha⟩ :=
        lonelyEdge_eq_of_mem_incEdges ⟨e.1.1, ha⟩ (mem_incEdges.mpr rfl) hei
      rw [he_lon]
      rcases exists_reach_base f ⟨e.1.1, ha⟩ with ⟨d, hd_le, y, hdy, hyb⟩
      exact mem_image.mpr ⟨⟨e.1.1, ha⟩, mem_filter.mpr ⟨mem_univ _, d, hd_le, y, hdy, hyb⟩, rfl⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hei, ha⟩)
  exact ⟨cfinal, fun x hx y hy hxy => hcfinal x (hcov hx) y (hcov hy) hxy⟩

/-! ### Section 5: Bucket Gluing and BLV `(A₁, A₂)`-Optimized `4 * q` Theorem -/

lemma exists_max_score2_isBSingular {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (R : α → β → Prop) [DecidableRel R] {q : ℕ} (hB : ∀ b : β, #(aNhds R b) ≤ q) :
    ∃ φ : bipEdges R → Fin q, IsBSingular R q φ ∧
      ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ := by
  classical
  rcases exists_isBSingular R hB with ⟨φ₀, hφ₀⟩
  set S := univ.filter fun φ : bipEdges R → Fin q => IsBSingular R q φ
  have hne : S.Nonempty := ⟨φ₀, mem_filter.mpr ⟨mem_univ _, hφ₀⟩⟩
  rcases S.exists_max_image (score2 R) hne with ⟨φ, hφS, hmax⟩
  exact ⟨φ, (mem_filter.mp hφS).2, fun ψ hψ => hmax ψ (mem_filter.mpr ⟨mem_univ _, hψ⟩)⟩

lemma triplex_cross_star_no_conflict {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {R : α → β → Prop} [DecidableRel R] {q : ℕ} {φ : bipEdges R → Fin q}
    (hφ : IsBSingular R q φ) {i : Fin q} {x y : bipEdges R}
    (hxi : φ x = i) (hyi : φ y = i)
    (hx1 : x.1.1 ∈ type1Verts R φ) (hy1 : y.1.1 ∈ type1Verts R φ)
    (hconf : BipConflict R x.1 y.1) : x.1.1 = y.1.1 ∧ x ≠ y := by
  refine ⟨?_, fun h => hconf.1 (h ▸ rfl)⟩
  by_contra hne
  rcases hconf.2 with hxy | hyx
  · let z : bipEdges R := ⟨(x.1.1, y.1.2), mem_bipEdges.mpr hxy⟩
    rcases Finset.card_eq_one.mp (mem_type1Verts.mp hx1) with ⟨c, hc⟩
    have hxz : φ z = φ x := by
      have h1 : φ x ∈ (incEdges R x.1.1).image φ :=
        mem_image.mpr ⟨x, mem_incEdges.mpr rfl, rfl⟩
      have h2 : φ z ∈ (incEdges R x.1.1).image φ :=
        mem_image.mpr ⟨z, mem_incEdges.mpr rfl, rfl⟩
      rw [hc] at h1 h2
      exact (mem_singleton.mp h2).trans (mem_singleton.mp h1).symm
    have hzy : z = y := hφ z y rfl (hxz.trans (hxi.trans hyi.symm))
    have hzy_fst : z.1.1 = y.1.1 := congrArg (fun e : bipEdges R => e.1.1) hzy
    exact hne hzy_fst
  · let z : bipEdges R := ⟨(y.1.1, x.1.2), mem_bipEdges.mpr hyx⟩
    rcases Finset.card_eq_one.mp (mem_type1Verts.mp hy1) with ⟨c, hc⟩
    have hyz : φ z = φ y := by
      have h1 : φ y ∈ (incEdges R y.1.1).image φ :=
        mem_image.mpr ⟨y, mem_incEdges.mpr rfl, rfl⟩
      have h2 : φ z ∈ (incEdges R y.1.1).image φ :=
        mem_image.mpr ⟨z, mem_incEdges.mpr rfl, rfl⟩
      rw [hc] at h1 h2
      exact (mem_singleton.mp h2).trans (mem_singleton.mp h1).symm
    have hzx : z = x := hφ z x rfl (hyz.trans (hyi.trans hxi.symm))
    have hzx_fst : z.1.1 = x.1.1 := congrArg (fun e : bipEdges R => e.1.1) hzx
    exact hne hzx_fst.symm

lemma bip_strong_colorable_mul_of_buckets {α β : Type*} [Fintype α] [Fintype β]
    {R : α → β → Prop} [DecidableRel R] {q m : ℕ} (φ : bipEdges R → Fin q)
    (hbuck : ∀ i : Fin q, ∃ ci : bipEdges R → Fin m,
      ∀ x ∈ univ.filter (fun e => φ e = i), ∀ y ∈ univ.filter (fun e => φ e = i),
      BipConflict R x.1 y.1 → ci x ≠ ci y) :
    ∃ c : bipEdges R → Fin (m * q), IsBipStrongColoring R (m * q) c := by
  let ci : Fin q → bipEdges R → Fin m := fun i => (hbuck i).choose
  have hci : ∀ (i : Fin q) x (_ : x ∈ univ.filter (fun e => φ e = i))
      y (_ : y ∈ univ.filter (fun e => φ e = i)), BipConflict R x.1 y.1 → ci i x ≠ ci i y :=
    fun i => (hbuck i).choose_spec
  have hlt : ∀ e : bipEdges R, m * (φ e).1 + (ci (φ e) e).1 < m * q := by
    intro e
    have h1 : m * ((φ e).1 + 1) ≤ m * q := Nat.mul_le_mul_left m (φ e).2
    have h2 : (ci (φ e) e).1 < m := (ci (φ e) e).2
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega
  refine ⟨fun e => ⟨m * (φ e).1 + (ci (φ e) e).1, hlt e⟩, ?_⟩
  intro e₁ e₂ hconf heq
  have hval : m * (φ e₁).1 + (ci (φ e₁) e₁).1 = m * (φ e₂).1 + (ci (φ e₂) e₂).1 :=
    congrArg Fin.val heq
  have hc1 : (ci (φ e₁) e₁).1 < m := (ci (φ e₁) e₁).2
  have hc2 : (ci (φ e₂) e₂).1 < m := (ci (φ e₂) e₂).2
  have hφ_val : (φ e₁).1 = (φ e₂).1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hm1 : m * ((φ e₁).1 + 1) ≤ m * (φ e₂).1 := Nat.mul_le_mul_left m h12
      rw [Nat.mul_add, Nat.mul_one] at hm1; omega
    · have hm2 : m * ((φ e₂).1 + 1) ≤ m * (φ e₁).1 := Nat.mul_le_mul_left m h21
      rw [Nat.mul_add, Nat.mul_one] at hm2; omega
  have hφ_eq : φ e₁ = φ e₂ := Fin.ext hφ_val
  have hci_eq : ci (φ e₁) e₁ = ci (φ e₁) e₂ := by
    apply Fin.ext
    have hval' : m * (φ e₁).1 + (ci (φ e₁) e₁).1 = m * (φ e₁).1 + (ci (φ e₁) e₂).1 := by
      simpa [hφ_eq] using hval
    omega
  exact hci (φ e₁) e₁ (mem_filter.mpr ⟨mem_univ _, rfl⟩)
    e₂ (mem_filter.mpr ⟨mem_univ _, hφ_eq.symm⟩) hconf hci_eq

lemma color_bucket_four {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ) (i : Fin q) :
    ∃ ci : bipEdges R → Fin 4,
      ∀ x ∈ univ.filter (fun e => φ e = i), ∀ y ∈ univ.filter (fun e => φ e = i),
      BipConflict R x.1 y.1 → ci x ≠ ci y := by
  classical
  let conf : bipEdges R → bipEdges R → Prop := fun x y => BipConflict R x.1 y.1
  let idxTrip : ∀ e : bipEdges R, Fin (Fintype.card (incEdges R e.1.1)) := fun e =>
    (Fintype.equivFin (incEdges R e.1.1)) ⟨e, mem_incEdges.mpr rfl⟩
  have hlt4 : ∀ e : bipEdges R, (idxTrip e).1 < 4 := by
    intro e
    have hc3 : Fintype.card (incEdges R e.1.1) = 3 := by
      rw [Fintype.card_coe, card_incEdges, hA3]
    exact lt_of_lt_of_le (idxTrip e).2 (by omega)
  let c_trip : bipEdges R → Fin 4 := fun e => ⟨(idxTrip e).1, hlt4 e⟩
  have hc_trip : ∀ x ∈ univ.filter (fun e => φ e = i ∧ e.1.1 ∈ type1Verts R φ),
      ∀ y ∈ univ.filter (fun e => φ e = i ∧ e.1.1 ∈ type1Verts R φ),
      BipConflict R x.1 y.1 → c_trip x ≠ c_trip y := by
    intro x hx y hy hconf heq
    rcases (mem_filter.mp hx).2 with ⟨hxi, hx1⟩
    rcases (mem_filter.mp hy).2 with ⟨hyi, hy1⟩
    rcases triplex_cross_star_no_conflict hφ hxi hyi hx1 hy1 hconf with ⟨ha_eq, hne⟩
    rcases x with ⟨⟨ax, bx⟩, hpx⟩
    rcases y with ⟨⟨ay, by_⟩, hpy⟩
    dsimp at ha_eq
    subst ha_eq
    have hval : (idxTrip ⟨(ax, bx), hpx⟩).1 = (idxTrip ⟨(ax, by_), hpy⟩).1 :=
      (congrArg Fin.val heq : (c_trip ⟨(ax, bx), hpx⟩).1 = (c_trip ⟨(ax, by_), hpy⟩).1)
    have hsub_eq := (Fintype.equivFin (incEdges R ax)).injective (Fin.ext hval)
    exact hne (congrArg Subtype.val hsub_eq)
  rcases extend_triplex_to_nonlonely (by omega : 3 ≤ 4) hA3 hφ hmax i c_trip hc_trip
    with ⟨c_nl, _, hc_nl⟩
  let f := parentA R φ i
  set S_nl := univ.filter fun e : bipEdges R => φ e = i ∧ e.1.1 ∉ lonelyA R φ i
  set S_per := (univ.filter fun a : lonelyA R φ i => isPeriodic f a).image lonelyEdge
  have hdisj_per : Disjoint S_nl S_per := by
    rw [Finset.disjoint_left]; intro e hnl hper
    rcases mem_image.mp hper with ⟨a, _, rfl⟩
    exact (mem_filter.mp hnl).2.2 (lonelyEdge_fst a ▸ a.2)
  have hdeg_per : ∀ e ∈ S_per, #((S_nl ∪ S_per).filter (conf e)) < 4 := by
    intro e he
    rcases mem_image.mp he with ⟨a, ha_per, rfl⟩
    set B_side := univ.filter fun g : bipEdges R =>
      φ g = i ∧ g ≠ lonelyEdge a ∧ R (lonelyEdge a).1.1 g.1.2
    set P_side := (S_nl ∪ S_per).filter fun g : bipEdges R =>
      conf (lonelyEdge a) g ∧ ¬ R (lonelyEdge a).1.1 g.1.2
    have hsub_u : (S_nl ∪ S_per).filter (conf (lonelyEdge a)) ⊆ B_side ∪ P_side := by
      intro g hg
      rcases mem_filter.mp hg with ⟨hgu, hcg⟩
      by_cases hrb : R (lonelyEdge a).1.1 g.1.2
      · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ?_, fun h => hcg.1 (h ▸ rfl), hrb⟩)
        rcases mem_union.mp hgu with h1 | h2
        · exact (mem_filter.mp h1).2.1
        · rcases mem_image.mp h2 with ⟨u, _, rfl⟩; exact lonelyEdge_color u
      · exact mem_union_right _ (mem_filter.mpr ⟨hgu, hcg, hrb⟩)
    have hP_le1 : #P_side ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro g₁ g₂ hg₁ hg₂
      have get_u : ∀ g ∈ P_side,
          ∃ u : lonelyA R φ i, isPeriodic f u ∧ f u = some a ∧ g = lonelyEdge u := by
        intro g hg
        rcases mem_filter.mp hg with ⟨hgu, ⟨hne_val, hrel⟩, hnrb⟩
        have hne : g ≠ lonelyEdge a := fun h => hne_val (h ▸ rfl)
        have hr2 : R g.1.1 (lonelyEdge a).1.2 := hrel.resolve_left hnrb
        rcases mem_union.mp hgu with hnl | hper
        · exfalso
          rcases (mem_filter.mp hnl).2 with ⟨hgi, hgnlon⟩
          have hga : g.1.1 ≠ (lonelyEdge a).1.1 := fun h => hnrb (h ▸ mem_bipEdges.mp g.2)
          have ha_not1 : (lonelyEdge a).1.1 ∉ type1Verts R φ := by
            rw [lonelyEdge_fst, mem_type1Verts]
            have ht2 := mem_type2Verts.mp (mem_filter.mp a.2).2.1; omega
          rcases conflict_via_b_properties hA3 hφ hmax (lonelyEdge_color a) hgi ha_not1 hga hr2
            with ⟨_, _, hlon⟩
          have ha1 : #(incIn R φ i (lonelyEdge a).1.1) = 1 := by
            rw [lonelyEdge_fst]; exact (mem_filter.mp a.2).2.2
          exact hgnlon (hlon ha1)
        · rcases mem_image.mp hper with ⟨u, hu_f, rfl⟩
          have hua : u ≠ a := fun h => hne (h ▸ rfl)
          rw [lonelyEdge_fst u] at hr2
          exact ⟨u, (mem_filter.mp hu_f).2,
            (parentA_eq_some_iff hA3 hφ hmax).mpr ⟨hua.symm, hr2⟩, rfl⟩
      rcases get_u g₁ hg₁ with ⟨u₁, hp1, hf1, rfl⟩
      rcases get_u g₂ hg₂ with ⟨u₂, hp2, hf2, rfl⟩
      exact congrArg lonelyEdge (isPeriodic_pred_unique hp1 hp2 hf1 hf2)
    have hB_le2 : #B_side ≤ 2 :=
      card_b_other_conflicts_le_two hA3 hφ (lonelyEdge a) (lonelyEdge_color a)
    calc #((S_nl ∪ S_per).filter (conf (lonelyEdge a)))
        ≤ #(B_side ∪ P_side) := card_le_card hsub_u
      _ ≤ #B_side + #P_side := card_union_le _ _
      _ < 4 := by omega
  rcases greedy_extend_set conf (bipConflict_irrefl R) (bipConflict_symm R)
    S_nl S_per hdisj_per c_nl hc_nl hdeg_per with ⟨c_base, _, hc_base⟩
  refine extend_nonlonely_and_periodic_to_bucket (by omega : 3 ≤ 4) hA3 hφ hmax i S_per ?_
    c_base hc_base
  intro e; simp [S_per, f]

/-! ### Section 6a: Cycle `Fin 3` List-Coloring and Periodic Orbit Decomposition -/

/-- Path greedy helper along `0, 1, ..., m` given a starting color `c₀ ∈ L 0` and `#(L s) ≥ 2`. -/
lemma path_choosable_from {k : ℕ} (hk : 1 ≤ k) (L : Fin k → Finset (Fin 3))
    (hL : ∀ t, 2 ≤ #(L t)) (c₀ : Fin 3) (hc₀ : c₀ ∈ L ⟨0, hk⟩) :
    ∀ m : ℕ, (hm : m < k) → ∃ col : Fin k → Fin 3, col ⟨0, hk⟩ = c₀ ∧
      (∀ s : ℕ, (hs : s ≤ m) →
        col ⟨s, lt_of_le_of_lt hs hm⟩ ∈ L ⟨s, lt_of_le_of_lt hs hm⟩) ∧
      (∀ s : ℕ, (hs : s + 1 ≤ m) →
        col ⟨s, lt_of_le_of_lt (by omega) hm⟩ ≠ col ⟨s + 1, lt_of_le_of_lt hs hm⟩) := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨fun _ => c₀, rfl, ?_, ?_⟩
    · intro s hs
      cases s with
      | zero => exact hc₀
      | succ _ => omega
    · intro s hs; omega
  | succ m ih =>
    rcases ih (by omega) with ⟨col, h0, hmem, hadj⟩
    let cur : Fin k := ⟨m + 1, hm⟩
    let prev : Fin k := ⟨m, by omega⟩
    have hpos : 0 < #((L cur).erase (col prev)) := by
      by_cases hp : col prev ∈ L cur
      · rw [card_erase_of_mem hp]; have := hL cur; omega
      · rw [erase_eq_of_notMem hp]; have := hL cur; omega
    rcases Finset.card_pos.mp hpos with ⟨cm, hcm⟩
    rcases mem_erase.mp hcm with ⟨hcm_ne, hcm_mem⟩
    let col' : Fin k → Fin 3 := fun t => if t = cur then cm else col t
    refine ⟨col', ?_, ?_, ?_⟩
    · have hne0 : (⟨0, hk⟩ : Fin k) ≠ cur := fun h => by
        have := congrArg Fin.val h; dsimp [cur] at this; omega
      simp [col', hne0, h0]
    · intro s hs
      rcases Nat.eq_or_lt_of_le hs with rfl | hslt
      · simp [col', cur, hcm_mem]
      · have hne : (⟨s, lt_of_le_of_lt hs hm⟩ : Fin k) ≠ cur := fun h => by
          have := congrArg Fin.val h; dsimp [cur] at this; omega
        simp [col', hne, hmem s (by omega)]
    · intro s hs
      rcases Nat.eq_or_lt_of_le hs with hseq | hslt
      · have hsm : s = m := by omega
        subst hsm
        have hne_p : prev ≠ cur := fun h => by
          have := congrArg Fin.val h; dsimp [prev, cur] at this; omega
        change col' prev ≠ col' cur
        simp [col', hne_p, hcm_ne.symm]
      · have hne1 : (⟨s, lt_of_le_of_lt (by omega) hm⟩ : Fin k) ≠ cur := fun h => by
          have := congrArg Fin.val h; dsimp [cur] at this; omega
        have hne2 : (⟨s + 1, lt_of_le_of_lt hs hm⟩ : Fin k) ≠ cur := fun h => by
          have := congrArg Fin.val h; dsimp [cur] at this; omega
        simp [col', hne1, hne2, hadj s (by omega)]

/-- Every cycle of length `k ≥ 2` with palettes `L t ⊆ Fin 3` of size `≥ 2` is properly
list-colorable if `k` is even, some `#(L t) = 3`, or two palettes differ. -/
lemma cycle_choosable_fin3 {k : ℕ} (hk : 2 ≤ k) (L : Fin k → Finset (Fin 3))
    (hL : ∀ t, 2 ≤ #(L t))
    (hcond : k % 2 = 0 ∨ (∃ t, #(L t) = 3) ∨ (∃ t₁ t₂, L t₁ ≠ L t₂)) :
    ∃ col : Fin k → Fin 3, (∀ t, col t ∈ L t) ∧
      ∀ t : Fin k, col t ≠ col ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
  have hk1 : 1 ≤ k := by omega
  by_cases hall_eq : ∀ t : Fin k, L t = L ⟨0, hk1⟩
  · -- All palettes equal `L 0`.
    rcases hcond with heven | ⟨t, ht3⟩ | ⟨t₁, t₂, hne⟩
    · have h2 : 1 < #(L ⟨0, hk1⟩) := by have := hL ⟨0, hk1⟩; omega
      rcases Finset.one_lt_card.mp h2 with ⟨c₀, hc₀, c₁, hc₁, hc01⟩
      refine ⟨fun t => if t.1 % 2 = 0 then c₀ else c₁, ?_, ?_⟩
      · intro t; rw [hall_eq t]; dsimp only; split_ifs <;> assumption
      · intro t
        by_cases hlast : t.1 + 1 < k
        · have hmod : (t.1 + 1) % k = t.1 + 1 := Nat.mod_eq_of_lt hlast
          simp only [hmod]
          by_cases hp : t.1 % 2 = 0
          · have hp1 : (t.1 + 1) % 2 ≠ 0 := by omega
            simp [hp, hp1, hc01]
          · have hp1 : (t.1 + 1) % 2 = 0 := by omega
            simp [hp, hp1, hc01.symm]
        · have ht_eq : t.1 + 1 = k := by omega
          have hmod : (t.1 + 1) % k = 0 := by rw [ht_eq, Nat.mod_self]
          have hp : t.1 % 2 ≠ 0 := by omega
          simp [hmod, hp, hc01.symm]
    · -- `L 0` has size `3`, so `k` can be colored in `Fin 3` with 3 colors!
      have h3 : #(L ⟨0, hk1⟩) = 3 := by rw [← hall_eq t, ht3]
      rcases Finset.card_eq_three.mp h3 with ⟨c₀, c₁, c₂, h01, h02, h12, hL0⟩
      refine ⟨fun t => if t.1 = k - 1 then c₂ else if t.1 % 2 = 0 then c₀ else c₁, ?_, ?_⟩
      · intro t; rw [hall_eq t, hL0]; dsimp only; split_ifs <;> simp
      · intro t
        by_cases hlast : t.1 + 1 < k
        · have hmod : (t.1 + 1) % k = t.1 + 1 := Nat.mod_eq_of_lt hlast
          have htn : t.1 ≠ k - 1 := by omega
          simp only [hmod, htn, ite_false]
          by_cases hnext_last : t.1 + 1 = k - 1
          · simp only [hnext_last, ite_true]
            split_ifs <;> [exact h02; exact h12]
          · simp only [hnext_last, ite_false]
            by_cases hp : t.1 % 2 = 0
            · have hp1 : (t.1 + 1) % 2 ≠ 0 := by omega
              simp [hp, hp1, h01]
            · have hp1 : (t.1 + 1) % 2 = 0 := by omega
              simp [hp, hp1, h01.symm]
        · have ht_eq : t.1 = k - 1 := by omega
          have hnext0 : (⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, hk1⟩ := by
            apply Fin.ext
            have hk_eq : t.1 + 1 = k := by omega
            simp [hk_eq]
          have h0n : (0 : ℕ) ≠ k - 1 := by omega
          rw [hnext0]
          simp [ht_eq, h0n, h02.symm]
    · exact False.elim (hne ((hall_eq t₁).trans (hall_eq t₂).symm))
  · -- Not all `L t` are equal: find `r` with `L r ≠ L (next r)`!
    have hex_adj : ∃ r : Fin k, L r ≠ L ⟨(r.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      by_contra hcon
      push Not at hcon
      have hall : ∀ s : ℕ, (hs : s < k) → L ⟨s, hs⟩ = L ⟨0, hk1⟩ := by
        intro s hs
        induction s with
        | zero => rfl
        | succ s ih =>
          have hs_lt : s < k := by omega
          have hstep := hcon ⟨s, hs_lt⟩
          have hmod : (s + 1) % k = s + 1 := Nat.mod_eq_of_lt hs
          simpa [hmod, ih hs_lt] using hstep.symm
      exact hall_eq fun t => hall t.1 t.2
    rcases hex_adj with ⟨r, hLr⟩
    let rot : Fin k → Fin k := fun s => ⟨(r.1 + 1 + s.1) % k, Nat.mod_lt _ (by omega)⟩
    let L' : Fin k → Finset (Fin 3) := fun s => L (rot s)
    have hL' : ∀ s, 2 ≤ #(L' s) := fun s => hL (rot s)
    have hrot_last : rot ⟨k - 1, by omega⟩ = r := by
      apply Fin.ext
      have hsum : r.1 + 1 + (k - 1) = r.1 + k := by omega
      rw [show (rot ⟨k - 1, by omega⟩).1 = (r.1 + 1 + (k - 1)) % k from rfl, hsum,
        Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
    have hrot_zero : rot ⟨0, hk1⟩ = ⟨(r.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; simp [rot]
    have hex_c0 : ∃ c₀ ∈ L' ⟨0, hk1⟩, 2 ≤ #((L' ⟨k - 1, by omega⟩).erase c₀) := by
      have hlast_eq : L' ⟨k - 1, by omega⟩ = L r := congrArg L hrot_last
      rw [hlast_eq]
      by_cases hr3 : 3 ≤ #(L r)
      · have hpos0 : 0 < #(L' ⟨0, hk1⟩) := by have := hL' ⟨0, hk1⟩; omega
        rcases Finset.card_pos.mp hpos0 with ⟨c₀, hc₀⟩
        refine ⟨c₀, hc₀, ?_⟩
        by_cases hm : c₀ ∈ L r
        · rw [card_erase_of_mem hm]; omega
        · rw [erase_eq_of_notMem hm]; omega
      · have hr2 : #(L r) = 2 := by have := hL r; omega
        have hnot_sub : ¬ (L' ⟨0, hk1⟩ ⊆ L r) := by
          intro hsub
          have heq : L' ⟨0, hk1⟩ = L r :=
            eq_of_subset_of_card_le hsub (by rw [hr2]; exact hL' ⟨0, hk1⟩)
          exact hLr (by simpa [L', hrot_zero] using heq.symm)
        rcases Finset.not_subset.mp hnot_sub with ⟨c₀, hc₀, hc₀_not⟩
        refine ⟨c₀, hc₀, ?_⟩
        rw [erase_eq_of_notMem hc₀_not, hr2]
    rcases hex_c0 with ⟨c₀, hc₀, hlast2⟩
    rcases path_choosable_from hk1 L' hL' c₀ hc₀ (k - 2) (by omega) with
      ⟨col_p, h0, hmem_p, hadj_p⟩
    let lastIdx : Fin k := ⟨k - 1, by omega⟩
    let prevIdx : Fin k := ⟨k - 2, by omega⟩
    have hlast2' : 2 ≤ #((L' lastIdx).erase c₀) := hlast2
    have hpos_last : 0 < #(((L' lastIdx).erase c₀).erase (col_p prevIdx)) := by
      by_cases hp : col_p prevIdx ∈ (L' lastIdx).erase c₀
      · rw [card_erase_of_mem hp]; omega
      · rw [erase_eq_of_notMem hp]; omega
    rcases Finset.card_pos.mp hpos_last with ⟨clast, hclast⟩
    rcases mem_erase.mp hclast with ⟨hcl_prev, hcl1⟩
    rcases mem_erase.mp hcl1 with ⟨hcl_c0, hcl_mem⟩
    let col' : Fin k → Fin 3 := fun s => if s = lastIdx then clast else col_p s
    have hcol'_mem : ∀ s : Fin k, col' s ∈ L' s := by
      intro s
      by_cases hs : s = lastIdx
      · subst hs; simp [col', hcl_mem]
      · have hslt : s.1 ≤ k - 2 := by
          have hne : s.1 ≠ k - 1 := fun h => hs (Fin.ext h)
          omega
        simpa [col', hs] using hmem_p s.1 hslt
    have hcol'_adj : ∀ s : Fin k,
        col' s ≠ col' ⟨(s.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      intro s
      by_cases hs_last : s.1 = k - 1
      · have hs_eq : s = lastIdx := Fin.ext hs_last
        have h0_ne : (⟨0, hk1⟩ : Fin k) ≠ lastIdx := fun h => by
          have := congrArg Fin.val h; dsimp [lastIdx] at this; omega
        have hnext0 : (⟨(s.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, hk1⟩ := by
          apply Fin.ext
          have hk_eq : s.1 + 1 = k := by omega
          simp [hk_eq]
        rw [hnext0, hs_eq]
        simp [col', h0_ne, h0, hcl_c0]
      · have hs_ne : s ≠ lastIdx := fun h => hs_last (congrArg Fin.val h)
        have hmod : (s.1 + 1) % k = s.1 + 1 := Nat.mod_eq_of_lt (by omega)
        by_cases hs_prev : s.1 = k - 2
        · have hs_p : s = prevIdx := Fin.ext hs_prev
          have hnext_l : (⟨(s.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = lastIdx :=
            Fin.ext (by dsimp [lastIdx]; omega)
          have hp_ne : prevIdx ≠ lastIdx := fun h => by
            have := congrArg Fin.val h; dsimp [prevIdx, lastIdx] at this; omega
          rw [hnext_l, hs_p]
          simp [col', hp_ne, hcl_prev.symm]
        · have hs1_ne : (⟨(s.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ≠ lastIdx := by
            intro h; have := congrArg Fin.val h; dsimp [lastIdx] at this; omega
          have hadj := hadj_p s.1 (by omega)
          have heq1 : (⟨s.1, by omega⟩ : Fin k) = s := Fin.ext rfl
          have heq2 : (⟨s.1 + 1, by omega⟩ : Fin k) =
              ⟨(s.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod.symm
          rw [heq1, heq2] at hadj
          simpa [col', hs_ne, hs1_ne] using hadj
    let sh : ℕ := (r.1 + 1) % k
    have hsh_lt : sh < k := Nat.mod_lt _ (by omega)
    let invRot : Fin k → Fin k := fun t => ⟨(t.1 + k - sh) % k, Nat.mod_lt _ (by omega)⟩
    have hrot_inv : ∀ t : Fin k, rot (invRot t) = t := by
      intro t
      apply Fin.ext
      dsimp [rot, invRot]
      calc (r.1 + 1 + (t.1 + k - sh) % k) % k
          = ((r.1 + 1) % k + ((t.1 + k - sh) % k) % k) % k := by rw [← Nat.add_mod]
        _ = (sh + (t.1 + k - sh) % k) % k := by rw [Nat.mod_mod]
        _ = (sh % k + (t.1 + k - sh) % k) % k := by rw [Nat.mod_eq_of_lt hsh_lt]
        _ = (sh + (t.1 + k - sh)) % k := by rw [← Nat.add_mod]
        _ = (t.1 + k) % k := by congr 1; omega
        _ = t.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
    have hrot_inj : Function.Injective rot := by
      intro s₁ s₂ h
      have hval : (r.1 + 1 + s₁.1) % k = (r.1 + 1 + s₂.1) % k := congrArg Fin.val h
      apply Fin.ext
      have hs1 := s₁.2; have hs2 := s₂.2; have hr_lt := r.2
      have hq1 : (r.1 + 1 + s₁.1) % k = r.1 + 1 + s₁.1 ∨
          (r.1 + 1 + s₁.1) % k + k = r.1 + 1 + s₁.1 := by
        by_cases hlt1 : r.1 + 1 + s₁.1 < k
        · exact Or.inl (Nat.mod_eq_of_lt hlt1)
        · right
          have hsub : (r.1 + 1 + s₁.1 - k) < k := by omega
          have hm := Nat.mod_eq_sub_mod (by omega : k ≤ r.1 + 1 + s₁.1)
          rw [Nat.mod_eq_of_lt hsub] at hm; omega
      have hq2 : (r.1 + 1 + s₂.1) % k = r.1 + 1 + s₂.1 ∨
          (r.1 + 1 + s₂.1) % k + k = r.1 + 1 + s₂.1 := by
        by_cases hlt2 : r.1 + 1 + s₂.1 < k
        · exact Or.inl (Nat.mod_eq_of_lt hlt2)
        · right
          have hsub : (r.1 + 1 + s₂.1 - k) < k := by omega
          have hm := Nat.mod_eq_sub_mod (by omega : k ≤ r.1 + 1 + s₂.1)
          rw [Nat.mod_eq_of_lt hsub] at hm; omega
      have hm1 : (r.1 + 1 + s₁.1) % k < k := Nat.mod_lt _ (by omega)
      rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2 <;> omega
    have hinv_next : ∀ t : Fin k,
        invRot ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ =
          ⟨((invRot t).1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      intro t
      apply hrot_inj
      rw [hrot_inv]
      apply Fin.ext
      dsimp [rot]
      symm
      calc (r.1 + 1 + ((invRot t).1 + 1) % k) % k
          = ((r.1 + 1) % k + (((invRot t).1 + 1) % k) % k) % k := by rw [← Nat.add_mod]
        _ = ((r.1 + 1) % k + ((invRot t).1 + 1) % k) % k := by rw [Nat.mod_mod]
        _ = (r.1 + 1 + ((invRot t).1 + 1)) % k := by rw [← Nat.add_mod]
        _ = ((r.1 + 1 + (invRot t).1) + 1) % k := by rw [← Nat.add_assoc]
        _ = (((r.1 + 1 + (invRot t).1) % k) + 1 % k) % k := by rw [← Nat.add_mod]
        _ = ((rot (invRot t)).1 + 1 % k) % k := rfl
        _ = (t.1 + 1 % k) % k := by rw [hrot_inv t]
        _ = (t.1 % k + 1 % k) % k := by rw [Nat.mod_eq_of_lt t.2]
        _ = (t.1 + 1) % k := by rw [← Nat.add_mod]
    refine ⟨fun t => col' (invRot t), ?_, ?_⟩
    · intro t
      have hm := hcol'_mem (invRot t)
      simpa [L', hrot_inv t] using hm
    · intro t
      dsimp only
      rw [hinv_next t]
      exact hcol'_adj (invRot t)

/-! ### Section 6b: Reverse-BFS `Fin 3`-Coloring and Hall `D ≤ 4` Hypergraph 3-Coloring -/

inductive HasWalkLen {W : Type*} (adj : W → W → Prop) : ℕ → W → W → Prop
  | zero (u : W) : HasWalkLen adj 0 u u
  | succ {d : ℕ} {u v w : W} : adj u v → HasWalkLen adj d v w → HasWalkLen adj (d + 1) u w

lemma walk_hasWalkLen {W : Type*} {H : SimpleGraph W} {u w : W} (p : H.Walk u w) :
    ∃ d, HasWalkLen H.Adj d u w := by
  induction p with
  | nil => exact ⟨0, .zero _⟩
  | cons hadj _ ih => rcases ih with ⟨d, hd⟩; exact ⟨d + 1, .succ hadj hd⟩

lemma reachable_iff_exists_hasWalkLen {W : Type*} (H : SimpleGraph W) (u w : W) :
    H.Reachable u w ↔ ∃ d, HasWalkLen H.Adj d u w := by
  constructor
  · intro hr; exact hr.elim walk_hasWalkLen
  · rintro ⟨d, hd⟩
    induction hd with
    | zero => exact .rfl
    | succ hadj _ ih => exact hadj.reachable.trans ih

/-- Reverse-BFS 3-coloring: any finite graph `H` with `Δ(H) ≤ 3` in which every vertex reaches
a vertex of degree `≤ 2` admits a proper `Fin 3` vertex coloring. -/
lemma three_color_of_deg_le_three_and_exists_deg_le_two {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hdeg : ∀ w : W, H.degree w ≤ 3)
    (hreach : ∀ w : W, ∃ r : W, H.Reachable w r ∧ H.degree r ≤ 2) :
    ∃ col : W → Fin 3, ∀ u v : W, H.Adj u v → col u ≠ col v := by
  classical
  have hex : ∀ w : W, ∃ d, ∃ r : W, HasWalkLen H.Adj d w r ∧ H.degree r ≤ 2 := by
    intro w
    rcases hreach w with ⟨r, hr, hdr⟩
    rcases (reachable_iff_exists_hasWalkLen H w r).mp hr with ⟨d, hd⟩
    exact ⟨d, r, hd, hdr⟩
  let dist : W → ℕ := fun w => Nat.find (hex w)
  have hdist_zero : ∀ w : W, dist w = 0 → H.degree w ≤ 2 := by
    intro w hw
    have hspec : ∃ r, HasWalkLen H.Adj (dist w) w r ∧ H.degree r ≤ 2 := Nat.find_spec (hex w)
    rw [hw] at hspec
    rcases hspec with ⟨r, h0, hdr⟩
    cases h0
    exact hdr
  have hdist_succ : ∀ w : W, ∀ d : ℕ, dist w = d + 1 → ∃ v : W, H.Adj w v ∧ dist v ≤ d := by
    intro w d hw
    have hspec : ∃ r, HasWalkLen H.Adj (dist w) w r ∧ H.degree r ≤ 2 := Nat.find_spec (hex w)
    rw [hw] at hspec
    rcases hspec with ⟨r, hstep, hdr⟩
    cases hstep with
    | succ hadj hp =>
      exact ⟨_, hadj, Nat.find_min' (hex _) ⟨r, hp, hdr⟩⟩
  let maxD : ℕ := univ.sup dist
  have h_down : ∀ t : ℕ, ∃ col : W → Fin 3,
      ∀ u ∈ univ.filter (fun w => maxD + 1 - t ≤ dist w),
      ∀ v ∈ univ.filter (fun w => maxD + 1 - t ≤ dist w),
      H.Adj u v → col u ≠ col v := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun _ => 0, fun u hu => ?_⟩
      have hle : dist u ≤ maxD := le_sup (mem_univ u)
      have hge : maxD + 1 ≤ dist u := (mem_filter.mp hu).2
      omega
    | succ t ih =>
      rcases ih with ⟨col, hcol⟩
      set S := univ.filter fun w : W => maxD + 1 - t ≤ dist w
      set U := univ.filter fun w : W => maxD + 1 - (t + 1) ≤ dist w
      set T := U \ S
      have hSU : S ⊆ U := by
        intro w hw; exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hw).2; omega⟩
      have hunion : S ∪ T = U := union_sdiff_of_subset hSU
      have hdegT : ∀ w ∈ T, #((S ∪ T).filter (H.Adj w)) < 3 := by
        rw [hunion]
        intro w hw
        rcases mem_sdiff.mp hw with ⟨hwU, hwS⟩
        have hge : maxD + 1 - (t + 1) ≤ dist w := (mem_filter.mp hwU).2
        have hlt : dist w < maxD + 1 - t := by
          by_contra hnot; exact hwS (mem_filter.mpr ⟨mem_univ _, by omega⟩)
        cases hdw : dist w with
        | zero =>
          have hd2 : H.degree w ≤ 2 := hdist_zero w hdw
          have hsub : U.filter (H.Adj w) ⊆ H.neighborFinset w := by
            intro x hx; exact (H.mem_neighborFinset w x).mpr (mem_filter.mp hx).2
          exact ((card_le_card hsub).trans (by simpa using hd2)).trans_lt (by omega)
        | succ d =>
          rcases hdist_succ w d hdw with ⟨v, hadj_wv, hdv⟩
          have hv_notU : v ∉ U := by
            intro hvU; have := (mem_filter.mp hvU).2; omega
          have hv_nb : v ∈ H.neighborFinset w := (H.mem_neighborFinset w v).mpr hadj_wv
          have hsub : U.filter (H.Adj w) ⊆ (H.neighborFinset w).erase v := by
            intro x hx
            rcases mem_filter.mp hx with ⟨hxU, hwx⟩
            exact mem_erase.mpr ⟨fun hxv => hv_notU (hxv ▸ hxU),
              (H.mem_neighborFinset w x).mpr hwx⟩
          have hc_er : #((H.neighborFinset w).erase v) ≤ 2 := by
            rw [card_erase_of_mem hv_nb, SimpleGraph.card_neighborFinset_eq_degree]
            have := hdeg w; omega
          exact ((card_le_card hsub).trans hc_er).trans_lt (by omega)
      rcases greedy_extend_set H.Adj (fun x hx => H.ne_of_adj hx rfl) (fun _ _ h => h.symm)
        S T disjoint_sdiff_self_right col hcol hdegT with ⟨col', _, hcol'⟩
      rw [hunion] at hcol'
      exact ⟨col', hcol'⟩
  rcases h_down (maxD + 1) with ⟨col, hcol⟩
  refine ⟨col, fun u v huv => hcol u ?_ v ?_ huv⟩ <;> simp

lemma sum_card_filter_comm {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (A : Finset X) (B : Finset Y) (rel : X → Y → Prop) [DecidableRel rel] :
    ∑ x ∈ A, #(B.filter (rel x)) = ∑ y ∈ B, #(A.filter fun x => rel x y) := by
  simp_rw [card_eq_sum_ones, sum_filter]
  exact Finset.sum_comm

/-! ### Section 6c: Least Period `minPeriod` and Odd-Periodic Vertex Potential -/

lemma iterOpt_eq_none_of_none {X : Type*} (f : X → Option X) {a d : ℕ} {x : X}
    (h : iterOpt f a x = none) (hle : a ≤ d) : iterOpt f d x = none := by
  have hadd : a + (d - a) = d := Nat.add_sub_of_le hle
  rw [← hadd, iterOpt_add, h]
  rfl

/-- Least positive period of `x` under `f : X → Option X` (`0` if not periodic). -/
noncomputable def minPeriod {X : Type*} (f : X → Option X) (x : X) : ℕ :=
  by classical exact if h : isPeriodic f x then Nat.find h else 0

lemma minPeriod_spec {X : Type*} {f : X → Option X} {x : X} (hx : isPeriodic f x) :
    1 ≤ minPeriod f x ∧ iterOpt f (minPeriod f x) x = some x := by
  classical
  unfold minPeriod
  split_ifs
  exact Nat.find_spec hx

lemma minPeriod_min {X : Type*} {f : X → Option X} {x : X} (hx : isPeriodic f x)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : iterOpt f k x = some x) : minPeriod f x ≤ k := by
  classical
  unfold minPeriod
  split_ifs
  exact Nat.find_min' hx ⟨hk1, hk⟩

lemma minPeriod_le_card {X : Type*} [Fintype X] {f : X → Option X} {x : X}
    (hx : isPeriodic f x) : minPeriod f x ≤ Fintype.card X := by
  classical
  rcases minPeriod_spec hx with ⟨hk1, hkx⟩
  set k := minPeriod f x
  by_contra hgt
  have hlt_card : Fintype.card X < k := by omega
  have hsome : ∀ j : Fin k, ∃ y, iterOpt f j.1 x = some y := by
    intro j
    cases hj : iterOpt f j.1 x with
    | none =>
      have hkn := iterOpt_eq_none_of_none f hj (le_of_lt j.2)
      rw [hkx] at hkn; cases hkn
    | some y => exact ⟨y, rfl⟩
  let g : Fin k → X := fun j => (hsome j).choose
  have hc_lt : Fintype.card X < Fintype.card (Fin k) := by simpa using hlt_card
  rcases Fintype.exists_ne_map_eq_of_card_lt g hc_lt with ⟨j₁, j₂, hne, hgeq⟩
  wlog h12 : j₁ < j₂ generalizing j₁ j₂
  · exact this j₂ j₁ hne.symm hgeq.symm (lt_of_le_of_ne (le_of_not_gt h12) hne.symm)
  let d := j₂.1 - j₁.1
  have hd_pos : 1 ≤ d := by omega
  have hk_rem : 1 ≤ k - d ∧ k - d < k := by have := j₂.2; omega
  have hj1 : iterOpt f j₁.1 x = some (g j₁) := (hsome j₁).choose_spec
  have hj2 : iterOpt f j₂.1 x = some (g j₂) := (hsome j₂).choose_spec
  have hloop_d : iterOpt f d (g j₁) = some (g j₁) := by
    have hadd : j₁.1 + d = j₂.1 := Nat.add_sub_of_le (le_of_lt h12)
    have step := iterOpt_add f j₁.1 d x
    rw [hadd, hj2, hj1] at step
    change some (g j₂) = iterOpt f d (g j₁) at step
    rw [← hgeq] at step
    exact step.symm
  have hshort : iterOpt f (k - d) x = some x := by
    have hsplit1 : j₁.1 + d + (k - j₂.1) = k := by have := j₂.2; omega
    have hsplit2 : j₁.1 + (k - j₂.1) = k - d := by have := j₂.2; omega
    have hk_eq := hkx
    rw [← hsplit1, iterOpt_add f (j₁.1 + d) (k - j₂.1) x, iterOpt_add f j₁.1 d x, hj1] at hk_eq
    change (iterOpt f d (g j₁)).bind (iterOpt f (k - j₂.1)) = some x at hk_eq
    rw [hloop_d] at hk_eq
    change iterOpt f (k - j₂.1) (g j₁) = some x at hk_eq
    rw [← hsplit2, iterOpt_add f j₁.1 (k - j₂.1) x, hj1]
    exact hk_eq
  have hle := minPeriod_min hx hk_rem.1 hshort
  omega

lemma iterOpt_ne_of_lt_minPeriod {X : Type*} {f : X → Option X} {x : X} (hx : isPeriodic f x)
    {s₁ s₂ : ℕ} (h12 : s₁ < s₂) (hs2 : s₂ < minPeriod f x) :
    iterOpt f s₁ x ≠ iterOpt f s₂ x := by
  intro heq
  rcases minPeriod_spec hx with ⟨_, hkx⟩
  set k := minPeriod f x
  have hs1 : s₁ < k := lt_trans h12 hs2
  cases hs1_v : iterOpt f s₁ x with
  | none =>
    have hkn := iterOpt_eq_none_of_none f hs1_v (le_of_lt hs1)
    rw [hkx] at hkn; cases hkn
  | some y =>
    have hs2_v : iterOpt f s₂ x = some y := heq.symm.trans hs1_v
    let d := s₂ - s₁
    have hloop : iterOpt f d y = some y := by
      have hadd : s₁ + d = s₂ := Nat.add_sub_of_le (le_of_lt h12)
      have step := iterOpt_add f s₁ d x
      rw [hadd, hs2_v, hs1_v] at step
      exact step.symm
    have hshort : iterOpt f (k - d) x = some x := by
      have hsplit1 : s₁ + d + (k - s₂) = k := by omega
      have hsplit2 : s₁ + (k - s₂) = k - d := by omega
      have hk_eq := hkx
      rw [← hsplit1, iterOpt_add f (s₁ + d) (k - s₂) x, iterOpt_add f s₁ d x, hs1_v] at hk_eq
      change (iterOpt f d y).bind (iterOpt f (k - s₂)) = some x at hk_eq
      rw [hloop] at hk_eq
      change iterOpt f (k - s₂) y = some x at hk_eq
      rw [← hsplit2, iterOpt_add f s₁ (k - s₂) x, hs1_v]
      exact hk_eq
    have hle := minPeriod_min hx (by omega) hshort
    omega

lemma iterOpt_injOn_lt_minPeriod {X : Type*} {f : X → Option X} {x : X} (hx : isPeriodic f x)
    {s₁ s₂ : ℕ} (hs1 : s₁ < minPeriod f x) (hs2 : s₂ < minPeriod f x)
    (heq : iterOpt f s₁ x = iterOpt f s₂ x) : s₁ = s₂ := by
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · exact False.elim (iterOpt_ne_of_lt_minPeriod hx hlt hs2 heq)
  · rfl
  · exact False.elim (iterOpt_ne_of_lt_minPeriod hx hgt hs1 heq.symm)

lemma minPeriod_step_eq {X : Type*} {f : X → Option X} {u x : X}
    (hu : isPeriodic f u) (hfu : f u = some x) : minPeriod f x = minPeriod f u := by
  have hx : isPeriodic f x := isPeriodic_next hu hfu
  have hle1 : minPeriod f x ≤ minPeriod f u := by
    rcases minPeriod_spec hu with ⟨hk1, hku⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : minPeriod f u ≠ 0) with ⟨m, hm⟩
    rw [Nat.succ_eq_add_one] at hm
    have hmx : iterOpt f m x = some u := by rw [hm] at hku; simpa [iterOpt, hfu] using hku
    have hkx : iterOpt f (minPeriod f u) x = some x := by
      rw [hm, iterOpt_add f m 1 x, hmx]
      exact (iterOpt_one f u).trans hfu
    exact minPeriod_min hx hk1 hkx
  have hle2 : minPeriod f u ≤ minPeriod f x := by
    rcases minPeriod_spec hx with ⟨hk1, hkx⟩
    have step : iterOpt f (minPeriod f x + 1) u = some x := by
      rw [Nat.add_comm, iterOpt_add f 1 (minPeriod f x) u, iterOpt_one, hfu]
      exact hkx
    rw [iterOpt_add f (minPeriod f x) 1 u] at step
    cases hmu : iterOpt f (minPeriod f x) u with
    | none => rw [hmu] at step; cases step
    | some w =>
      rw [hmu] at step
      have hfw : f w = some x := (iterOpt_one f w).symm.trans step
      have hw_per : isPeriodic f w := by
        have hiter_per : ∀ s : ℕ, ∀ z : X, iterOpt f s u = some z → isPeriodic f z := by
          intro s
          induction s with
          | zero => intro z hz; exact (Option.some.inj hz.symm) ▸ hu
          | succ s ih =>
            intro z hz
            rw [iterOpt_add f s 1 u] at hz
            cases hsu : iterOpt f s u with
            | none => rw [hsu] at hz; cases hz
            | some z' =>
              rw [hsu] at hz
              exact isPeriodic_next (ih z' hsu) ((iterOpt_one f z').symm.trans hz)
        exact hiter_per (minPeriod f x) w hmu
      have hwu : w = u := isPeriodic_pred_unique hw_per hu hfw hfu
      subst hwu
      exact minPeriod_min hu hk1 hmu
  omega

lemma isPeriodic_parent_isSome {X : Type*} {f : X → Option X} {x : X}
    (hx : isPeriodic f x) : ∃ p, f x = some p := by
  rcases hx with ⟨k, hk1, hkx⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  cases hfx : f x with
  | none => simp [iterOpt, hfx] at hkx
  | some p => exact ⟨p, rfl⟩

lemma minPeriod_ge_two_of_ne_self {X : Type*} {f : X → Option X}
    (hne : ∀ x, f x ≠ some x) {x : X} (hx : isPeriodic f x) : 2 ≤ minPeriod f x := by
  rcases minPeriod_spec hx with ⟨hk1, hkx⟩
  by_contra hlt
  have hk_eq : minPeriod f x = 1 := by omega
  rw [hk_eq, iterOpt_one] at hkx
  exact hne x hkx

/-- HYZ Lemma 2.5 decomposition at any `a : lonelyA R φ i` with `parentA R φ i a = some p`:
the 3 incident edges of `a.1` are `{lonelyEdge a, e_n, e_out}` where `e_n.1.2 = (lonelyEdge p).1.2`,
`φ e_n = φ e_out ≠ i`, `e_out.1.2` is outside all lonely `B`-endpoints of bucket `i`, and any
`i`-edge touching `e_out.1.2` has a Type-1 left endpoint. -/
lemma lonelyA_parent_triple {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ)
    {i : Fin q} {a p : lonelyA R φ i} (hp : parentA R φ i a = some p) :
    ∃ e_n e_out : bipEdges R,
      lonelyEdge a ≠ e_n ∧ lonelyEdge a ≠ e_out ∧ e_n ≠ e_out ∧
      incEdges R a.1 = {lonelyEdge a, e_n, e_out} ∧
      e_n.1.2 = (lonelyEdge p).1.2 ∧
      φ e_n = φ e_out ∧ φ e_out ≠ i ∧
      (∀ u : lonelyA R φ i, (lonelyEdge u).1.2 ≠ e_out.1.2) ∧
      (∀ g : bipEdges R, φ g = i → g.1.2 = e_out.1.2 → g.1.1 ∈ type1Verts R φ) := by
  rcases (parentA_eq_some_iff hA3 hφ hmax).mp hp with ⟨hpa, hr⟩
  let e₀ := lonelyEdge a
  let e_n : bipEdges R := ⟨(a.1, (lonelyEdge p).1.2), mem_bipEdges.mpr hr⟩
  have he0_inc : e₀ ∈ incEdges R a.1 := mem_incEdges.mpr (lonelyEdge_fst a)
  have hen_inc : e_n ∈ incEdges R a.1 := mem_incEdges.mpr rfl
  have he0n : e₀ ≠ e_n := fun h => by
    have hb : e₀.1.2 = e_n.1.2 := congrArg (fun x : bipEdges R => x.1.2) h
    exact hpa (lonelyEdge_snd_injective hφ hb.symm)
  have hen_er : e_n ∈ (incEdges R a.1).erase e₀ := mem_erase.mpr ⟨he0n.symm, hen_inc⟩
  have hcard1 : #(((incEdges R a.1).erase e₀).erase e_n) = 1 := by
    rw [card_erase_of_mem hen_er, card_erase_of_mem he0_inc, card_incEdges, hA3 a.1]
  rcases Finset.card_eq_one.mp hcard1 with ⟨e_out, he_out_eq⟩
  have heo_mem : e_out ∈ ((incEdges R a.1).erase e₀).erase e_n :=
    he_out_eq ▸ mem_singleton_self e_out
  rcases mem_erase.mp heo_mem with ⟨heo_n, heo_mem'⟩
  rcases mem_erase.mp heo_mem' with ⟨heo_0, heo_inc⟩
  have hinc_a : incEdges R a.1 = {e₀, e_n, e_out} := by
    rw [← insert_erase he0_inc, ← insert_erase hen_er, he_out_eq]
  have hen_ni : φ e_n ≠ i := fun h => he0n.symm (lonelyEdge_eq_of_mem_incEdges a hen_inc h)
  have heo_ni : φ e_out ≠ i := fun h => heo_0 (lonelyEdge_eq_of_mem_incEdges a heo_inc h)
  have hcol_eq : φ e_n = φ e_out := by
    have ht2 : #((incEdges R a.1).image φ) = 2 := mem_type2Verts.mp (mem_filter.mp a.2).2.1
    rw [hinc_a, image_triple, lonelyEdge_color a, card_triple_eq_two] at ht2
    rcases ht2 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, _, h3⟩
    · exact False.elim (hen_ni h1)
    · exact False.elim (heo_ni h2)
    · exact h3
  refine ⟨e_n, e_out, he0n, heo_0.symm, heo_n.symm, hinc_a, rfl, hcol_eq, heo_ni, ?_, ?_⟩
  · intro u hu_eq
    have hao_fst : e_out.1.1 = a.1 := mem_incEdges.mp heo_inc
    by_cases hua : u = a
    · subst hua
      exact heo_0.symm (Subtype.ext (Prod.ext ((lonelyEdge_fst u).trans hao_fst.symm) hu_eq))
    · have hro : R a.1 (lonelyEdge u).1.2 := by
        rw [hu_eq, ← hao_fst]; exact mem_bipEdges.mp e_out.2
      have hpu : parentA R φ i a = some u := (parentA_eq_some_iff hA3 hφ hmax).mpr ⟨hua, hro⟩
      have hup : u = p := Option.some.inj (hpu.symm.trans hp)
      subst hup
      exact heo_n.symm (Subtype.ext (Prod.ext hao_fst.symm hu_eq))
  · intro g hgi hgb
    rcases two_swap_exclusion (f₁ := lonelyEdge p) (f₂ := g) hφ hmax hinc_a
        he0n heo_0.symm heo_n.symm (lonelyEdge_color a) hen_ni rfl hgb
        (lonelyEdge_color p) hgi with hp1 | hg1
    · rw [lonelyEdge_fst p, mem_type1Verts] at hp1
      have ht2 := mem_type2Verts.mp (mem_filter.mp p.2).2.1
      omega
    · exact hg1

/-! ### Section 7a: Hall SDR Reduction from `D ≤ 4` 3-Uniform Hypergraphs to `Δ ≤ 3` Pair-Graphs -/

/-- Pair-degree of vertex `w` when each 3-uniform hyperedge `j` omits `om j ∈ E j`. -/
def pairDeg {W J : Type*} [Fintype J] [DecidableEq W] (E : J → Finset W)
    (om : J → W) (w : W) : ℕ :=
  #(univ.filter fun j : J => w ∈ (E j).erase (om j))

/-- Valid omitted-vertex choice leaving pair-degree at most `3` at every vertex. -/
def IsValidOm {W J : Type*} [Fintype J] [DecidableEq W] (E : J → Finset W)
    (om : J → W) : Prop :=
  (∀ j : J, om j ∈ E j) ∧ (∀ w : W, pairDeg E om w ≤ 3)

/-- By `Finset.all_card_le_biUnion_card_iff_existsInjective'` (`Mathlib.Combinatorics.Hall.Finite`),
every 3-uniform hypergraph of maximum degree at most `4` admits a valid omitted-vertex map `om`
leaving maximum pair-degree at most `3`. -/
lemma exists_isValidOm_of_deg_le_four {W J : Type*} [Fintype W] [DecidableEq W]
    [Fintype J] [DecidableEq J] (E : J → Finset W)
    (hE3 : ∀ j : J, #(E j) = 3)
    (hD4 : ∀ w : W, #(univ.filter fun j : J => w ∈ E j) ≤ 4) :
    ∃ om : J → W, IsValidOm E om := by
  classical
  let W4 := {w : W // #(univ.filter fun j : J => w ∈ E j) = 4}
  let t : W4 → Finset J := fun u => univ.filter fun j : J => u.1 ∈ E j
  have hHall : ∀ s : Finset W4, #s ≤ #(s.biUnion t) := by
    intro s
    set T := s.biUnion t
    have h1 : 4 * #s = ∑ u ∈ s, #(T.filter fun j : J => u.1 ∈ E j) := by
      have h_each : ∀ u ∈ s, #(T.filter fun j : J => u.1 ∈ E j) = 4 := by
        intro u hu
        have hsub : T.filter (fun j : J => u.1 ∈ E j) = univ.filter (fun j : J => u.1 ∈ E j) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
          intro hmem
          exact mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨mem_univ _, hmem⟩⟩
        rw [hsub, u.2]
      rw [Finset.sum_congr rfl h_each, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ j ∈ T, #(s.filter fun u : W4 => u.1 ∈ E j) ≤ 3 * #T := by
      have h_each : ∀ j ∈ T, #(s.filter fun u : W4 => u.1 ∈ E j) ≤ 3 := by
        intro j _
        have hinj : Set.InjOn (fun u : W4 => u.1) ↑(s.filter fun u : W4 => u.1 ∈ E j) :=
          fun _ _ _ _ h => Subtype.ext h
        rw [← card_image_of_injOn hinj]
        refine (card_le_card ?_).trans (hE3 j).le
        intro w hw
        rcases mem_image.mp hw with ⟨u, hu, rfl⟩
        exact (mem_filter.mp hu).2
      calc ∑ j ∈ T, #(s.filter fun u : W4 => u.1 ∈ E j)
          ≤ ∑ _ ∈ T, 3 := Finset.sum_le_sum h_each
        _ = 3 * #T := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hcomm := sum_card_filter_comm s T (fun (u : W4) (j : J) => u.1 ∈ E j)
    omega
  rcases (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall with ⟨f, hfinj, hft⟩
  have hne : ∀ j : J, ∃ x : W, x ∈ E j := fun j => Finset.card_pos.mp (by rw [hE3 j]; omega)
  let om : J → W := fun j =>
    if h : ∃ u : W4, f u = j then h.choose.1 else (hne j).choose
  refine ⟨om, ?_, ?_⟩
  · intro j
    change (if h : ∃ u : W4, f u = j then h.choose.1 else (hne j).choose) ∈ E j
    split_ifs with h
    · have hmem : h.choose.1 ∈ E (f h.choose) := (mem_filter.mp (hft h.choose)).2
      rwa [h.choose_spec] at hmem
    · exact (hne j).choose_spec
  · intro w
    by_cases hw4 : #(univ.filter fun j : J => w ∈ E j) = 4
    · let u : W4 := ⟨w, hw4⟩
      have hom_fu : om (f u) = w := by
        change (if h : ∃ u' : W4, f u' = f u then h.choose.1 else (hne (f u)).choose) = w
        split_ifs with h
        · exact congrArg Subtype.val (hfinj h.choose_spec)
        · exact False.elim (h ⟨u, rfl⟩)
      have hfu_mem : f u ∈ univ.filter (fun j : J => w ∈ E j) := hft u
      have hsub : (univ.filter fun j : J => w ∈ (E j).erase (om j)) ⊆
          (univ.filter fun j : J => w ∈ E j).erase (f u) := by
        intro j hj
        have hw_er : w ∈ (E j).erase (om j) := (mem_filter.mp hj).2
        rcases mem_erase.mp hw_er with ⟨hw_ne, hw_in⟩
        refine mem_erase.mpr ⟨fun hjeq => hw_ne (hjeq ▸ hom_fu.symm), ?_⟩
        exact mem_filter.mpr ⟨mem_univ _, hw_in⟩
      calc pairDeg E om w
          ≤ #((univ.filter fun j : J => w ∈ E j).erase (f u)) := card_le_card hsub
        _ = 3 := by rw [card_erase_of_mem hfu_mem, hw4]
    · have hle3 : #(univ.filter fun j : J => w ∈ E j) ≤ 3 := by have := hD4 w; omega
      have hsub : (univ.filter fun j : J => w ∈ (E j).erase (om j)) ⊆
          univ.filter (fun j : J => w ∈ E j) := by
        intro j hj
        exact mem_filter.mpr ⟨mem_univ _, erase_subset _ _ (mem_filter.mp hj).2⟩
      exact (card_le_card hsub).trans hle3

/-- Pair-graph on `W` formed by the residual 2-element pairs `(E j).erase (om j)`. -/
def pairGraph {W J : Type*} [DecidableEq W] (E : J → Finset W) (om : J → W) :
    SimpleGraph W where
  Adj u v := u ≠ v ∧ ∃ j : J, u ∈ (E j).erase (om j) ∧ v ∈ (E j).erase (om j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨j, hu, hv⟩ := h.2; ⟨j, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma pairGraph_degree_le_pairDeg {W J : Type*} [Fintype W] [DecidableEq W] [Fintype J]
    (E : J → Finset W) (om : J → W) [DecidableRel (pairGraph E om).Adj]
    (hE3 : ∀ j : J, #(E j) = 3) (hom : ∀ j : J, om j ∈ E j) (w : W) :
    (pairGraph E om).degree w ≤ pairDeg E om w := by
  classical
  let s := ((pairGraph E om).neighborFinset w).attach
  have hex : ∀ v : {x // x ∈ (pairGraph E om).neighborFinset w},
      w ≠ v.1 ∧ ∃ j : J, w ∈ (E j).erase (om j) ∧ v.1 ∈ (E j).erase (om j) :=
    fun v => ((pairGraph E om).mem_neighborFinset w v.1).mp v.2
  let pickJ : {x // x ∈ (pairGraph E om).neighborFinset w} → J := fun v => (hex v).2.choose
  have hpick_inj : Function.Injective pickJ := by
    intro v₁ v₂ heq
    by_contra hne
    have hv_ne : v₁.1 ≠ v₂.1 := fun h => hne (Subtype.ext h)
    set j := pickJ v₁
    have hj1 : w ∈ (E j).erase (om j) ∧ v₁.1 ∈ (E j).erase (om j) := (hex v₁).2.choose_spec
    have hj2 : w ∈ (E (pickJ v₂)).erase (om (pickJ v₂)) ∧
        v₂.1 ∈ (E (pickJ v₂)).erase (om (pickJ v₂)) := (hex v₂).2.choose_spec
    rw [← heq] at hj2
    have hc2 : #((E j).erase (om j)) = 2 := by rw [card_erase_of_mem (hom j), hE3 j]
    have hsub : ({w, v₁.1, v₂.1} : Finset W) ⊆ (E j).erase (om j) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hj1.1
      · rcases mem_insert.mp hx with rfl | hx
        · exact hj1.2
        · exact (mem_singleton.mp hx) ▸ hj2.2
    have hc3 : #({w, v₁.1, v₂.1} : Finset W) = 3 := by
      simp [(hex v₁).1, (hex v₂).1, hv_ne]
    have hle := card_le_card hsub
    omega
  have hsub_j : s.image pickJ ⊆ univ.filter (fun j : J => w ∈ (E j).erase (om j)) := by
    intro j hj
    rcases mem_image.mp hj with ⟨v, _, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, (hex v).2.choose_spec.1⟩
  calc (pairGraph E om).degree w
      = #s := by simp [s]
    _ = #(s.image pickJ) := (card_image_of_injective s hpick_inj).symm
    _ ≤ pairDeg E om w := card_le_card hsub_j

lemma three_color_hypergraph_of_validOm_reach {W J : Type*} [Fintype W] [DecidableEq W]
    [Fintype J] (E : J → Finset W) (hE3 : ∀ j : J, #(E j) = 3)
    {om : J → W} (hom : IsValidOm E om) [DecidableRel (pairGraph E om).Adj]
    (hreach : ∀ w : W, ∃ r : W, (pairGraph E om).Reachable w r ∧
      (pairGraph E om).degree r ≤ 2) :
    ∃ col : W → Fin 3, ∀ j : J, ∃ u ∈ E j, ∃ v ∈ E j, col u ≠ col v := by
  have hdeg3 : ∀ w : W, (pairGraph E om).degree w ≤ 3 :=
    fun w => (pairGraph_degree_le_pairDeg E om hE3 hom.1 w).trans (hom.2 w)
  rcases three_color_of_deg_le_three_and_exists_deg_le_two (pairGraph E om) hdeg3 hreach
    with ⟨col, hcol⟩
  refine ⟨col, fun j => ?_⟩
  have hc2 : 1 < #((E j).erase (om j)) := by
    rw [card_erase_of_mem (hom.1 j), hE3 j]; omega
  rcases Finset.one_lt_card.mp hc2 with ⟨u, hu, v, hv, huv⟩
  exact ⟨u, erase_subset _ _ hu, v, erase_subset _ _ hv, hcol u v ⟨huv, j, hu, hv⟩⟩

/-! ### Section 8a: HYZ Lemma 2.6 (Cross-Cycle Star Separation via Disjoint 4-Swap) -/

/-- HYZ Lemma 2.6 (`le20`): two vertices `a₁, a₂` on distinct periodic cycles of `parentA R φ i`
cannot have outside edges touching two distinct `B`-neighbors of the same Type-1 vertex `v`. -/
lemma cross_cycle_star_separation {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ)
    {i : Fin q} {a₁ p₁ a₂ p₂ : lonelyA R φ i}
    (hper1 : isPeriodic (parentA R φ i) a₁) (hp1 : parentA R φ i a₁ = some p₁)
    (hper2 : isPeriodic (parentA R φ i) a₂) (hp2 : parentA R φ i a₂ = some p₂)
    (hdisj_cyc : ∀ m : ℕ, iterOpt (parentA R φ i) m a₁ ≠ some a₂)
    {g₁ g₂ e_o1 e_o2 : bipEdges R}
    (heo1_inc : e_o1 ∈ incEdges R a₁.1) (heo1_ni : φ e_o1 ≠ i)
    (heo1_nb : e_o1.1.2 ≠ (lonelyEdge p₁).1.2)
    (heo2_inc : e_o2 ∈ incEdges R a₂.1) (heo2_ni : φ e_o2 ≠ i)
    (heo2_nb : e_o2.1.2 ≠ (lonelyEdge p₂).1.2)
    (hg1_i : φ g₁ = i) (hg1_b : g₁.1.2 = e_o1.1.2)
    (hg2_i : φ g₂ = i) (hg2_b : g₂.1.2 = e_o2.1.2)
    (hv_eq : g₁.1.1 = g₂.1.1) (hv1 : g₁.1.1 ∈ type1Verts R φ) :
    e_o1.1.2 = e_o2.1.2 := by
  by_contra hx_ne
  let f := parentA R φ i
  have ha12_sub : a₁ ≠ a₂ := fun h => hdisj_cyc 0 (h ▸ rfl)
  have ha12 : a₁.1 ≠ a₂.1 := fun h => ha12_sub (Subtype.ext h)
  have hp12 : p₁ ≠ p₂ := by
    intro h; subst h
    exact ha12_sub (isPeriodic_pred_unique hper1 hper2 hp1 hp2)
  rcases lonelyA_parent_triple hA3 hφ hmax hp1 with
    ⟨en1, eo1', h0n1, h0o1, hno1, hinc1, hen1_b, _, _, hout1, _⟩
  rcases lonelyA_parent_triple hA3 hφ hmax hp2 with
    ⟨en2, eo2', h0n2, h0o2, hno2, hinc2, hen2_b, _, _, hout2, _⟩
  have heo1_eq : e_o1 = eo1' := by
    have hm : e_o1 ∈ ({lonelyEdge a₁, en1, eo1'} : Finset (bipEdges R)) := hinc1 ▸ heo1_inc
    rcases mem_insert.mp hm with rfl | hm
    · exact False.elim (heo1_ni (lonelyEdge_color a₁))
    · rcases mem_insert.mp hm with rfl | hm
      · exact False.elim (heo1_nb hen1_b)
      · exact mem_singleton.mp hm
  have heo2_eq : e_o2 = eo2' := by
    have hm : e_o2 ∈ ({lonelyEdge a₂, en2, eo2'} : Finset (bipEdges R)) := hinc2 ▸ heo2_inc
    rcases mem_insert.mp hm with rfl | hm
    · exact False.elim (heo2_ni (lonelyEdge_color a₂))
    · rcases mem_insert.mp hm with rfl | hm
      · exact False.elim (heo2_nb hen2_b)
      · exact mem_singleton.mp hm
  subst heo1_eq; subst heo2_eq
  -- All 4 right endpoints `e_o1.1.2, en1.1.2, e_o2.1.2, en2.1.2` are pairwise distinct.
  have hb_n1_n2 : en1.1.2 ≠ en2.1.2 := fun h =>
    hp12 (lonelyEdge_snd_injective hφ (hen1_b.symm.trans (h.trans hen2_b)))
  have hb_o1_n1 : e_o1.1.2 ≠ en1.1.2 := fun h => hout1 p₁ (hen1_b.symm.trans h.symm)
  have hb_o1_n2 : e_o1.1.2 ≠ en2.1.2 := fun h => hout1 p₂ (hen2_b.symm.trans h.symm)
  have hb_o2_n1 : e_o2.1.2 ≠ en1.1.2 := fun h => hout2 p₁ (hen1_b.symm.trans h.symm)
  have hb_o2_n2 : e_o2.1.2 ≠ en2.1.2 := fun h => hout2 p₂ (hen2_b.symm.trans h.symm)
  let ψ₁ := swapAtB φ e_o1 g₁
  let ψ₂ := swapAtB ψ₁ en1 (lonelyEdge p₁)
  let ψ₃ := swapAtB ψ₂ e_o2 g₂
  let ψ := swapAtB ψ₃ en2 (lonelyEdge p₂)
  have hψ : IsBSingular R q ψ :=
    isBSingular_swapAtB (isBSingular_swapAtB (isBSingular_swapAtB
      (isBSingular_swapAtB hφ hg1_b.symm) hen1_b) hg2_b.symm) hen2_b
  -- Any edge whose `.1.2` avoids a swap's `B`-fiber is untouched by that swap.
  have swap_other : ∀ (ξ : bipEdges R → Fin q) (u w z : bipEdges R),
      u.1.2 = w.1.2 → z.1.2 ≠ u.1.2 → swapAtB ξ u w z = ξ z := by
    intro ξ u w z huw hzu
    change ξ (Equiv.swap u w z) = ξ z
    rw [Equiv.swap_apply_of_ne_of_ne (ne_of_snd_ne hzu) (ne_of_snd_ne (hzu.trans_eq huw))]
  have hψ_l1 : ψ (lonelyEdge a₁) = i := by
    have hb0_o1 : (lonelyEdge a₁).1.2 ≠ e_o1.1.2 := hout1 a₁
    have hb0_n1 : (lonelyEdge a₁).1.2 ≠ en1.1.2 := fun h =>
      (parentA_eq_some_iff hA3 hφ hmax).mp hp1 |>.1
        (lonelyEdge_snd_injective hφ (hen1_b.symm.trans h.symm))
    have hb0_o2 : (lonelyEdge a₁).1.2 ≠ e_o2.1.2 := hout2 a₁
    have hb0_n2 : (lonelyEdge a₁).1.2 ≠ en2.1.2 := fun h => by
      have heq_p2 : a₁ = p₂ := lonelyEdge_snd_injective hφ (h.trans hen2_b)
      rcases isPeriodic_step hper2 hp2 with ⟨m, hm, _⟩
      exact hdisj_cyc m (heq_p2.symm ▸ hm)
    exact (swap_other ψ₃ _ _ _ hen2_b hb0_n2).trans
      ((swap_other ψ₂ _ _ _ hg2_b.symm hb0_o2).trans
      ((swap_other ψ₁ _ _ _ hen1_b hb0_n1).trans
      ((swap_other φ _ _ _ hg1_b.symm hb0_o1).trans (lonelyEdge_color a₁))))
  have hψ_o1 : ψ e_o1 = i := by
    refine (swap_other ψ₃ _ _ _ hen2_b hb_o1_n2).trans
      ((swap_other ψ₂ _ _ _ hg2_b.symm hx_ne).trans
      ((swap_other ψ₁ _ _ _ hen1_b hb_o1_n1).trans ?_))
    simp [ψ₁, swapAtB, Equiv.swap_apply_left, hg1_i]
  have hψ_n1 : ψ en1 = i := by
    refine (swap_other ψ₃ _ _ _ hen2_b hb_n1_n2).trans
      ((swap_other ψ₂ _ _ _ hg2_b.symm hb_o2_n1.symm).trans ?_)
    have h1 : ψ₂ en1 = ψ₁ (lonelyEdge p₁) := by
      change ψ₁ (Equiv.swap en1 (lonelyEdge p₁) en1) = _
      rw [Equiv.swap_apply_left]
    exact h1.trans ((swap_other φ _ _ _ hg1_b.symm (hen1_b.symm ▸ hb_o1_n1.symm)).trans
      (lonelyEdge_color p₁))
  have hψ_l2 : ψ (lonelyEdge a₂) = i := by
    have hb0_o1 : (lonelyEdge a₂).1.2 ≠ e_o1.1.2 := hout1 a₂
    have hb0_o2 : (lonelyEdge a₂).1.2 ≠ e_o2.1.2 := hout2 a₂
    have hb0_n2 : (lonelyEdge a₂).1.2 ≠ en2.1.2 := fun h =>
      (parentA_eq_some_iff hA3 hφ hmax).mp hp2 |>.1
        (lonelyEdge_snd_injective hφ (hen2_b.symm.trans h.symm))
    have hb0_n1 : (lonelyEdge a₂).1.2 ≠ en1.1.2 := fun h => by
      have heq_p1 : a₂ = p₁ := lonelyEdge_snd_injective hφ (h.trans hen1_b)
      exact hdisj_cyc 1 ((iterOpt_one f a₁).trans (heq_p1 ▸ hp1))
    exact (swap_other ψ₃ _ _ _ hen2_b hb0_n2).trans
      ((swap_other ψ₂ _ _ _ hg2_b.symm hb0_o2).trans
      ((swap_other ψ₁ _ _ _ hen1_b hb0_n1).trans
      ((swap_other φ _ _ _ hg1_b.symm hb0_o1).trans (lonelyEdge_color a₂))))
  have hψ_o2 : ψ e_o2 = i := by
    refine (swap_other ψ₃ _ _ _ hen2_b hb_o2_n2).trans ?_
    have h1 : ψ₃ e_o2 = ψ₂ g₂ := by
      change ψ₂ (Equiv.swap e_o2 g₂ e_o2) = _
      rw [Equiv.swap_apply_left]
    exact h1.trans ((swap_other ψ₁ _ _ _ hen1_b (hg2_b.symm ▸ hb_o2_n1)).trans
      ((swap_other φ _ _ _ hg1_b.symm (hg2_b.symm ▸ Ne.symm hx_ne)).trans hg2_i))
  have hψ_n2 : ψ en2 = i := by
    have h1 : ψ en2 = ψ₃ (lonelyEdge p₂) := by
      change ψ₃ (Equiv.swap en2 (lonelyEdge p₂) en2) = _
      rw [Equiv.swap_apply_left]
    exact h1.trans ((swap_other ψ₂ _ _ _ hg2_b.symm (hen2_b.symm ▸ hb_o2_n2.symm)).trans
      ((swap_other ψ₁ _ _ _ hen1_b (hen2_b.symm ▸ hb_n1_n2.symm)).trans
      ((swap_other φ _ _ _ hg1_b.symm (hen2_b.symm ▸ hb_o1_n2.symm)).trans
        (lonelyEdge_color p₂))))
  have ha1_in1 : a₁.1 ∈ type1Verts R ψ := by
    rw [mem_type1Verts, hinc1, image_triple, hψ_l1, hψ_n1, hψ_o1, card_triple_eq_one]
    exact ⟨rfl, rfl⟩
  have ha2_in1 : a₂.1 ∈ type1Verts R ψ := by
    rw [mem_type1Verts, hinc2, image_triple, hψ_l2, hψ_n2, hψ_o2, card_triple_eq_one]
    exact ⟨rfl, rfl⟩
  have not1_of_lon : ∀ u : lonelyA R φ i, u.1 ∉ type1Verts R φ := fun u hu => by
    have ht2 := mem_type2Verts.mp (mem_filter.mp u.2).2.1
    have ht1 := mem_type1Verts.mp hu; omega
  have hsub : insert a₁.1 (insert a₂.1 ((type1Verts R φ).erase g₁.1.1)) ⊆ type1Verts R ψ := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact ha1_in1
    · rcases mem_insert.mp hw with rfl | hw_er
      · exact ha2_in1
      · rcases mem_erase.mp hw_er with ⟨hw_v, hw1⟩
        have hwa1 : w ≠ a₁.1 := fun h => not1_of_lon a₁ (h ▸ hw1)
        have hwa2 : w ≠ a₂.1 := fun h => not1_of_lon a₂ (h ▸ hw1)
        have hwp1 : w ≠ p₁.1 := fun h => not1_of_lon p₁ (h ▸ hw1)
        have hwp2 : w ≠ p₂.1 := fun h => not1_of_lon p₂ (h ▸ hw1)
        have heo1_a : e_o1.1.1 = a₁.1 := mem_incEdges.mp heo1_inc
        have hen1_a : en1.1.1 = a₁.1 := mem_incEdges.mp (hinc1 ▸ by simp)
        have heo2_a : e_o2.1.1 = a₂.1 := mem_incEdges.mp heo2_inc
        have hen2_a : en2.1.1 = a₂.1 := mem_incEdges.mp (hinc2 ▸ by simp)
        rw [mem_type1Verts] at hw1 ⊢
        rwa [image_incEdges_swapAtB_of_ne ψ₃ (hen2_a.symm ▸ hwa2) (lonelyEdge_fst p₂ ▸ hwp2),
          image_incEdges_swapAtB_of_ne ψ₂ (heo2_a.symm ▸ hwa2) (hv_eq ▸ hw_v),
          image_incEdges_swapAtB_of_ne ψ₁ (hen1_a.symm ▸ hwa1) (lonelyEdge_fst p₁ ▸ hwp1),
          image_incEdges_swapAtB_of_ne φ (heo1_a.symm ▸ hwa1) hw_v]
  have ha2_not_er : a₂.1 ∉ (type1Verts R φ).erase g₁.1.1 := fun h =>
    not1_of_lon a₂ (erase_subset _ _ h)
  have ha1_not_ins : a₁.1 ∉ insert a₂.1 ((type1Verts R φ).erase g₁.1.1) := by
    rw [mem_insert, not_or]
    exact ⟨ha12, fun h => not1_of_lon a₁ (erase_subset _ _ h)⟩
  have hlt1 : #(type1Verts R φ) < #(type1Verts R ψ) := by
    have hpos : 1 ≤ #(type1Verts R φ) := Finset.card_pos.mpr ⟨g₁.1.1, hv1⟩
    calc #(type1Verts R φ)
        < #(insert a₁.1 (insert a₂.1 ((type1Verts R φ).erase g₁.1.1))) := by
          rw [card_insert_of_notMem ha1_not_ins, card_insert_of_notMem ha2_not_er,
            card_erase_of_mem hv1]; omega
      _ ≤ #(type1Verts R ψ) := card_le_card hsub
  exact Nat.not_lt.mpr (hmax ψ hψ) (score2_lt_of_type1_lt hlt1)

/-! ### Section 8b: Three-Tuple Potential `score3` and HYZ Lemma 2.7 -/

def isOddPeriodic {X : Type*} (f : X → Option X) (x : X) : Prop :=
  isPeriodic f x ∧ minPeriod f x % 2 = 1

noncomputable def oddPeriodCount {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {q : ℕ}
    (R : α → β → Prop) [DecidableRel R] (φ : bipEdges R → Fin q) : ℕ :=
  by classical exact ∑ i : Fin q, #(univ.filter fun a : lonelyA R φ i =>
    isOddPeriodic (parentA R φ i) a)

lemma oddPeriodCount_le {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {q : ℕ}
    (R : α → β → Prop) [DecidableRel R] (φ : bipEdges R → Fin q) :
    oddPeriodCount R φ ≤ q * Fintype.card α := by
  classical
  unfold oddPeriodCount
  have h_each : ∀ i : Fin q,
      #(univ.filter fun a : lonelyA R φ i => isOddPeriodic (parentA R φ i) a) ≤ Fintype.card α := by
    intro i
    calc #(univ.filter fun a : lonelyA R φ i => isOddPeriodic (parentA R φ i) a)
        ≤ #(univ : Finset (lonelyA R φ i)) := card_filter_le _ _
      _ = #(lonelyA R φ i) := by rw [card_univ, Fintype.card_coe]
      _ ≤ Fintype.card α := (card_filter_le _ _).trans (by simp)
  calc ∑ i : Fin q, #(univ.filter fun a : lonelyA R φ i => isOddPeriodic (parentA R φ i) a)
      ≤ ∑ _ : Fin q, Fintype.card α := Finset.sum_le_sum fun i _ => h_each i
    _ = q * Fintype.card α := by rw [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Three-tuple potential maximizing `(#A₁(φ), #A₂(φ), - oddPeriodCount(φ))`. -/
noncomputable def score3 {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {q : ℕ}
    (R : α → β → Prop) [DecidableRel R] (φ : bipEdges R → Fin q) : ℕ :=
  let M := q * Fintype.card α + 1
  (M + 1) * score2 R φ + (M - oddPeriodCount R φ)

lemma score2_le_of_score3_le {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {q : ℕ}
    {R : α → β → Prop} [DecidableRel R] {φ ψ : bipEdges R → Fin q}
    (h : score3 R ψ ≤ score3 R φ) : score2 R ψ ≤ score2 R φ := by
  by_contra hlt
  have hge : score2 R φ + 1 ≤ score2 R ψ := by omega
  unfold score3 at h
  dsimp only at h
  have hmul : (q * Fintype.card α + 1 + 1) * (score2 R φ + 1) ≤
      (q * Fintype.card α + 1 + 1) * score2 R ψ := Nat.mul_le_mul_left _ hge
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

lemma score3_lt_of_score2_eq_of_odd_lt {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {q : ℕ} {R : α → β → Prop} [DecidableRel R] {φ ψ : bipEdges R → Fin q}
    (h2 : score2 R ψ = score2 R φ) (h3 : oddPeriodCount R ψ < oddPeriodCount R φ) :
    score3 R φ < score3 R ψ := by
  have hle : oddPeriodCount R φ ≤ q * Fintype.card α := oddPeriodCount_le R φ
  unfold score3
  dsimp only
  rw [h2]
  omega

lemma exists_max_score3_isBSingular {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (R : α → β → Prop) [DecidableRel R] {q : ℕ} (hB : ∀ b : β, #(aNhds R b) ≤ q) :
    ∃ φ : bipEdges R → Fin q, IsBSingular R q φ ∧
      ∀ ψ, IsBSingular R q ψ → score3 R ψ ≤ score3 R φ := by
  classical
  rcases exists_isBSingular R hB with ⟨φ₀, hφ₀⟩
  set S := univ.filter fun φ : bipEdges R → Fin q => IsBSingular R q φ
  have hne : S.Nonempty := ⟨φ₀, mem_filter.mpr ⟨mem_univ _, hφ₀⟩⟩
  rcases S.exists_max_image (score3 R) hne with ⟨φ, hφS, hmax⟩
  exact ⟨φ, (mem_filter.mp hφS).2, fun ψ hψ => hmax ψ (mem_filter.mpr ⟨mem_univ _, hψ⟩)⟩

lemma two_cycle_not_isOddPeriodic {X : Type*} {f : X → Option X} {x y : X}
    (hxy : x ≠ y) (hfx : f x = some y) (hfy : f y = some x) :
    ¬ isOddPeriodic f x := by
  rintro ⟨hper, hodd⟩
  have h2 : iterOpt f 2 x = some x := by simp [iterOpt, hfx, hfy]
  have hle2 : minPeriod f x ≤ 2 := minPeriod_min hper (by omega) h2
  rcases minPeriod_spec hper with ⟨hk1, hkx⟩
  have hk_eq1 : minPeriod f x = 1 := by omega
  rw [hk_eq1, iterOpt_one, hfx] at hkx
  exact hxy (Option.some.inj hkx).symm

/-- Abstract pointwise transfer of `isOddPeriodic` along a `f`-closed subset `P`. -/
lemma oddPeriodic_of_closed_abstract {X Y : Type*} {f : X → Option X} {g : Y → Option Y}
    (P : X → Prop) (ι : ∀ x : X, P x → Y)
    (hι : ∀ x₁ h₁ x₂ h₂, ι x₁ h₁ = ι x₂ h₂ → x₁ = x₂)
    (hstep : ∀ x : X, isPeriodic f x → ∀ hxP : P x,
      ∃ (x' : X) (hx'P : P x'), f x = some x' ∧ g (ι x hxP) = some (ι x' hx'P))
    {u : X} (hu_odd : isOddPeriodic f u) (huP : P u) :
    isOddPeriodic g (ι u huP) := by
  have hiter : ∀ (m : ℕ) (w : X), isPeriodic f w → ∀ (hwP : P w),
      ∃ (w' : X) (hw'P : P w'),
        iterOpt f m w = some w' ∧ isPeriodic f w' ∧
        iterOpt g m (ι w hwP) = some (ι w' hw'P) := by
    intro m
    induction m with
    | zero => intro w hw_per hwP; exact ⟨w, hwP, rfl, hw_per, rfl⟩
    | succ m ih =>
      intro w hw_per hwP
      rcases hstep w hw_per hwP with ⟨u₁, hu₁P, hfu₁, hgu₁⟩
      rcases ih u₁ (isPeriodic_next hw_per hfu₁) hu₁P with ⟨w', hw'P, hmf, hw'_per, hmg⟩
      refine ⟨w', hw'P, ?_, hw'_per, ?_⟩
      · unfold iterOpt; rw [hfu₁]; exact hmf
      · unfold iterOpt; rw [hgu₁]; exact hmg
  rcases hu_odd with ⟨hu_per, hu_mod⟩
  rcases minPeriod_spec hu_per with ⟨hk1, hku⟩
  rcases hiter (minPeriod f u) u hu_per huP with ⟨w', hw'P, hmw, _, hmg⟩
  have hw'u : w' = u := Option.some.inj (hmw.symm.trans hku)
  subst w'
  have hg_per : isPeriodic g (ι u huP) := ⟨minPeriod f u, hk1, hmg⟩
  refine ⟨hg_per, ?_⟩
  have hle1 : minPeriod g (ι u huP) ≤ minPeriod f u := minPeriod_min hg_per hk1 hmg
  rcases minPeriod_spec hg_per with ⟨hgk1, hgku⟩
  rcases hiter (minPeriod g (ι u huP)) u hu_per huP with ⟨z', hz'P, hmz, _, hmzg⟩
  have hz'u : z' = u := hι z' hz'P u huP (Option.some.inj (hmzg.symm.trans hgku))
  subst z'
  have hle2 : minPeriod f u ≤ minPeriod g (ι u huP) := minPeriod_min hu_per hgk1 hmz
  rw [le_antisymm hle1 hle2]
  exact hu_mod

/-- Unchanged incident-edge colors preserve `lonelyA` membership and `lonelyEdge`. -/
lemma lonelyA_congr_of_incEdges_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] {q : ℕ} {R : α → β → Prop} [DecidableRel R]
    {φ ψ : bipEdges R → Fin q} {w : α}
    (heq : ∀ e ∈ incEdges R w, ψ e = φ e) (k : Fin q) :
    (w ∈ lonelyA R ψ k ↔ w ∈ lonelyA R φ k) ∧
      ∀ (hwψ : w ∈ lonelyA R ψ k) (hwφ : w ∈ lonelyA R φ k),
        lonelyEdge (⟨w, hwφ⟩ : lonelyA R φ k) = lonelyEdge (⟨w, hwψ⟩ : lonelyA R ψ k) := by
  have himg : (incEdges R w).image ψ = (incEdges R w).image φ := by
    ext c; simp only [mem_image]
    exact exists_congr fun e => and_congr_right fun he => by rw [heq e he]
  have hinc : incIn R ψ k w = incIn R φ k w := by
    ext e; simp only [incIn, mem_filter]
    exact and_congr_right fun he => by rw [heq e he]
  have hiff : w ∈ lonelyA R ψ k ↔ w ∈ lonelyA R φ k := by
    simp only [lonelyA, mem_filter, mem_univ, true_and, mem_type2Verts, himg, hinc]
  refine ⟨hiff, fun hwψ hwφ => ?_⟩
  have hm : lonelyEdge (⟨w, hwψ⟩ : lonelyA R ψ k) ∈ incEdges R w :=
    mem_incEdges.mpr (lonelyEdge_fst ⟨w, hwψ⟩)
  have hc : φ (lonelyEdge (⟨w, hwψ⟩ : lonelyA R ψ k)) = k :=
    (heq _ hm).symm.trans (lonelyEdge_color ⟨w, hwψ⟩)
  exact (lonelyEdge_eq_of_mem_incEdges ⟨w, hwφ⟩ hm hc).symm

/-- Image of odd-periodic vertices in `lonelyA R ψ k` embeds into `lonelyA R φ k` whenever all
vertices outside a forbidden pair `(x₀, x₁)` have identical incident colors and `P(u)` holds
and is closed on periodic orbits. -/
lemma image_oddPeriodic_subset_of_unchanged {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ ψ : bipEdges R → Fin q} (hφ : IsBSingular R q φ) (hψ : IsBSingular R q ψ)
    (hmaxφ : ∀ ξ, IsBSingular R q ξ → score2 R ξ ≤ score2 R φ)
    (hmaxψ : ∀ ξ, IsBSingular R q ξ → score2 R ξ ≤ score2 R ψ)
    {x₀ x₁ : α} (hw_eq : ∀ w : α, w ≠ x₀ → w ≠ x₁ → ∀ e ∈ incEdges R w, ψ e = φ e)
    (k : Fin q)
    (hodd_ne : ∀ u : lonelyA R ψ k, isOddPeriodic (parentA R ψ k) u → u.1 ≠ x₀ ∧ u.1 ≠ x₁)
    (hclosed : ∀ u u' : lonelyA R ψ k, isPeriodic (parentA R ψ k) u →
      (u.1 ≠ x₀ ∧ u.1 ≠ x₁) → parentA R ψ k u = some u' → u'.1 ≠ x₀ ∧ u'.1 ≠ x₁)
    [DecidablePred (isOddPeriodic (parentA R ψ k))]
    [DecidablePred (isOddPeriodic (parentA R φ k))] :
    (univ.filter fun u : lonelyA R ψ k => isOddPeriodic (parentA R ψ k) u).image Subtype.val ⊆
      (univ.filter fun v : lonelyA R φ k => isOddPeriodic (parentA R φ k) v).image Subtype.val := by
  let P : lonelyA R ψ k → Prop := fun u => u.1 ≠ x₀ ∧ u.1 ≠ x₁
  have hmem : ∀ u : lonelyA R ψ k, P u → u.1 ∈ lonelyA R φ k := fun u huP =>
    (lonelyA_congr_of_incEdges_eq (hw_eq u.1 huP.1 huP.2) k).1.mp u.2
  let ι : ∀ u : lonelyA R ψ k, P u → lonelyA R φ k := fun u huP => ⟨u.1, hmem u huP⟩
  have hstep : ∀ u : lonelyA R ψ k, isPeriodic (parentA R ψ k) u → ∀ huP : P u,
      ∃ (u' : lonelyA R ψ k) (hu'P : P u'),
        parentA R ψ k u = some u' ∧ parentA R φ k (ι u huP) = some (ι u' hu'P) := by
    intro u hu_per huP
    rcases isPeriodic_parent_isSome hu_per with ⟨u', hpu'⟩
    have hu'P : P u' := hclosed u u' hu_per huP hpu'
    rcases (parentA_eq_some_iff hA3 hψ hmaxψ).mp hpu' with ⟨hne, hr⟩
    have hlon_eq : lonelyEdge (ι u' hu'P) = lonelyEdge u' :=
      (lonelyA_congr_of_incEdges_eq (hw_eq u'.1 hu'P.1 hu'P.2) k).2 u'.2 (hmem u' hu'P)
    refine ⟨u', hu'P, hpu', (parentA_eq_some_iff hA3 hφ hmaxφ).mpr ⟨?_, ?_⟩⟩
    · exact fun h => hne (Subtype.ext (Subtype.mk.inj h))
    · dsimp only [ι]; rwa [hlon_eq]
  intro w hw
  rcases mem_image.mp hw with ⟨u, hu_f, rfl⟩
  have hu_odd := (mem_filter.mp hu_f).2
  have huP : P u := hodd_ne u hu_odd
  have hφ_odd := oddPeriodic_of_closed_abstract P ι
    (fun y₁ _ y₂ _ h => Subtype.ext (Subtype.mk.inj h)) hstep hu_odd huP
  exact mem_image.mpr ⟨ι u huP, mem_filter.mpr ⟨mem_univ _, hφ_odd⟩, rfl⟩

/-- HYZ Lemma 2.7 (`le21`): on an odd-period cycle of `parentA R φ i`, consecutive vertices
`a₀` and `a₁` (`parentA R φ i a₀ = some a₁`) cannot share the same outside `B`-neighbor. -/
lemma consecutive_outside_ne_of_odd_period {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax3 : ∀ ψ, IsBSingular R q ψ → score3 R ψ ≤ score3 R φ)
    {i : Fin q} {a₀ a₁ a₂ : lonelyA R φ i}
    (hodd0 : isOddPeriodic (parentA R φ i) a₀)
    (hp0 : parentA R φ i a₀ = some a₁) (hp1 : parentA R φ i a₁ = some a₂)
    {eo0 eo1 : bipEdges R}
    (heo0_inc : eo0 ∈ incEdges R a₀.1) (heo0_ni : φ eo0 ≠ i)
    (heo0_nb : eo0.1.2 ≠ (lonelyEdge a₁).1.2)
    (heo1_inc : eo1 ∈ incEdges R a₁.1) (heo1_ni : φ eo1 ≠ i)
    (heo1_nb : eo1.1.2 ≠ (lonelyEdge a₂).1.2) :
    eo0.1.2 ≠ eo1.1.2 := by
  classical
  intro hb_out
  have hmax2 : ∀ ξ, IsBSingular R q ξ → score2 R ξ ≤ score2 R φ :=
    fun ξ hξ => score2_le_of_score3_le (hmax3 ξ hξ)
  have ha10 : a₁ ≠ a₀ := ((parentA_eq_some_iff hA3 hφ hmax2).mp hp0).1
  have ha01_val : a₀.1 ≠ a₁.1 := fun h => ha10 (Subtype.ext h.symm)
  rcases lonelyA_parent_triple hA3 hφ hmax2 hp0 with
    ⟨en0, eo0', h0n0, h0o0, hno0, hinc0, hen0_b, hcol0, _, _, _⟩
  rcases lonelyA_parent_triple hA3 hφ hmax2 hp1 with
    ⟨en1, eo1', h0n1, h0o1, hno1, hinc1, hen1_b, hcol1, _, _, _⟩
  have heo0_eq : eo0 = eo0' := by
    have hm : eo0 ∈ ({lonelyEdge a₀, en0, eo0'} : Finset (bipEdges R)) := hinc0 ▸ heo0_inc
    rcases mem_insert.mp hm with rfl | hm
    · exact False.elim (heo0_ni (lonelyEdge_color a₀))
    · rcases mem_insert.mp hm with rfl | hm
      · exact False.elim (heo0_nb hen0_b)
      · exact mem_singleton.mp hm
  have heo1_eq : eo1 = eo1' := by
    have hm : eo1 ∈ ({lonelyEdge a₁, en1, eo1'} : Finset (bipEdges R)) := hinc1 ▸ heo1_inc
    rcases mem_insert.mp hm with rfl | hm
    · exact False.elim (heo1_ni (lonelyEdge_color a₁))
    · rcases mem_insert.mp hm with rfl | hm
      · exact False.elim (heo1_nb hen1_b)
      · exact mem_singleton.mp hm
  subst eo0'; subst eo1'
  have hj01 : φ eo0 ≠ φ eo1 := fun h => by
    have heq := hφ eo0 eo1 hb_out h
    have hfst : eo0.1.1 = eo1.1.1 := congrArg (fun x : bipEdges R => x.1.1) heq
    exact ha01_val ((mem_incEdges.mp heo0_inc).symm.trans (hfst.trans (mem_incEdges.mp heo1_inc)))
  have hen0_a : en0.1.1 = a₀.1 := mem_incEdges.mp (hinc0 ▸ by simp)
  have hf1_a : (lonelyEdge a₁).1.1 = a₁.1 := lonelyEdge_fst a₁
  -- Abstract `ψ` as an opaque function so `whnf` never unfolds `swapAtB` inside subtypes.
  suffices ∀ (ψ : bipEdges R → Fin q), IsBSingular R q ψ →
      ψ en0 = i → ψ (lonelyEdge a₁) = φ eo0 →
      (∀ e : bipEdges R, e ≠ en0 → e ≠ lonelyEdge a₁ → ψ e = φ e) → False by
    refine this (swapAtB φ en0 (lonelyEdge a₁)) (isBSingular_swapAtB hφ hen0_b) ?_ ?_ ?_
    · change φ (Equiv.swap en0 _ en0) = i
      rw [Equiv.swap_apply_left]; exact lonelyEdge_color a₁
    · change φ (Equiv.swap en0 _ _) = φ eo0
      rw [Equiv.swap_apply_right]; exact hcol0
    · intro e h1 h2
      change φ (Equiv.swap en0 _ e) = φ e
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  intro ψ hψ hψ_en0 hψ_f1 hψ_other
  have hl0_f1 : lonelyEdge a₀ ≠ lonelyEdge a₁ := fun h =>
    ha01_val ((lonelyEdge_fst a₀).symm.trans
      ((congrArg (fun x : bipEdges R => x.1.1) h).trans hf1_a))
  have heo0_f1 : eo0 ≠ lonelyEdge a₁ := fun h =>
    ha01_val ((mem_incEdges.mp heo0_inc).symm.trans
      ((congrArg (fun x : bipEdges R => x.1.1) h).trans hf1_a))
  have hen1_en0 : en1 ≠ en0 := fun h =>
    ha01_val (hen0_a.symm.trans ((congrArg (fun x : bipEdges R => x.1.1) h.symm).trans
      (mem_incEdges.mp (hinc1 ▸ by simp))))
  have heo1_en0 : eo1 ≠ en0 := fun h =>
    ha01_val (hen0_a.symm.trans ((congrArg (fun x : bipEdges R => x.1.1) h.symm).trans
      (mem_incEdges.mp heo1_inc)))
  have hψ_l0 : ψ (lonelyEdge a₀) = i :=
    (hψ_other _ h0n0 hl0_f1).trans (lonelyEdge_color a₀)
  have hψ_eo0 : ψ eo0 = φ eo0 := hψ_other _ hno0.symm heo0_f1
  have hψ_en1 : ψ en1 = φ eo1 := (hψ_other _ hen1_en0 h0n1.symm).trans hcol1
  have hψ_eo1 : ψ eo1 = φ eo1 := hψ_other _ heo1_en0 h0o1.symm
  have hw_eq : ∀ w : α, w ≠ a₀.1 → w ≠ a₁.1 → ∀ e ∈ incEdges R w, ψ e = φ e := by
    intro w hw0 hw1 e he
    have he_w : e.1.1 = w := mem_incEdges.mp he
    refine hψ_other e (fun h => hw0 ?_) (fun h => hw1 ?_)
    · exact he_w.symm.trans ((congrArg (fun x : bipEdges R => x.1.1) h).trans hen0_a)
    · exact he_w.symm.trans ((congrArg (fun x : bipEdges R => x.1.1) h).trans hf1_a)
  have htype1_eq : type1Verts R ψ = type1Verts R φ := by
    ext w
    by_cases hw0 : w = a₀.1
    · subst hw0
      have h1 : a₀.1 ∉ type1Verts R ψ := by
        rw [mem_type1Verts, hinc0, image_triple, hψ_l0, hψ_en0, hψ_eo0, card_triple_eq_one]
        exact fun h => heo0_ni h.2
      have h2 : a₀.1 ∉ type1Verts R φ := by
        have ht2 := mem_type2Verts.mp (mem_filter.mp a₀.2).2.1
        rw [mem_type1Verts]; omega
      simp [h1, h2]
    · by_cases hw1 : w = a₁.1
      · subst hw1
        have h1 : a₁.1 ∉ type1Verts R ψ := by
          rw [mem_type1Verts, hinc1, image_triple, hψ_f1, hψ_en1, hψ_eo1, card_triple_eq_one]
          exact fun h => hj01 h.1.symm
        have h2 : a₁.1 ∉ type1Verts R φ := by
          have ht2 := mem_type2Verts.mp (mem_filter.mp a₁.2).2.1
          rw [mem_type1Verts]; omega
        simp [h1, h2]
      · have himg : (incEdges R w).image ψ = (incEdges R w).image φ := by
          ext c; simp only [mem_image]
          exact exists_congr fun e => and_congr_right fun he => by rw [hw_eq w hw0 hw1 e he]
        rw [mem_type1Verts, mem_type1Verts, himg]
  have htype2_eq : type2Verts R ψ = type2Verts R φ := by
    ext w
    by_cases hw0 : w = a₀.1
    · subst hw0
      have h1 : a₀.1 ∈ type2Verts R ψ := by
        rw [mem_type2Verts, hinc0, image_triple, hψ_l0, hψ_en0, hψ_eo0, card_triple_eq_two]
        exact Or.inl ⟨rfl, heo0_ni⟩
      exact iff_of_true h1 (mem_filter.mp a₀.2).2.1
    · by_cases hw1 : w = a₁.1
      · subst hw1
        have h1 : a₁.1 ∈ type2Verts R ψ := by
          rw [mem_type2Verts, hinc1, image_triple, hψ_f1, hψ_en1, hψ_eo1, card_triple_eq_two]
          exact Or.inr (Or.inr ⟨hj01.symm, hj01.symm, rfl⟩)
        exact iff_of_true h1 (mem_filter.mp a₁.2).2.1
      · have himg : (incEdges R w).image ψ = (incEdges R w).image φ := by
          ext c; simp only [mem_image]
          exact exists_congr fun e => and_congr_right fun he => by rw [hw_eq w hw0 hw1 e he]
        rw [mem_type2Verts, mem_type2Verts, himg]
  have hscore2_eq : score2 R ψ = score2 R φ := by simp [score2, htype1_eq, htype2_eq]
  have hmaxψ : ∀ ξ, IsBSingular R q ξ → score2 R ξ ≤ score2 R ψ :=
    fun ξ hξ => (hmax2 ξ hξ).trans_eq hscore2_eq.symm
  have ha_not_lon : ∀ k : Fin q, k ≠ φ eo0 →
      a₀.1 ∉ lonelyA R ψ k ∧ a₁.1 ∉ lonelyA R ψ k := by
    intro k hkj0
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have h1 : #(incIn R ψ k a₀.1) = 1 := (mem_filter.mp hm).2.2
      by_cases hki : k = i
      · rw [hki] at h1
        have hle2 : 2 ≤ #(incIn R ψ i a₀.1) := by
          calc 2 = #({lonelyEdge a₀, en0} : Finset (bipEdges R)) := by simp [h0n0]
            _ ≤ #(incIn R ψ i a₀.1) := card_le_card fun e he => by
              rcases mem_insert.mp he with rfl | he
              · exact mem_filter.mpr ⟨hinc0 ▸ by simp, hψ_l0⟩
              · rw [mem_singleton.mp he]; exact mem_filter.mpr ⟨hinc0 ▸ by simp, hψ_en0⟩
        omega
      · have hemp : incIn R ψ k a₀.1 = ∅ := by
          ext e; simp only [incIn, mem_filter, hinc0, mem_insert, mem_singleton, notMem_empty,
            iff_false, not_and]
          rintro (rfl | rfl | rfl) hc
          · exact hki (hc.symm.trans hψ_l0)
          · exact hki (hc.symm.trans hψ_en0)
          · exact hkj0 (hc.symm.trans hψ_eo0)
        rw [hemp, card_empty] at h1; omega
    · have h1 : #(incIn R ψ k a₁.1) = 1 := (mem_filter.mp hm).2.2
      by_cases hkj1 : k = φ eo1
      · rw [hkj1] at h1
        have hle2 : 2 ≤ #(incIn R ψ (φ eo1) a₁.1) := by
          calc 2 = #({en1, eo1} : Finset (bipEdges R)) := by simp [hno1]
            _ ≤ #(incIn R ψ (φ eo1) a₁.1) := card_le_card fun e he => by
              rcases mem_insert.mp he with rfl | he
              · exact mem_filter.mpr ⟨hinc1 ▸ by simp, hψ_en1⟩
              · rw [mem_singleton.mp he]; exact mem_filter.mpr ⟨hinc1 ▸ by simp, hψ_eo1⟩
        omega
      · have hemp : incIn R ψ k a₁.1 = ∅ := by
          ext e; simp only [incIn, mem_filter, hinc1, mem_insert, mem_singleton, notMem_empty,
            iff_false, not_and]
          rintro (rfl | rfl | rfl) hc
          · exact hkj0 (hc.symm.trans hψ_f1)
          · exact hkj1 (hc.symm.trans hψ_en1)
          · exact hkj1 (hc.symm.trans hψ_eo1)
        rw [hemp, card_empty] at h1; omega
  have hcard_le : ∀ k : Fin q,
      #(univ.filter fun u : lonelyA R ψ k => isOddPeriodic (parentA R ψ k) u) ≤
        #(univ.filter fun v : lonelyA R φ k => isOddPeriodic (parentA R φ k) v) := by
    intro k
    rw [← card_image_of_injective _ Subtype.val_injective,
      ← card_image_of_injective _ Subtype.val_injective]
    apply card_le_card
    by_cases hkj0 : k = φ eo0
    · subst hkj0
      have ha0_ψ : a₀.1 ∈ lonelyA R ψ (φ eo0) := by
        refine mem_filter.mpr ⟨mem_univ _, htype2_eq.symm ▸ (mem_filter.mp a₀.2).2.1, ?_⟩
        have heq : incIn R ψ (φ eo0) a₀.1 = {eo0} := by
          ext e; simp only [incIn, mem_filter, hinc0, mem_insert, mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hc⟩
            · exact False.elim (heo0_ni (hc.symm.trans hψ_l0))
            · exact False.elim (heo0_ni (hc.symm.trans hψ_en0))
            · rfl
          · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hψ_eo0⟩
        rw [heq, card_singleton]
      have ha1_ψ : a₁.1 ∈ lonelyA R ψ (φ eo0) := by
        refine mem_filter.mpr ⟨mem_univ _, htype2_eq.symm ▸ (mem_filter.mp a₁.2).2.1, ?_⟩
        have heq : incIn R ψ (φ eo0) a₁.1 = {lonelyEdge a₁} := by
          ext e; simp only [incIn, mem_filter, hinc1, mem_insert, mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hc⟩
            · rfl
            · exact False.elim (hj01 (hc.symm.trans hψ_en1))
            · exact False.elim (hj01 (hc.symm.trans hψ_eo1))
          · rintro rfl; exact ⟨Or.inl rfl, hψ_f1⟩
        rw [heq, card_singleton]
      have hl_u0 : lonelyEdge (⟨a₀.1, ha0_ψ⟩ : lonelyA R ψ (φ eo0)) = eo0 :=
        (lonelyEdge_eq_of_mem_incEdges ⟨a₀.1, ha0_ψ⟩ heo0_inc hψ_eo0).symm
      have hl_u1 : lonelyEdge (⟨a₁.1, ha1_ψ⟩ : lonelyA R ψ (φ eo0)) = lonelyEdge a₁ :=
        (lonelyEdge_eq_of_mem_incEdges ⟨a₁.1, ha1_ψ⟩ (mem_incEdges.mpr hf1_a) hψ_f1).symm
      have hp_01 : parentA R ψ (φ eo0) ⟨a₀.1, ha0_ψ⟩ = some ⟨a₁.1, ha1_ψ⟩ := by
        rw [parentA_eq_some_iff hA3 hψ hmaxψ, hl_u1]
        refine ⟨fun h => ha01_val (Subtype.mk.inj h).symm, ?_⟩
        have hr0 : R en0.1.1 en0.1.2 := mem_bipEdges.mp en0.2
        rwa [hen0_a, hen0_b] at hr0
      have hp_10 : parentA R ψ (φ eo0) ⟨a₁.1, ha1_ψ⟩ = some ⟨a₀.1, ha0_ψ⟩ := by
        rw [parentA_eq_some_iff hA3 hψ hmaxψ, hl_u0]
        refine ⟨fun h => ha01_val (Subtype.mk.inj h), ?_⟩
        have hr1 : R eo1.1.1 eo1.1.2 := mem_bipEdges.mp eo1.2
        rwa [mem_incEdges.mp heo1_inc, ← hb_out] at hr1
      have hu01_ne : (⟨a₀.1, ha0_ψ⟩ : lonelyA R ψ (φ eo0)) ≠ ⟨a₁.1, ha1_ψ⟩ :=
        fun h => ha01_val (Subtype.mk.inj h)
      refine image_oddPeriodic_subset_of_unchanged hA3 hφ hψ hmax2 hmaxψ hw_eq (φ eo0) ?_ ?_
      · intro u hu_odd
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have hueq : u = ⟨a₀.1, ha0_ψ⟩ := Subtype.ext h
          exact two_cycle_not_isOddPeriodic hu01_ne hp_01 hp_10 (hueq ▸ hu_odd)
        · have hueq : u = ⟨a₁.1, ha1_ψ⟩ := Subtype.ext h
          exact two_cycle_not_isOddPeriodic hu01_ne.symm hp_10 hp_01 (hueq ▸ hu_odd)
      · intro u u' hu_per huP hpu'
        have hu0_p : isPeriodic (parentA R ψ (φ eo0)) ⟨a₀.1, ha0_ψ⟩ :=
          ⟨2, by omega, by simp [iterOpt, hp_01, hp_10]⟩
        have hu1_p : isPeriodic (parentA R ψ (φ eo0)) ⟨a₁.1, ha1_ψ⟩ :=
          ⟨2, by omega, by simp [iterOpt, hp_10, hp_01]⟩
        refine ⟨fun h0 => ?_, fun h1 => ?_⟩
        · have hu'0 : u' = ⟨a₀.1, ha0_ψ⟩ := Subtype.ext h0
          have hu1 := isPeriodic_pred_unique hu_per hu1_p (hu'0 ▸ hpu') hp_10
          exact huP.2 (by rw [hu1])
        · have hu'1 : u' = ⟨a₁.1, ha1_ψ⟩ := Subtype.ext h1
          have hu0 := isPeriodic_pred_unique hu_per hu0_p (hu'1 ▸ hpu') hp_01
          exact huP.1 (by rw [hu0])
    · rcases ha_not_lon k hkj0 with ⟨hn0, hn1⟩
      exact image_oddPeriodic_subset_of_unchanged hA3 hφ hψ hmax2 hmaxψ hw_eq k
        (fun u _ => ⟨fun h => hn0 (h ▸ u.2), fun h => hn1 (h ▸ u.2)⟩)
        (fun _ u' _ _ _ => ⟨fun h => hn0 (h ▸ u'.2), fun h => hn1 (h ▸ u'.2)⟩)
  have hcard_lt_i :
      #(univ.filter fun u : lonelyA R ψ i => isOddPeriodic (parentA R ψ i) u) <
        #(univ.filter fun v : lonelyA R φ i => isOddPeriodic (parentA R φ i) v) := by
    rcases ha_not_lon i heo0_ni.symm with ⟨hn0, hn1⟩
    rw [← card_image_of_injective _ Subtype.val_injective,
      ← card_image_of_injective _ Subtype.val_injective]
    refine card_lt_card ⟨image_oddPeriodic_subset_of_unchanged hA3 hφ hψ hmax2 hmaxψ hw_eq i
      (fun u _ => ⟨fun h => hn0 (h ▸ u.2), fun h => hn1 (h ▸ u.2)⟩)
      (fun _ u' _ _ _ => ⟨fun h => hn0 (h ▸ u'.2), fun h => hn1 (h ▸ u'.2)⟩), ?_⟩
    intro hrev
    have ha0_in : a₀.1 ∈
        (univ.filter fun v : lonelyA R φ i => isOddPeriodic (parentA R φ i) v).image Subtype.val :=
      mem_image.mpr ⟨a₀, mem_filter.mpr ⟨mem_univ _, hodd0⟩, rfl⟩
    rcases mem_image.mp (hrev ha0_in) with ⟨u, _, hu_val⟩
    exact hn0 (hu_val ▸ u.2)
  have hodd_lt : oddPeriodCount R ψ < oddPeriodCount R φ := by
    unfold oddPeriodCount
    apply Finset.sum_lt_sum
    · intro k _; convert hcard_le k
    · refine ⟨i, mem_univ i, ?_⟩; convert hcard_lt_i
  exact Nat.not_lt.mpr (hmax3 ψ hψ) (score3_lt_of_score2_eq_of_odd_lt hscore2_eq hodd_lt)

/-! ### Section 9a: Odd-Cycle Value Bound and Periodic Orbit Parameterization -/

/-- Any function on `Fin k` (`k` odd, `1 ≤ k`) with no equal consecutive cyclic values takes at
least `3` distinct values. -/
lemma three_le_card_image_of_odd_no_adj_eq {γ : Type*} [DecidableEq γ] {k : ℕ}
    (hk_odd : k % 2 = 1) (g : Fin k → γ)
    (hne : ∀ t : Fin k, g t ≠ g ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) :
    3 ≤ #(univ.image g) := by
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    exact hne ⟨0, by omega⟩ rfl
  by_contra hlt3
  let c₀ := g ⟨0, by omega⟩
  let c₁ := g ⟨1, by omega⟩
  have hc01 : c₀ ≠ c₁ := by
    have h0 := hne ⟨0, by omega⟩
    have hm1 : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (by omega)
    simpa [c₀, c₁, hm1] using h0
  have hsub : ({c₀, c₁} : Finset γ) ⊆ univ.image g := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_image_of_mem g (mem_univ _)
    · rw [mem_singleton.mp hx]; exact mem_image_of_mem g (mem_univ _)
  have hc2 : #({c₀, c₁} : Finset γ) = 2 := card_pair hc01
  have himg_eq : univ.image g = {c₀, c₁} :=
    (eq_of_subset_of_card_le hsub (by omega)).symm
  have h_alt : ∀ s : ℕ, (hs : s < k) → g ⟨s, hs⟩ = if s % 2 = 0 then c₀ else c₁ := by
    intro s hs
    induction s with
    | zero => rfl
    | succ s ih =>
      have hs_lt : s < k := by omega
      have hcur_mem : g ⟨s + 1, hs⟩ ∈ ({c₀, c₁} : Finset γ) := by
        rw [← himg_eq]; exact mem_image_of_mem g (mem_univ _)
      have hstep : g ⟨s, hs_lt⟩ ≠ g ⟨s + 1, hs⟩ := by
        have h := hne ⟨s, hs_lt⟩
        have hm : (s + 1) % k = s + 1 := Nat.mod_eq_of_lt hs
        have heq_idx : (⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨s + 1, hs⟩ :=
          Fin.ext hm
        simpa [heq_idx] using h
      rw [ih hs_lt] at hstep
      rcases mem_insert.mp hcur_mem with h0 | h1
      · by_cases hp : s % 2 = 0
        · simp only [hp, ite_true] at hstep
          exact False.elim (hstep h0.symm)
        · have hp1 : (s + 1) % 2 = 0 := by omega
          simpa [hp1] using h0
      · have h1' := mem_singleton.mp h1
        by_cases hp : s % 2 = 0
        · have hp1 : (s + 1) % 2 ≠ 0 := by omega
          simpa [hp1] using h1'
        · simp only [hp, ite_false] at hstep
          exact False.elim (hstep h1'.symm)
  have hlast_eq : g ⟨k - 1, by omega⟩ = c₀ := by
    rw [h_alt (k - 1) (by omega)]
    have hev : (k - 1) % 2 = 0 := by omega
    simp [hev]
  have hlast_ne := hne ⟨k - 1, by omega⟩
  have hnext0 : (⟨(k - 1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ := by
    apply Fin.ext
    have hk_eq : k - 1 + 1 = k := by omega
    simp [hk_eq]
  exact hlast_ne (by rw [hlast_eq, hnext0])

/-- Shrinks a family of sets of size `≥ 3` to `3`-element subsets, preserving `D ≤ 4`. -/
lemma exists_three_subsets_of_card_ge_three {W J : Type*} [Fintype W] [DecidableEq W]
    [Fintype J] (E : J → Finset W) (hE : ∀ j : J, 3 ≤ #(E j))
    (hD4 : ∀ w : W, #(univ.filter fun j : J => w ∈ E j) ≤ 4) :
    ∃ E₃ : J → Finset W, (∀ j : J, E₃ j ⊆ E j) ∧ (∀ j : J, #(E₃ j) = 3) ∧
      (∀ w : W, #(univ.filter fun j : J => w ∈ E₃ j) ≤ 4) := by
  have hex : ∀ j : J, ∃ s ⊆ E j, #s = 3 := fun j => exists_subset_card_eq (hE j)
  refine ⟨fun j => (hex j).choose, fun j => (hex j).choose_spec.1,
    fun j => (hex j).choose_spec.2, fun w => ?_⟩
  refine (card_le_card ?_).trans (hD4 w)
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, (hex j).choose_spec.1 (mem_filter.mp hj).2⟩

/-- Every iterate `iterOpt f m x` of a periodic element `x` is defined and periodic. -/
lemma iterOpt_isSome_of_isPeriodic {X : Type*} {f : X → Option X} {x : X}
    (hx : isPeriodic f x) (m : ℕ) : ∃ y : X, iterOpt f m x = some y ∧ isPeriodic f y := by
  induction m with
  | zero => exact ⟨x, rfl, hx⟩
  | succ m ih =>
    rcases ih with ⟨y, hmy, hy_per⟩
    rcases isPeriodic_parent_isSome hy_per with ⟨z, hfz⟩
    refine ⟨z, ?_, isPeriodic_next hy_per hfz⟩
    rw [iterOpt_add f m 1 x, hmy]
    exact (iterOpt_one f y).trans hfz

lemma iterOpt_mod_minPeriod {X : Type*} {f : X → Option X} {x : X}
    (hx : isPeriodic f x) (m : ℕ) :
    iterOpt f m x = iterOpt f (m % minPeriod f x) x := by
  rcases minPeriod_spec hx with ⟨hk1, hkx⟩
  set k := minPeriod f x
  have hdiv : m = k * (m / k) + m % k := (Nat.div_add_mod m k).symm
  conv_lhs => rw [hdiv]
  rw [iterOpt_add, Nat.mul_comm, iterOpt_mul_period f hkx (m / k)]
  rfl

/-- Set-cut double-counting on `pairGraph E om`: if every hyperedge `j` whose residual pair lies
inside `U` also has `om j ∈ U`, then `3 * ∑ u ∈ U, pairDeg E om u ≤ 8 * #U + #(J_cut U)`. -/
lemma pairDeg_sum_le_of_om_closed {W J : Type*} [Fintype W] [DecidableEq W]
    [Fintype J] [DecidableEq J] (E : J → Finset W)
    (hE3 : ∀ j : J, #(E j) = 3)
    (hD4 : ∀ w : W, #(univ.filter fun j : J => w ∈ E j) ≤ 4)
    {om : J → W} (hom : ∀ j : J, om j ∈ E j) (U : Finset W)
    (hclosed : ∀ j : J, (E j).erase (om j) ⊆ U → om j ∈ U) :
    3 * ∑ u ∈ U, pairDeg E om u ≤
      8 * #U + #(univ.filter fun j : J => #(((E j).erase (om j)) ∩ U) = 1) := by
  set Jin := univ.filter fun j : J => (E j).erase (om j) ⊆ U
  set Jcut := univ.filter fun j : J => #(((E j).erase (om j)) ∩ U) = 1
  have hp_card : ∀ j : J, #((E j).erase (om j)) = 2 := fun j => by
    rw [card_erase_of_mem (hom j), hE3 j]
  have hinter_eq : ∀ j : J, (U.filter fun u => u ∈ (E j).erase (om j)) = 
      ((E j).erase (om j)) ∩ U := by
    intro j; ext u; simp only [mem_filter, mem_inter, and_comm]
  have h_pdeg_sum : ∑ u ∈ U, pairDeg E om u = 2 * #Jin + #Jcut := by
    have hcomm := sum_card_filter_comm U univ (fun (u : W) (j : J) => u ∈ (E j).erase (om j))
    dsimp [pairDeg]
    rw [hcomm]
    have hsplit : ∀ j : J, #(U.filter fun u => u ∈ (E j).erase (om j)) =
        (if j ∈ Jin then 2 else 0) + (if j ∈ Jcut then 1 else 0) := by
      intro j
      rw [hinter_eq j]
      set c := #(((E j).erase (om j)) ∩ U)
      have hle2 : c ≤ 2 := (card_le_card inter_subset_left).trans (hp_card j).le
      have hin_iff : j ∈ Jin ↔ c = 2 := by
        simp only [Jin, mem_filter, mem_univ, true_and]
        constructor
        · intro hsub
          dsimp only [c]
          rw [inter_eq_left.mpr hsub, hp_card j]
        · intro hc2
          have hcard_le : #((E j).erase (om j)) ≤ #(((E j).erase (om j)) ∩ U) := by
            rw [hp_card j]; exact hc2.symm.le
          have heq := eq_of_subset_of_card_le inter_subset_left hcard_le
          rw [← heq]; exact inter_subset_right
      have hcut_iff : j ∈ Jcut ↔ c = 1 := by simp [Jcut, c]
      by_cases hc2 : c = 2
      · have h1 : j ∈ Jin := hin_iff.mpr hc2
        have h2 : j ∉ Jcut := by rw [hcut_iff]; omega
        simp [h1, h2, hc2]
      · by_cases hc1 : c = 1
        · have h1 : j ∉ Jin := by rw [hin_iff]; omega
          have h2 : j ∈ Jcut := hcut_iff.mpr hc1
          simp [h1, h2, hc1]
        · have hc0 : c = 0 := by omega
          have h1 : j ∉ Jin := by rw [hin_iff]; omega
          have h2 : j ∉ Jcut := by rw [hcut_iff]; omega
          simp [h1, h2, hc0]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_mem, univ_inter, Finset.sum_const,
      smul_eq_mul]
    omega
  have h_deg_sum : 3 * #Jin + #Jcut ≤ ∑ u ∈ U, #(univ.filter fun j : J => u ∈ E j) := by
    rw [sum_card_filter_comm U univ (fun (u : W) (j : J) => u ∈ E j)] 
    have hdisj : Disjoint Jin Jcut := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      have hsub := (mem_filter.mp h1).2
      have hc1 := (mem_filter.mp h2).2
      rw [inter_eq_left.mpr hsub, hp_card j] at hc1
      omega
    have hle_u : ∑ j ∈ Jin ∪ Jcut, #(U.filter fun u => u ∈ E j) ≤
        ∑ j ∈ univ, #(U.filter fun u => u ∈ E j) :=
      Finset.sum_le_sum_of_subset (subset_univ _)
    rw [Finset.sum_union hdisj] at hle_u
    have hin3 : ∑ _ ∈ Jin, 3 ≤ ∑ j ∈ Jin, #(U.filter fun u => u ∈ E j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hsub_er := (mem_filter.mp hj).2
      have hsub_all : E j ⊆ U := by
        intro u hu
        by_cases huom : u = om j
        · exact huom ▸ hclosed j hsub_er
        · exact hsub_er (mem_erase.mpr ⟨huom, hu⟩)
      have heq_f : U.filter (fun u => u ∈ E j) = E j := by
        ext u; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hsub_all h
      rw [heq_f, hE3 j]
    have hcut1 : ∑ _ ∈ Jcut, 1 ≤ ∑ j ∈ Jcut, #(U.filter fun u => u ∈ E j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hc1 : #(((E j).erase (om j)) ∩ U) = 1 := (mem_filter.mp hj).2
      rw [← hc1]
      refine card_le_card fun u hu => ?_
      rcases mem_inter.mp hu with ⟨hu_er, huU⟩
      exact mem_filter.mpr ⟨huU, erase_subset _ _ hu_er⟩
    simp only [Finset.sum_const, smul_eq_mul] at hin3 hcut1
    omega
  have h_cap : ∑ u ∈ U, #(univ.filter fun j : J => u ∈ E j) ≤ 4 * #U := by
    calc ∑ u ∈ U, #(univ.filter fun j : J => u ∈ E j)
        ≤ ∑ _ ∈ U, 4 := Finset.sum_le_sum fun u _ => hD4 u
      _ = 4 * #U := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-! ### Section 9b: Canonical Periodic Orbits and Cycle `Fin 3`-Coloring -/

def sameOrb {X : Type*} (f : X → Option X) (x y : X) : Prop :=
  ∃ m : ℕ, iterOpt f m x = some y

lemma sameOrb_refl {X : Type*} (f : X → Option X) (x : X) : sameOrb f x x :=
  ⟨0, rfl⟩

lemma sameOrb_trans {X : Type*} {f : X → Option X} {x y z : X}
    (hxy : sameOrb f x y) (hyz : sameOrb f y z) : sameOrb f x z := by
  rcases hxy with ⟨m₁, hm₁⟩
  rcases hyz with ⟨m₂, hm₂⟩
  refine ⟨m₁ + m₂, ?_⟩
  rw [iterOpt_add, hm₁]
  exact hm₂

lemma sameOrb_isPeriodic {X : Type*} {f : X → Option X} {x y : X}
    (hx : isPeriodic f x) (hxy : sameOrb f x y) : isPeriodic f y := by
  rcases hxy with ⟨m, hm⟩
  rcases iterOpt_isSome_of_isPeriodic hx m with ⟨y', hm', hy'⟩
  exact (Option.some.inj (hm'.symm.trans hm)) ▸ hy'

lemma sameOrb_symm {X : Type*} {f : X → Option X} {x y : X}
    (hx : isPeriodic f x) (hxy : sameOrb f x y) : sameOrb f y x := by
  rcases minPeriod_spec hx with ⟨hk1, hkx⟩
  set k := minPeriod f x
  rcases hxy with ⟨m, hm⟩
  have hm_mod : iterOpt f (m % k) x = some y := (iterOpt_mod_minPeriod hx m).symm.trans hm
  have hlt : m % k < k := Nat.mod_lt m (by omega)
  refine ⟨k - m % k, ?_⟩
  have hsum : m % k + (k - m % k) = k := Nat.add_sub_of_le (le_of_lt hlt)
  have step := iterOpt_add f (m % k) (k - m % k) x
  rw [hsum, hkx, hm_mod] at step
  exact step.symm

lemma minPeriod_eq_of_sameOrb {X : Type*} {f : X → Option X} {x y : X}
    (hx : isPeriodic f x) (hxy : sameOrb f x y) : minPeriod f y = minPeriod f x := by
  rcases hxy with ⟨m, hm⟩
  induction m generalizing y with
  | zero => exact (Option.some.inj hm.symm) ▸ rfl
  | succ m ih =>
    rw [iterOpt_add f m 1 x] at hm
    cases hmz : iterOpt f m x with
    | none => rw [hmz] at hm; cases hm
    | some z =>
      rw [hmz] at hm
      have hfz : f z = some y := (iterOpt_one f z).symm.trans hm
      have hz : isPeriodic f z := sameOrb_isPeriodic hx ⟨m, hmz⟩
      exact (minPeriod_step_eq hz hfz).trans (ih hmz)

def orbIdxPred {X : Type*} [Fintype X] (eX : X ≃ Fin (Fintype.card X)) (f : X → Option X)
    (x : X) (i : ℕ) : Prop :=
  ∃ hi : i < Fintype.card X, sameOrb f x (eX.symm ⟨i, hi⟩)

lemma exists_orbIdxPred {X : Type*} [Fintype X] (eX : X ≃ Fin (Fintype.card X))
    (f : X → Option X) (x : X) : ∃ i : ℕ, orbIdxPred eX f x i :=
  ⟨(eX x).1, (eX x).2, by simpa using sameOrb_refl f x⟩

noncomputable def orbRep {X : Type*} [Fintype X] (f : X → Option X) (x : X) : X :=
  by
    classical
    exact (Fintype.equivFin X).symm
      ⟨Nat.find (exists_orbIdxPred (Fintype.equivFin X) f x),
       (Nat.find_spec (exists_orbIdxPred (Fintype.equivFin X) f x)).1⟩

lemma orbRep_sameOrb {X : Type*} [Fintype X] (f : X → Option X) (x : X) :
    sameOrb f x (orbRep f x) := by
  classical
  unfold orbRep
  exact (Nat.find_spec (exists_orbIdxPred (Fintype.equivFin X) f x)).2

lemma orbRep_eq_of_sameOrb {X : Type*} [Fintype X] {f : X → Option X} {x y : X}
    (hx : isPeriodic f x) (hxy : sameOrb f x y) : orbRep f x = orbRep f y := by
  classical
  unfold orbRep
  congr 1
  apply Fin.ext
  dsimp only
  have hx_spec := Nat.find_spec (exists_orbIdxPred (Fintype.equivFin X) f x)
  have hy_spec := Nat.find_spec (exists_orbIdxPred (Fintype.equivFin X) f y)
  apply le_antisymm
  · exact Nat.find_min' (exists_orbIdxPred (Fintype.equivFin X) f x)
      ⟨hy_spec.1, sameOrb_trans hxy hy_spec.2⟩
  · exact Nat.find_min' (exists_orbIdxPred (Fintype.equivFin X) f y)
      ⟨hx_spec.1, sameOrb_trans (sameOrb_symm hx hxy) hx_spec.2⟩

def orbStepPred {X : Type*} (f : X → Option X) (r x : X) (n : ℕ) : Prop :=
  n < minPeriod f r ∧ iterOpt f n r = some x

lemma exists_orbStepPred {X : Type*} {f : X → Option X} {r x : X}
    (hr : isPeriodic f r) (hrx : sameOrb f r x) : ∃ n : ℕ, orbStepPred f r x n := by
  rcases minPeriod_spec hr with ⟨hk1, _⟩
  rcases hrx with ⟨m, hm⟩
  exact ⟨m % minPeriod f r, Nat.mod_lt m (by omega),
    (iterOpt_mod_minPeriod hr m).symm.trans hm⟩

noncomputable def orbStepIdx {X : Type*} (f : X → Option X) (r x : X) : ℕ :=
  by classical exact if h : ∃ n : ℕ, orbStepPred f r x n then Nat.find h else 0

lemma orbStepIdx_spec {X : Type*} {f : X → Option X} {r x : X}
    (hr : isPeriodic f r) (hrx : sameOrb f r x) :
    orbStepIdx f r x < minPeriod f r ∧ iterOpt f (orbStepIdx f r x) r = some x := by
  classical
  unfold orbStepIdx
  split_ifs with h
  · exact Nat.find_spec h
  · exact False.elim (h (exists_orbStepPred hr hrx))

/-- Simultaneously list-colors all periodic orbits of `f : X → Option X` in `Fin 3` when every
periodic vertex has palette size `≥ 2` and every odd-period canonical orbit has either a size-`3`
palette or two distinct palettes. -/
lemma color_periodic_orbits_fin3 {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → Option X) (hne_self : ∀ x : X, f x ≠ some x)
    (L : X → Finset (Fin 3)) (hL : ∀ x : X, isPeriodic f x → 2 ≤ #(L x))
    (hodd : ∀ r : X, isOddPeriodic f r → orbRep f r = r →
      (∃ m < minPeriod f r, ∃ x : X, iterOpt f m r = some x ∧ #(L x) = 3) ∨
      (∃ m₁ < minPeriod f r, ∃ m₂ < minPeriod f r, ∃ x₁ x₂ : X,
        iterOpt f m₁ r = some x₁ ∧ iterOpt f m₂ r = some x₂ ∧ L x₁ ≠ L x₂)) :
    ∃ col : X → Fin 3,
      (∀ x : X, isPeriodic f x → col x ∈ L x) ∧
      (∀ x y : X, isPeriodic f x → f x = some y → col x ≠ col y) := by
  classical
  have hex_orb : ∀ r : X, isPeriodic f r → orbRep f r = r →
      ∃ c_r : ℕ → Fin 3,
        (∀ t < minPeriod f r, ∀ z : X, iterOpt f t r = some z → c_r t ∈ L z) ∧
        (∀ t < minPeriod f r, c_r t ≠ c_r ((t + 1) % minPeriod f r)) := by
    intro r hr hrep
    have hk2 : 2 ≤ minPeriod f r := minPeriod_ge_two_of_ne_self hne_self hr
    set k := minPeriod f r
    let cyc : Fin k → X := fun t => (iterOpt_isSome_of_isPeriodic hr t.1).choose
    have hcyc : ∀ t : Fin k, iterOpt f t.1 r = some (cyc t) ∧ isPeriodic f (cyc t) :=
      fun t => (iterOpt_isSome_of_isPeriodic hr t.1).choose_spec
    have hL_cyc : ∀ t : Fin k, 2 ≤ #(L (cyc t)) := fun t => hL (cyc t) (hcyc t).2
    have hcond : k % 2 = 0 ∨ (∃ t : Fin k, #(L (cyc t)) = 3) ∨
        (∃ t₁ t₂ : Fin k, L (cyc t₁) ≠ L (cyc t₂)) := by
      by_cases hev : k % 2 = 0
      · exact Or.inl hev
      · have hod : isOddPeriodic f r := ⟨hr, by omega⟩
        rcases hodd r hod hrep with
          ⟨m, hm, z, hmz, hz3⟩ | ⟨m₁, hm₁, m₂, hm₂, z₁, z₂, h1, h2, hne⟩
        · have hcz : cyc ⟨m, hm⟩ = z := Option.some.inj ((hcyc ⟨m, hm⟩).1.symm.trans hmz)
          exact Or.inr (Or.inl ⟨⟨m, hm⟩, by rw [hcz]; exact hz3⟩)
        · have hc1 : cyc ⟨m₁, hm₁⟩ = z₁ := Option.some.inj ((hcyc ⟨m₁, hm₁⟩).1.symm.trans h1)
          have hc2 : cyc ⟨m₂, hm₂⟩ = z₂ := Option.some.inj ((hcyc ⟨m₂, hm₂⟩).1.symm.trans h2)
          exact Or.inr (Or.inr ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩, by rwa [hc1, hc2]⟩)
    rcases cycle_choosable_fin3 hk2 (fun t => L (cyc t)) hL_cyc hcond with
      ⟨col_k, hmem_k, hadj_k⟩
    refine ⟨fun n => col_k ⟨n % k, Nat.mod_lt n (by omega)⟩, ?_, ?_⟩
    · intro t ht z htz
      dsimp only
      have hcz : cyc ⟨t, ht⟩ = z := Option.some.inj ((hcyc ⟨t, ht⟩).1.symm.trans htz)
      have hidx : (⟨t % k, Nat.mod_lt t (by omega)⟩ : Fin k) = ⟨t, ht⟩ :=
        Fin.ext (Nat.mod_eq_of_lt ht)
      rw [hidx, ← hcz]
      exact hmem_k ⟨t, ht⟩
    · intro t ht
      dsimp only
      have h1 : (⟨t % k, Nat.mod_lt t (by omega)⟩ : Fin k) = ⟨t, ht⟩ :=
        Fin.ext (Nat.mod_eq_of_lt ht)
      have h2 : (⟨((t + 1) % k) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
          ⟨(t + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext (Nat.mod_mod _ _)
      rw [h1, h2]
      exact hadj_k ⟨t, ht⟩
  let c_orb : X → ℕ → Fin 3 := fun r n =>
    if h : isPeriodic f r ∧ orbRep f r = r then (hex_orb r h.1 h.2).choose n else 0
  refine ⟨fun x => c_orb (orbRep f x) (orbStepIdx f (orbRep f x) x), ?_, ?_⟩
  · intro x hx
    dsimp only
    set r := orbRep f x
    have hxr : sameOrb f x r := orbRep_sameOrb f x
    have hrx : sameOrb f r x := sameOrb_symm hx hxr
    have hr_per : isPeriodic f r := sameOrb_isPeriodic hx hxr
    have hr_rep : orbRep f r = r := (orbRep_eq_of_sameOrb hx hxr).symm
    have hr_and : isPeriodic f r ∧ orbRep f r = r := ⟨hr_per, hr_rep⟩
    rcases orbStepIdx_spec hr_per hrx with ⟨ht_lt, ht_eq⟩
    have hc_eq : c_orb r (orbStepIdx f r x) =
        (hex_orb r hr_per hr_rep).choose (orbStepIdx f r x) := by
      dsimp only [c_orb]; split_ifs; rfl
    rw [hc_eq]
    exact (hex_orb r hr_per hr_rep).choose_spec.1 _ ht_lt x ht_eq
  · intro x y hx hfx
    dsimp only
    have hxy : sameOrb f x y := ⟨1, (iterOpt_one f x).trans hfx⟩
    have hrep_eq : orbRep f x = orbRep f y := orbRep_eq_of_sameOrb hx hxy
    rw [← hrep_eq]
    set r := orbRep f x
    have hxr : sameOrb f x r := orbRep_sameOrb f x
    have hrx : sameOrb f r x := sameOrb_symm hx hxr
    have hr_per : isPeriodic f r := sameOrb_isPeriodic hx hxr
    have hr_rep : orbRep f r = r := (orbRep_eq_of_sameOrb hx hxr).symm
    have hr_and : isPeriodic f r ∧ orbRep f r = r := ⟨hr_per, hr_rep⟩
    have hry : sameOrb f r y := sameOrb_trans hrx hxy
    rcases orbStepIdx_spec hr_per hrx with ⟨htx_lt, htx_eq⟩
    rcases orbStepIdx_spec hr_per hry with ⟨hty_lt, hty_eq⟩
    have hstep_y : iterOpt f ((orbStepIdx f r x + 1) % minPeriod f r) r = some y := by
      rw [← iterOpt_mod_minPeriod hr_per (orbStepIdx f r x + 1),
        iterOpt_add f (orbStepIdx f r x) 1 r, htx_eq]
      exact (iterOpt_one f x).trans hfx
    have hty_mod : orbStepIdx f r y = (orbStepIdx f r x + 1) % minPeriod f r := by
      rcases minPeriod_spec hr_per with ⟨hk1, _⟩
      exact iterOpt_injOn_lt_minPeriod hr_per hty_lt (Nat.mod_lt _ (by omega))
        (hty_eq.trans hstep_y.symm)
    have hc1 : c_orb r (orbStepIdx f r x) =
        (hex_orb r hr_per hr_rep).choose (orbStepIdx f r x) := by
      dsimp only [c_orb]; split_ifs; rfl
    have hc2 : c_orb r (orbStepIdx f r y) =
        (hex_orb r hr_per hr_rep).choose (orbStepIdx f r y) := by
      dsimp only [c_orb]; split_ifs; rfl
    rw [hc1, hc2, hty_mod]
    exact (hex_orb r hr_per hr_rep).choose_spec.2 _ htx_lt

/-! ### Section 9c: Periodic Outside Edges and Odd-Orbit `B`-Diversity -/

noncomputable def periodicOutEdge {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax2 : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ)
    {i : Fin q} {a : lonelyA R φ i} (ha : isPeriodic (parentA R φ i) a) : bipEdges R :=
  (lonelyA_parent_triple hA3 hφ hmax2
    (isPeriodic_parent_isSome ha).choose_spec).choose_spec.choose

lemma periodicOutEdge_spec {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax2 : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ)
    {i : Fin q} {a : lonelyA R φ i} (ha : isPeriodic (parentA R φ i) a) :
    periodicOutEdge hA3 hφ hmax2 ha ∈ incEdges R a.1 ∧
      φ (periodicOutEdge hA3 hφ hmax2 ha) ≠ i ∧
      (∀ u : lonelyA R φ i, (lonelyEdge u).1.2 ≠ (periodicOutEdge hA3 hφ hmax2 ha).1.2) ∧
      (∀ g : bipEdges R, φ g = i → g.1.2 = (periodicOutEdge hA3 hφ hmax2 ha).1.2 →
        g.1.1 ∈ type1Verts R φ) := by
  unfold periodicOutEdge
  rcases (lonelyA_parent_triple hA3 hφ hmax2
    (isPeriodic_parent_isSome ha).choose_spec).choose_spec.choose_spec with
    ⟨_, _, _, hinc, _, _, heo_ni, hout_lon, hout_t1⟩
  refine ⟨?_, heo_ni, hout_lon, hout_t1⟩
  have mem_of_eq : ∀ {s₁ s₂ : Finset (bipEdges R)} {x : bipEdges R},
      s₁ = s₂ → x ∈ s₂ → x ∈ s₁ := by rintro _ _ _ rfl h; exact h
  exact mem_of_eq hinc (by simp)

/-- A non-lonely `i`-edge conflicts with `lonelyEdge a` (`a` periodic) iff it shares the outside
`B`-endpoint `(periodicOutEdge ... ha).1.2`. -/
lemma periodic_snl_conflict_iff {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax2 : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ)
    {i : Fin q} {a : lonelyA R φ i} (ha : isPeriodic (parentA R φ i) a)
    {g : bipEdges R} (hgi : φ g = i) (hgnl : g.1.1 ∉ lonelyA R φ i) :
    BipConflict R (lonelyEdge a).1 g.1 ↔
      g.1.2 = (periodicOutEdge hA3 hφ hmax2 ha).1.2 := by
  rcases periodicOutEdge_spec hA3 hφ hmax2 ha with ⟨heo_inc, _, _, _⟩
  set eo := periodicOutEdge hA3 hφ hmax2 ha
  constructor
  · rintro ⟨hne_val, hr1 | hr2⟩
    · rw [lonelyEdge_fst a] at hr1
      let eg : bipEdges R := ⟨(a.1, g.1.2), mem_bipEdges.mpr hr1⟩
      have heg_inc : eg ∈ incEdges R a.1 := mem_incEdges.mpr rfl
      rcases (lonelyA_parent_triple hA3 hφ hmax2
        (isPeriodic_parent_isSome ha).choose_spec).choose_spec.choose_spec with
        ⟨_, _, _, hinc, hen_b, _, _, _, _⟩
      change incEdges R a.1 = {lonelyEdge a, _, eo} at hinc
      rw [hinc] at heg_inc
      rcases mem_insert.mp heg_inc with heq0 | heg2
      · have hgb : g.1.2 = (lonelyEdge a).1.2 := by
          change eg.1.2 = (lonelyEdge a).1.2
          exact congrArg (fun x : bipEdges R => x.1.2) heq0
        have hgeq : g = lonelyEdge a :=
          hφ g (lonelyEdge a) hgb (hgi.trans (lonelyEdge_color a).symm)
        exact False.elim (hne_val (congrArg Subtype.val hgeq.symm))
      · rcases mem_insert.mp heg2 with heqn | heqo
        · have hgb : g.1.2 = (lonelyEdge (isPeriodic_parent_isSome ha).choose).1.2 :=
            (congrArg (fun x : bipEdges R => x.1.2) heqn).trans hen_b
          have hgeq : g = lonelyEdge (isPeriodic_parent_isSome ha).choose :=
            hφ g _ hgb (hgi.trans (lonelyEdge_color _).symm)
          have hg_fst : g.1.1 = ((isPeriodic_parent_isSome ha).choose).1 :=
            (congrArg (fun x : bipEdges R => x.1.1) hgeq).trans (lonelyEdge_fst _)
          exact False.elim (hgnl (hg_fst ▸ (isPeriodic_parent_isSome ha).choose.2))
        · change eg.1.2 = eo.1.2
          exact congrArg (fun x : bipEdges R => x.1.2) (mem_singleton.mp heqo)
    · exfalso
      have hga : g.1.1 ≠ (lonelyEdge a).1.1 := fun h => by
        rw [lonelyEdge_fst a] at h
        exact hgnl (h ▸ a.2)
      have ha_not1 : (lonelyEdge a).1.1 ∉ type1Verts R φ := by
        rw [lonelyEdge_fst a, mem_type1Verts]
        have ht2 := mem_type2Verts.mp (mem_filter.mp a.2).2.1
        omega
      rcases conflict_via_b_properties hA3 hφ hmax2 (lonelyEdge_color a) hgi ha_not1 hga hr2 with
        ⟨_, _, hlon⟩
      have ha1 : #(incIn R φ i (lonelyEdge a).1.1) = 1 := by
        rw [lonelyEdge_fst a]; exact (mem_filter.mp a.2).2.2
      exact hgnl (hlon ha1)
  · intro hgb
    refine ⟨fun h => hgnl ?_, Or.inl ?_⟩
    · have hf : g.1.1 = a.1 := (congrArg Prod.fst h.symm).trans (lonelyEdge_fst a)
      exact hf ▸ a.2
    · rw [lonelyEdge_fst a, hgb, ← mem_incEdges.mp heo_inc]
      exact mem_bipEdges.mp eo.2

/-- Every odd-period orbit in `lonelyA R φ i` touches at least `3` distinct outside `B`-vertices. -/
lemma odd_orbit_three_distinct_outB {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax3 : ∀ ψ, IsBSingular R q ψ → score3 R ψ ≤ score3 R φ)
    (hmax2 : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ)
    {i : Fin q} {r : lonelyA R φ i} (hr : isPeriodic (parentA R φ i) r)
    (hodd : minPeriod (parentA R φ i) r % 2 = 1) :
    3 ≤ #(univ.image fun t : Fin (minPeriod (parentA R φ i) r) =>
      (periodicOutEdge hA3 hφ hmax2
        (iterOpt_isSome_of_isPeriodic hr t.1).choose_spec.2).1.2) := by
  let f := parentA R φ i
  rcases minPeriod_spec hr with ⟨hk1, _⟩
  set k := minPeriod f r
  let cyc : Fin k → lonelyA R φ i := fun t => (iterOpt_isSome_of_isPeriodic hr t.1).choose
  have hcyc : ∀ t : Fin k, iterOpt f t.1 r = some (cyc t) ∧ isPeriodic f (cyc t) :=
    fun t => (iterOpt_isSome_of_isPeriodic hr t.1).choose_spec
  have hstep : ∀ t : Fin k,
      f (cyc t) = some (cyc ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    let t1 : Fin k := ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hm := (hcyc t1).1
    rw [← iterOpt_mod_minPeriod hr (t.1 + 1), iterOpt_add f t.1 1 r, (hcyc t).1] at hm
    exact (iterOpt_one f (cyc t)).symm.trans hm
  refine three_le_card_image_of_odd_no_adj_eq hodd _ ?_
  intro t
  let t1 : Fin k := ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
  let t2 : Fin k := ⟨(t1.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
  have hod_t : isOddPeriodic f (cyc t) := by
    refine ⟨(hcyc t).2, ?_⟩
    rw [minPeriod_eq_of_sameOrb hr ⟨t.1, (hcyc t).1⟩]
    exact hodd
  rcases periodicOutEdge_spec hA3 hφ hmax2 (hcyc t).2 with ⟨heo0_inc, heo0_ni, hout0, _⟩
  rcases periodicOutEdge_spec hA3 hφ hmax2 (hcyc t1).2 with ⟨heo1_inc, heo1_ni, hout1, _⟩
  exact consecutive_outside_ne_of_odd_period hA3 hφ hmax3 hod_t (hstep t) (hstep t1)
    heo0_inc heo0_ni (hout0 (cyc t1)).symm heo1_inc heo1_ni (hout1 (cyc t2)).symm

/-- Assigns pairwise distinct `Fin 3` colors to the `3` incident edges of each Type-1 vertex `w`,
placing `col_star w` on `w`'s chosen primary incident edge `pri w` when present. -/
lemma triplex_edge_coloring_of_star_primary {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ) (i : Fin q)
    (pri : type1Verts R φ → Option (bipEdges R))
    (hpri : ∀ (w : type1Verts R φ) (g : bipEdges R), pri w = some g → g ∈ incEdges R w.1)
    (col_star : type1Verts R φ → Fin 3) :
    ∃ c_trip : bipEdges R → Fin 3,
      (∀ x ∈ univ.filter (fun e => φ e = i ∧ e.1.1 ∈ type1Verts R φ),
       ∀ y ∈ univ.filter (fun e => φ e = i ∧ e.1.1 ∈ type1Verts R φ),
       BipConflict R x.1 y.1 → c_trip x ≠ c_trip y) ∧
      (∀ (w : type1Verts R φ) (g : bipEdges R),
        pri w = some g → c_trip g = col_star w) := by
  classical
  have hex_loc : ∀ w : type1Verts R φ, ∃ loc : bipEdges R → Fin 3,
      (∀ x ∈ incEdges R w.1, ∀ y ∈ incEdges R w.1, x ≠ y → loc x ≠ loc y) ∧
      (∀ g : bipEdges R, pri w = some g → loc g = col_star w) := by
    intro w
    cases hpw : pri w with
    | none =>
      let eqv := Fintype.equivFin (incEdges R w.1)
      have hc3 : Fintype.card (incEdges R w.1) = 3 := by
        rw [Fintype.card_coe, card_incEdges, hA3 w.1]
      refine ⟨fun e => if he : e ∈ incEdges R w.1 then
        ⟨(eqv ⟨e, he⟩).1, (eqv ⟨e, he⟩).2.trans_eq hc3⟩ else 0, ?_, ?_⟩
      · intro x hx y hy hxy
        dsimp only
        split_ifs
        intro heq
        have hval : (eqv ⟨x, hx⟩).1 = (eqv ⟨y, hy⟩).1 :=
          congrArg (Fin.val : Fin 3 → ℕ) heq
        exact hxy (congrArg Subtype.val (eqv.injective (Fin.ext hval)))
      · intro _ hg; cases hg
    | some g0 =>
      have hg0_inc : g0 ∈ incEdges R w.1 := hpri w g0 hpw
      rcases incEdges_eq_triple_of_mem (hA3 w.1) hg0_inc with ⟨e₁, e₂, h01, h02, h12, hinc⟩
      let c0 := col_star w
      let c1 : Fin 3 := ⟨(c0.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩
      let c2 : Fin 3 := ⟨(c0.1 + 2) % 3, Nat.mod_lt _ (by omega)⟩
      have hc01 : c0 ≠ c1 := fun h => by have := congrArg Fin.val h; dsimp [c1] at this; omega
      have hc02 : c0 ≠ c2 := fun h => by have := congrArg Fin.val h; dsimp [c2] at this; omega
      have hc12 : c1 ≠ c2 := fun h => by have := congrArg Fin.val h; dsimp [c1, c2] at this; omega
      refine ⟨fun e => if e = g0 then c0 else if e = e₁ then c1 else c2, ?_, ?_⟩
      · intro x hx y hy hxy
        dsimp only
        rw [hinc] at hx hy
        rcases mem_insert.mp hx with rfl | hx1
        · rcases mem_insert.mp hy with rfl | hy1
          · exact False.elim (hxy rfl)
          · rcases mem_insert.mp hy1 with rfl | hy2
            · simp [h01.symm, hc01]
            · rcases mem_singleton.mp hy2 with rfl
              simp [h02.symm, h12.symm, hc02]
        · rcases mem_insert.mp hx1 with rfl | hx2
          · rcases mem_insert.mp hy with rfl | hy1
            · simp [h01.symm, hc01.symm]
            · rcases mem_insert.mp hy1 with rfl | hy2
              · exact False.elim (hxy rfl)
              · rcases mem_singleton.mp hy2 with rfl
                simp [h01.symm, h02.symm, h12.symm, hc12]
          · rcases mem_singleton.mp hx2 with rfl
            rcases mem_insert.mp hy with rfl | hy1
            · simp [h02.symm, h12.symm, hc02.symm]
            · rcases mem_insert.mp hy1 with rfl | hy2
              · simp [h01.symm, h02.symm, h12.symm, hc12.symm]
              · rcases mem_singleton.mp hy2 with rfl
                exact False.elim (hxy rfl)
      · intro g hg
        dsimp only
        have hgg : g = g0 := Option.some.inj hg.symm
        subst hgg
        simp [c0]
  let locFn : type1Verts R φ → bipEdges R → Fin 3 := fun w => (hex_loc w).choose
  refine ⟨fun e => if hw : e.1.1 ∈ type1Verts R φ then locFn ⟨e.1.1, hw⟩ e else 0, ?_, ?_⟩
  · intro x hx y hy hconf
    dsimp only
    rcases (mem_filter.mp hx).2 with ⟨hxi, hx1⟩
    rcases (mem_filter.mp hy).2 with ⟨hyi, hy1⟩
    rcases triplex_cross_star_no_conflict hφ hxi hyi hx1 hy1 hconf with ⟨ha_eq, hne⟩
    have hw_eq : (⟨y.1.1, hy1⟩ : type1Verts R φ) = ⟨x.1.1, hx1⟩ := Subtype.ext ha_eq.symm
    split_ifs
    intro heq
    exact (hex_loc ⟨x.1.1, hx1⟩).choose_spec.1 x (mem_incEdges.mpr rfl) y
      (mem_incEdges.mpr ha_eq.symm) hne (heq.trans (congrArg (fun w => locFn w y) hw_eq))
  · intro w g hg
    dsimp only
    have hg_inc : g ∈ incEdges R w.1 := hpri w g hg
    have hw1 : g.1.1 ∈ type1Verts R φ := (mem_incEdges.mp hg_inc).symm ▸ w.2
    have hw_eq : (⟨g.1.1, hw1⟩ : type1Verts R φ) = w := Subtype.ext (mem_incEdges.mp hg_inc)
    split_ifs
    exact (congrArg (fun u => locFn u g) hw_eq).trans ((hex_loc w).choose_spec.2 g hg)

/-- An odd-period canonical orbit representative `r` in bucket `i` is *locked* if every vertex on
its orbit has an `i`-edge at its outside `B`-neighbor and no Type-1 star touches the orbit at two
distinct outside `B`-neighbors. -/
def isLockedOdd {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax2 : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ)
    (i : Fin q) (r : lonelyA R φ i) : Prop :=
  let f := parentA R φ i
  isOddPeriodic f r ∧ orbRep f r = r ∧
    (∀ m < minPeriod f r, ∀ (a : lonelyA R φ i) (ha : isPeriodic f a),
      iterOpt f m r = some a →
      ∃ g : bipEdges R, φ g = i ∧ g.1.2 = (periodicOutEdge hA3 hφ hmax2 ha).1.2) ∧
    (∀ m₁ < minPeriod f r, ∀ m₂ < minPeriod f r,
      ∀ (a₁ a₂ : lonelyA R φ i) (ha₁ : isPeriodic f a₁) (ha₂ : isPeriodic f a₂)
        (g₁ g₂ : bipEdges R),
      iterOpt f m₁ r = some a₁ → iterOpt f m₂ r = some a₂ →
      φ g₁ = i → g₁.1.2 = (periodicOutEdge hA3 hφ hmax2 ha₁).1.2 →
      φ g₂ = i → g₂.1.2 = (periodicOutEdge hA3 hφ hmax2 ha₂).1.2 →
      g₁.1.1 = g₂.1.1 →
      (periodicOutEdge hA3 hφ hmax2 ha₁).1.2 = (periodicOutEdge hA3 hφ hmax2 ha₂).1.2)

/-- By HYZ Lemma 2.6 (`cross_cycle_star_separation`) across distinct orbits and the locked-star
injectivity condition within a single orbit, any Type-1 vertex `w` has at most one `i`-edge `g`
touching any locked odd orbit. -/
lemma unique_edge_at_locked_star {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax2 : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ)
    {i : Fin q} {r₁ r₂ : lonelyA R φ i}
    (hl1 : isLockedOdd hA3 hφ hmax2 i r₁) (hl2 : isLockedOdd hA3 hφ hmax2 i r₂)
    {m₁ m₂ : ℕ} (hm₁ : m₁ < minPeriod (parentA R φ i) r₁)
    (hm₂ : m₂ < minPeriod (parentA R φ i) r₂)
    {a₁ a₂ : lonelyA R φ i} (ha₁ : isPeriodic (parentA R φ i) a₁)
    (ha₂ : isPeriodic (parentA R φ i) a₂)
    (hit1 : iterOpt (parentA R φ i) m₁ r₁ = some a₁)
    (hit2 : iterOpt (parentA R φ i) m₂ r₂ = some a₂)
    {g₁ g₂ : bipEdges R} (hg1_i : φ g₁ = i)
    (hg1_b : g₁.1.2 = (periodicOutEdge hA3 hφ hmax2 ha₁).1.2)
    (hg2_i : φ g₂ = i)
    (hg2_b : g₂.1.2 = (periodicOutEdge hA3 hφ hmax2 ha₂).1.2)
    (hv_eq : g₁.1.1 = g₂.1.1) : g₁ = g₂ := by
  suffices hb : (periodicOutEdge hA3 hφ hmax2 ha₁).1.2 =
      (periodicOutEdge hA3 hφ hmax2 ha₂).1.2 from
    hφ g₁ g₂ (hg1_b.trans (hb.trans hg2_b.symm)) (hg1_i.trans hg2_i.symm)
  rcases hl1 with ⟨⟨hr1_per, _⟩, hr1_rep, _, hinj1⟩
  rcases hl2 with ⟨⟨hr2_per, _⟩, hr2_rep, _, _⟩
  by_cases hr12 : r₁ = r₂
  · subst hr12
    exact hinj1 m₁ hm₁ m₂ hm₂ a₁ a₂ ha₁ ha₂ g₁ g₂ hit1 hit2 hg1_i hg1_b hg2_i hg2_b hv_eq
  · have hdisj : ∀ m : ℕ, iterOpt (parentA R φ i) m a₁ ≠ some a₂ := by
      intro m hma
      have hrep1 : orbRep (parentA R φ i) a₁ = r₁ :=
        (orbRep_eq_of_sameOrb hr1_per ⟨m₁, hit1⟩).symm.trans hr1_rep
      have hrep2 : orbRep (parentA R φ i) a₂ = r₂ :=
        (orbRep_eq_of_sameOrb hr2_per ⟨m₂, hit2⟩).symm.trans hr2_rep
      exact hr12 (hrep1.symm.trans ((orbRep_eq_of_sameOrb ha₁ ⟨m, hma⟩).trans hrep2))
    have hp1 := (isPeriodic_parent_isSome ha₁).choose_spec
    have hp2 := (isPeriodic_parent_isSome ha₂).choose_spec
    rcases periodicOutEdge_spec hA3 hφ hmax2 ha₁ with ⟨heo1_inc, heo1_ni, hout1, ht1_1⟩
    rcases periodicOutEdge_spec hA3 hφ hmax2 ha₂ with ⟨heo2_inc, heo2_ni, hout2, _⟩
    exact cross_cycle_star_separation hA3 hφ hmax2 ha₁ hp1 ha₂ hp2 hdisj
      heo1_inc heo1_ni (hout1 _).symm heo2_inc heo2_ni (hout2 _).symm
      hg1_i hg1_b hg2_i hg2_b hv_eq (ht1_1 g₁ hg1_i hg1_b)

noncomputable def lockedHyperedge {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax2 : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ)
    (i : Fin q) (r : lonelyA R φ i) : Finset (type1Verts R φ) :=
  by
    classical
    exact univ.filter fun w : type1Verts R φ =>
      ∃ m < minPeriod (parentA R φ i) r,
      ∃ (a : lonelyA R φ i) (ha : isPeriodic (parentA R φ i) a) (g : bipEdges R),
        iterOpt (parentA R φ i) m r = some a ∧ φ g = i ∧
        g.1.2 = (periodicOutEdge hA3 hφ hmax2 ha).1.2 ∧ g.1.1 = w.1

lemma mem_lockedHyperedge {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    {hA3 : ∀ a : α, #(bNhds R a) = 3}
    {φ : bipEdges R → Fin q} {hφ : IsBSingular R q φ}
    {hmax2 : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ}
    {i : Fin q} {r : lonelyA R φ i} {w : type1Verts R φ} :
    w ∈ lockedHyperedge hA3 hφ hmax2 i r ↔
      ∃ m < minPeriod (parentA R φ i) r,
      ∃ (a : lonelyA R φ i) (ha : isPeriodic (parentA R φ i) a) (g : bipEdges R),
        iterOpt (parentA R φ i) m r = some a ∧ φ g = i ∧
        g.1.2 = (periodicOutEdge hA3 hφ hmax2 ha).1.2 ∧ g.1.1 = w.1 := by
  classical
  unfold lockedHyperedge
  simp

/-- Constructs the locked-odd-cycle hypergraph on `type1Verts R φ` together with each Type-1
star's primary `i`-edge `pri w`, proving `3 ≤ #(E_cyc j)` and maximum hypergraph degree `≤ 4`
whenever `q ≤ 5`. -/
lemma locked_hypergraph_bounds {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ} (hq5 : q ≤ 5)
    (hA3 : ∀ a : α, #(bNhds R a) = 3) (hB : ∀ b : β, #(aNhds R b) ≤ q)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax3 : ∀ ψ, IsBSingular R q ψ → score3 R ψ ≤ score3 R φ)
    (hmax2 : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ) (i : Fin q) :
    ∃ (J_set : Finset (lonelyA R φ i)) (pri : type1Verts R φ → Option (bipEdges R)),
      (∀ r : lonelyA R φ i, r ∈ J_set ↔ isLockedOdd hA3 hφ hmax2 i r) ∧
      (∀ (w : type1Verts R φ) (g : bipEdges R), pri w = some g → g ∈ incEdges R w.1) ∧
      (∀ (j : J_set) (w : type1Verts R φ), w ∈ lockedHyperedge hA3 hφ hmax2 i j.1 →
        ∃ m < minPeriod (parentA R φ i) j.1,
        ∃ (a : lonelyA R φ i) (ha : isPeriodic (parentA R φ i) a) (g : bipEdges R),
          iterOpt (parentA R φ i) m j.1 = some a ∧ φ g = i ∧
          g.1.2 = (periodicOutEdge hA3 hφ hmax2 ha).1.2 ∧ pri w = some g) ∧
      (∀ j : J_set, 3 ≤ #(lockedHyperedge hA3 hφ hmax2 i j.1)) ∧
      (∀ w : type1Verts R φ,
        #(univ.filter fun j : J_set => w ∈ lockedHyperedge hA3 hφ hmax2 i j.1) ≤ 4) := by
  classical
  let f := parentA R φ i
  let J_set : Finset (lonelyA R φ i) := univ.filter (isLockedOdd hA3 hφ hmax2 i)
  have hJ_mem : ∀ r, r ∈ J_set ↔ isLockedOdd hA3 hφ hmax2 i r := fun r => by simp [J_set]
  let hasLockedEdge : type1Verts R φ → bipEdges R → Prop := fun w g =>
    ∃ j : J_set, ∃ m < minPeriod f j.1, ∃ (a : lonelyA R φ i) (ha : isPeriodic f a),
      iterOpt f m j.1 = some a ∧ φ g = i ∧
      g.1.2 = (periodicOutEdge hA3 hφ hmax2 ha).1.2 ∧ g.1.1 = w.1
  have huniq_g : ∀ (w : type1Verts R φ) (g₁ g₂ : bipEdges R),
      hasLockedEdge w g₁ → hasLockedEdge w g₂ → g₁ = g₂ := by
    rintro w g₁ g₂ ⟨j₁, m₁, hm₁, a₁, ha₁, hit1, hg1_i, hg1_b, hg1_w⟩
      ⟨j₂, m₂, hm₂, a₂, ha₂, hit2, hg2_i, hg2_b, hg2_w⟩
    exact unique_edge_at_locked_star hA3 hφ hmax2 ((hJ_mem j₁.1).mp j₁.2)
      ((hJ_mem j₂.1).mp j₂.2) hm₁ hm₂ ha₁ ha₂ hit1 hit2 hg1_i hg1_b hg2_i hg2_b
      (hg1_w.trans hg2_w.symm)
  let pri : type1Verts R φ → Option (bipEdges R) := fun w =>
    if h : ∃ g : bipEdges R, hasLockedEdge w g then some h.choose else none
  have hpri_of : ∀ (w : type1Verts R φ) (g : bipEdges R),
      hasLockedEdge w g → pri w = some g := by
    intro w g hg
    dsimp only [pri]
    split_ifs with h
    · exact congrArg some (huniq_g w h.choose g h.choose_spec hg)
    · exact False.elim (h ⟨g, hg⟩)
  refine ⟨J_set, pri, hJ_mem, ?_, ?_, ?_, ?_⟩
  · intro w g hpg
    dsimp only [pri] at hpg
    split_ifs at hpg with h
    have hge : h.choose = g := Option.some.inj hpg
    rcases h.choose_spec with ⟨_, _, _, _, _, _, _, _, hgw⟩
    exact mem_incEdges.mpr (hge ▸ hgw)
  · intro j w hw
    rcases mem_lockedHyperedge.mp hw with ⟨m, hm, a, ha, g, hit, hgi, hgb, hgw⟩
    exact ⟨m, hm, a, ha, g, hit, hgi, hgb,
      hpri_of w g ⟨j, m, hm, a, ha, hit, hgi, hgb, hgw⟩⟩
  · intro j
    rcases (hJ_mem j.1).mp j.2 with ⟨⟨hr_per, hr_odd⟩, _, hall_hit, _⟩
    rcases minPeriod_spec hr_per with ⟨hk1, _⟩
    set k := minPeriod f j.1
    let bFn : Fin k → β := fun t =>
      (periodicOutEdge hA3 hφ hmax2
        (iterOpt_isSome_of_isPeriodic hr_per t.1).choose_spec.2).1.2
    have h3 : 3 ≤ #(univ.image bFn) :=
      odd_orbit_three_distinct_outB hA3 hφ hmax3 hmax2 hr_per hr_odd
    let b0 : β := bFn ⟨0, hk1⟩
    let bOfStar : type1Verts R φ → β := fun w =>
      match pri w with | some g => g.1.2 | none => b0
    have hsub : univ.image bFn ⊆ (lockedHyperedge hA3 hφ hmax2 i j.1).image bOfStar := by
      intro b hb
      rcases mem_image.mp hb with ⟨t, _, rfl⟩
      let a := (iterOpt_isSome_of_isPeriodic hr_per t.1).choose
      have ha_spec := (iterOpt_isSome_of_isPeriodic hr_per t.1).choose_spec
      rcases hall_hit t.1 t.2 a ha_spec.2 ha_spec.1 with ⟨g, hgi, hgb⟩
      have hw1 : g.1.1 ∈ type1Verts R φ :=
        (periodicOutEdge_spec hA3 hφ hmax2 ha_spec.2).2.2.2 g hgi hgb
      let w : type1Verts R φ := ⟨g.1.1, hw1⟩
      have hw_mem : w ∈ lockedHyperedge hA3 hφ hmax2 i j.1 :=
        mem_lockedHyperedge.mpr ⟨t.1, t.2, a, ha_spec.2, g, ha_spec.1, hgi, hgb, rfl⟩
      have hpw : pri w = some g :=
        hpri_of w g ⟨j, t.1, t.2, a, ha_spec.2, ha_spec.1, hgi, hgb, rfl⟩
      refine mem_image.mpr ⟨w, hw_mem, ?_⟩
      dsimp only [bOfStar]; rw [hpw]; exact hgb
    exact h3.trans ((card_le_card hsub).trans card_image_le)
  · intro w
    set S_w := univ.filter fun j : J_set => w ∈ lockedHyperedge hA3 hφ hmax2 i j.1
    by_cases hne : S_w.Nonempty
    · rcases hne with ⟨j₀, hj₀⟩
      rcases mem_lockedHyperedge.mp (mem_filter.mp hj₀).2 with
        ⟨m₀, hm₀, a₀, ha₀, g₀, hit0, hg0_i, hg0_b, hg0_w⟩
      have hpw0 : pri w = some g₀ :=
        hpri_of w g₀ ⟨j₀, m₀, hm₀, a₀, ha₀, hit0, hg0_i, hg0_b, hg0_w⟩
      let x_w : β := g₀.1.2
      have hw_in_x : w.1 ∈ aNhds R x_w := mem_aNhds.mpr (hg0_w ▸ mem_bipEdges.mp g₀.2)
      have hex_a : ∀ j : J_set, j ∈ S_w →
          ∃ a : α, a ∈ (aNhds R x_w).erase w.1 ∧
            ∃ u : lonelyA R φ i, u.1 = a ∧ sameOrb f j.1 u := by
        intro j hj
        rcases mem_lockedHyperedge.mp (mem_filter.mp hj).2 with
          ⟨m, hm, a, ha, g, hit, hgi, hgb, hgw⟩
        have hpg : pri w = some g := hpri_of w g ⟨j, m, hm, a, ha, hit, hgi, hgb, hgw⟩
        have hgg0 : g = g₀ := Option.some.inj (hpg.symm.trans hpw0)
        have hout_xw : (periodicOutEdge hA3 hφ hmax2 ha).1.2 = x_w :=
          hgb.symm.trans (congrArg (fun e : bipEdges R => e.1.2) hgg0)
        have heo_inc : periodicOutEdge hA3 hφ hmax2 ha ∈ incEdges R a.1 :=
          (periodicOutEdge_spec hA3 hφ hmax2 ha).1
        have ha_in_x : a.1 ∈ aNhds R x_w := by
          rw [mem_aNhds, ← hout_xw, ← mem_incEdges.mp heo_inc]
          exact mem_bipEdges.mp (periodicOutEdge hA3 hφ hmax2 ha).2
        have ha_ne_w : a.1 ≠ w.1 := fun h => by
          have ht2 := mem_type2Verts.mp (mem_filter.mp a.2).2.1
          have ht1 := mem_type1Verts.mp (h ▸ w.2); omega
        exact ⟨a.1, mem_erase.mpr ⟨ha_ne_w, ha_in_x⟩, a, rfl, m, hit⟩
      let pickA : {j // j ∈ S_w} → α := fun j => (hex_a j.1 j.2).choose
      have hpick_inj : Function.Injective pickA := by
        intro j₁ j₂ heq
        rcases (hex_a j₁.1 j₁.2).choose_spec with ⟨_, u₁, hu₁, hso1⟩
        rcases (hex_a j₂.1 j₂.2).choose_spec with ⟨_, u₂, hu₂, hso2⟩
        have hu12 : u₁ = u₂ := Subtype.ext (hu₁.trans (heq.trans hu₂.symm))
        subst hu12
        rcases (hJ_mem j₁.1.1).mp j₁.1.2 with ⟨⟨hp1, _⟩, hrep1, _, _⟩
        rcases (hJ_mem j₂.1.1).mp j₂.1.2 with ⟨⟨hp2, _⟩, hrep2, _, _⟩
        have hr1 : orbRep f u₁ = j₁.1.1 := (orbRep_eq_of_sameOrb hp1 hso1).symm.trans hrep1
        have hr2 : orbRep f u₁ = j₂.1.1 := (orbRep_eq_of_sameOrb hp2 hso2).symm.trans hrep2
        exact Subtype.ext (Subtype.ext (hr1.symm.trans hr2))
      have hsub_a : S_w.attach.image pickA ⊆ (aNhds R x_w).erase w.1 := by
        intro a ha; rcases mem_image.mp ha with ⟨j, _, rfl⟩; exact (hex_a j.1 j.2).choose_spec.1
      calc #S_w = #S_w.attach := by simp
        _ = #(S_w.attach.image pickA) := (card_image_of_injective _ hpick_inj).symm
        _ ≤ #((aNhds R x_w).erase w.1) := card_le_card hsub_a
        _ = #(aNhds R x_w) - 1 := card_erase_of_mem hw_in_x
        _ ≤ 4 := by have := hB x_w; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; omega

/-- Characterizes the available `Fin 3` palette of `lonelyEdge a` (`a` periodic) against the
non-lonely coloring `c_nl`. -/
lemma periodic_palette_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax2 : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ)
    {i : Fin q} {c_trip c_nl : bipEdges R → Fin 3}
    (hc_nl_trip : ∀ x ∈ univ.filter (fun e => φ e = i ∧ e.1.1 ∈ type1Verts R φ),
      c_nl x = c_trip x)
    {a : lonelyA R φ i} (ha : isPeriodic (parentA R φ i) a)
    (filt : Finset (bipEdges R))
    (hfilt : ∀ g : bipEdges R, g ∈ filt ↔
      (φ g = i ∧ g.1.1 ∉ lonelyA R φ i) ∧ BipConflict R (lonelyEdge a).1 g.1) :
    (∀ g : bipEdges R, φ g = i → g.1.2 = (periodicOutEdge hA3 hφ hmax2 ha).1.2 →
      univ \ (filt.image c_nl) = univ.erase (c_trip g)) ∧
    ((¬ ∃ g : bipEdges R, φ g = i ∧ g.1.2 = (periodicOutEdge hA3 hφ hmax2 ha).1.2) →
      univ \ (filt.image c_nl) = univ) := by
  refine ⟨fun g hgi hgb => ?_, fun hno => ?_⟩
  · have hg_t1 : g.1.1 ∈ type1Verts R φ :=
      (periodicOutEdge_spec hA3 hφ hmax2 ha).2.2.2 g hgi hgb
    have hg_nl : g.1.1 ∉ lonelyA R φ i := fun hl => by
      have ht1 := mem_type1Verts.mp hg_t1
      have ht2 := mem_type2Verts.mp (mem_filter.mp hl).2.1; omega
    have hfilt_eq : filt = {g} := by
      ext g'; rw [hfilt g', mem_singleton]; constructor
      · rintro ⟨⟨hg'i, hg'nl⟩, hconf⟩
        have hg'b := (periodic_snl_conflict_iff hA3 hφ hmax2 ha hg'i hg'nl).mp hconf
        exact hφ g' g (hg'b.trans hgb.symm) (hg'i.trans hgi.symm)
      · rintro rfl
        exact ⟨⟨hgi, hg_nl⟩, (periodic_snl_conflict_iff hA3 hφ hmax2 ha hgi hg_nl).mpr hgb⟩
    rw [hfilt_eq, image_singleton, hc_nl_trip g (mem_filter.mpr ⟨mem_univ _, hgi, hg_t1⟩)]
    ext c; simp only [mem_sdiff, mem_erase, mem_univ, mem_singleton, true_and, and_true]
  · have hfilt_emp : filt = ∅ := by
      ext g'; rw [hfilt g']; simp only [notMem_empty, iff_false, not_and]
      rintro ⟨hg'i, hg'nl⟩ hconf
      exact hno ⟨g', hg'i, (periodic_snl_conflict_iff hA3 hφ hmax2 ha hg'i hg'nl).mp hconf⟩
    rw [hfilt_emp, image_empty, sdiff_empty]

/-- Verifies the `color_periodic_orbits_fin3` odd-orbit condition from a valid locked-hypergraph
star coloring `col_star`. -/
lemma odd_orbit_palette_cond {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ}
    (hA3 : ∀ a : α, #(bNhds R a) = 3)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax2 : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ)
    {i : Fin q} {J_set : Finset (lonelyA R φ i)}
    (hJ_mem : ∀ r : lonelyA R φ i, r ∈ J_set ↔ isLockedOdd hA3 hφ hmax2 i r)
    {pri : type1Verts R φ → Option (bipEdges R)}
    (hpri_witness : ∀ (j : J_set) (w : type1Verts R φ),
      w ∈ lockedHyperedge hA3 hφ hmax2 i j.1 →
      ∃ m < minPeriod (parentA R φ i) j.1,
      ∃ (a : lonelyA R φ i) (ha : isPeriodic (parentA R φ i) a) (g : bipEdges R),
        iterOpt (parentA R φ i) m j.1 = some a ∧ φ g = i ∧
        g.1.2 = (periodicOutEdge hA3 hφ hmax2 ha).1.2 ∧ pri w = some g)
    {col_star : type1Verts R φ → Fin 3}
    (hcol_star : ∀ j : J_set,
      ∃ u ∈ lockedHyperedge hA3 hφ hmax2 i j.1,
      ∃ v ∈ lockedHyperedge hA3 hφ hmax2 i j.1, col_star u ≠ col_star v)
    {c_trip c_nl : bipEdges R → Fin 3}
    (hc_trip : ∀ x ∈ univ.filter (fun e => φ e = i ∧ e.1.1 ∈ type1Verts R φ),
      ∀ y ∈ univ.filter (fun e => φ e = i ∧ e.1.1 ∈ type1Verts R φ),
      BipConflict R x.1 y.1 → c_trip x ≠ c_trip y)
    (hc_pri : ∀ (w : type1Verts R φ) (g : bipEdges R), pri w = some g → c_trip g = col_star w)
    (hc_nl_trip : ∀ x ∈ univ.filter (fun e => φ e = i ∧ e.1.1 ∈ type1Verts R φ),
      c_nl x = c_trip x)
    (filt : lonelyA R φ i → Finset (bipEdges R))
    (hfilt : ∀ (a : lonelyA R φ i) (g : bipEdges R), g ∈ filt a ↔
      (φ g = i ∧ g.1.1 ∉ lonelyA R φ i) ∧ BipConflict R (lonelyEdge a).1 g.1)
    (L : lonelyA R φ i → Finset (Fin 3))
    (hL_def : ∀ a : lonelyA R φ i, L a = univ \ ((filt a).image c_nl))
    (r : lonelyA R φ i) (hod : isOddPeriodic (parentA R φ i) r)
    (hrep : orbRep (parentA R φ i) r = r) :
    (∃ m < minPeriod (parentA R φ i) r,
      ∃ a : lonelyA R φ i, iterOpt (parentA R φ i) m r = some a ∧ #(L a) = 3) ∨
    (∃ m₁ < minPeriod (parentA R φ i) r, ∃ m₂ < minPeriod (parentA R φ i) r,
      ∃ a₁ a₂ : lonelyA R φ i,
        iterOpt (parentA R φ i) m₁ r = some a₁ ∧
        iterOpt (parentA R φ i) m₂ r = some a₂ ∧ L a₁ ≠ L a₂) := by
  classical
  let f := parentA R φ i
  have erase_ne : ∀ {c₁ c₂ : Fin 3}, c₁ ≠ c₂ →
      (univ.erase c₁ : Finset (Fin 3)) ≠ univ.erase c₂ := by
    intro c₁ c₂ hne heq
    have hm : c₁ ∈ (univ.erase c₂ : Finset (Fin 3)) := mem_erase.mpr ⟨hne, mem_univ c₁⟩
    rw [← heq] at hm
    exact (mem_erase.mp hm).1 rfl
  by_cases hlock : isLockedOdd hA3 hφ hmax2 i r
  · let j : J_set := ⟨r, (hJ_mem r).mpr hlock⟩
    rcases hcol_star j with ⟨u, hu, v, hv, huv_ne⟩
    rcases hpri_witness j u hu with ⟨m₁, hm₁, a₁, ha₁, g₁, hit1, hg1_i, hg1_b, hpu⟩
    rcases hpri_witness j v hv with ⟨m₂, hm₂, a₂, ha₂, g₂, hit2, hg2_i, hg2_b, hpv⟩
    have hLa1 : L a₁ = univ.erase (c_trip g₁) :=
      (hL_def a₁).trans
        ((periodic_palette_eq hA3 hφ hmax2 hc_nl_trip ha₁ (filt a₁) (hfilt a₁)).1 g₁ hg1_i hg1_b)
    have hLa2 : L a₂ = univ.erase (c_trip g₂) :=
      (hL_def a₂).trans
        ((periodic_palette_eq hA3 hφ hmax2 hc_nl_trip ha₂ (filt a₂) (hfilt a₂)).1 g₂ hg2_i hg2_b)
    refine Or.inr ⟨m₁, hm₁, m₂, hm₂, a₁, a₂, hit1, hit2, ?_⟩
    rw [hLa1, hLa2]
    exact erase_ne (by rw [hc_pri u g₁ hpu, hc_pri v g₂ hpv]; exact huv_ne)
  · by_cases hall : ∀ m < minPeriod f r, ∀ (a : lonelyA R φ i) (ha : isPeriodic f a),
        iterOpt f m r = some a →
        ∃ g : bipEdges R, φ g = i ∧ g.1.2 = (periodicOutEdge hA3 hφ hmax2 ha).1.2
    · have hnot_inj : ¬ ∀ m₁ < minPeriod f r, ∀ m₂ < minPeriod f r,
          ∀ (a₁ a₂ : lonelyA R φ i) (ha₁ : isPeriodic f a₁) (ha₂ : isPeriodic f a₂)
            (g₁ g₂ : bipEdges R),
          iterOpt f m₁ r = some a₁ → iterOpt f m₂ r = some a₂ →
          φ g₁ = i → g₁.1.2 = (periodicOutEdge hA3 hφ hmax2 ha₁).1.2 →
          φ g₂ = i → g₂.1.2 = (periodicOutEdge hA3 hφ hmax2 ha₂).1.2 →
          g₁.1.1 = g₂.1.1 →
          (periodicOutEdge hA3 hφ hmax2 ha₁).1.2 = (periodicOutEdge hA3 hφ hmax2 ha₂).1.2 :=
        fun hinj => hlock ⟨hod, hrep, hall, hinj⟩
      simp only [not_forall] at hnot_inj
      rcases hnot_inj with ⟨m₁, hm₁, m₂, hm₂, a₁, a₂, ha₁, ha₂, g₁, g₂,
        hit1, hit2, hg1_i, hg1_b, hg2_i, hg2_b, hv_eq, hb_ne⟩
      have hg1_t1 : g₁.1.1 ∈ type1Verts R φ :=
        (periodicOutEdge_spec hA3 hφ hmax2 ha₁).2.2.2 g₁ hg1_i hg1_b
      have hg2_t1 : g₂.1.1 ∈ type1Verts R φ := hv_eq ▸ hg1_t1
      have hg12_conf : BipConflict R g₁.1 g₂.1 := by
        refine ⟨fun h => hb_ne (hg1_b.symm.trans ((congrArg Prod.snd h).trans hg2_b)), Or.inl ?_⟩
        rw [hv_eq]; exact mem_bipEdges.mp g₂.2
      have hc_ne : c_trip g₁ ≠ c_trip g₂ :=
        hc_trip g₁ (mem_filter.mpr ⟨mem_univ _, hg1_i, hg1_t1⟩)
          g₂ (mem_filter.mpr ⟨mem_univ _, hg2_i, hg2_t1⟩) hg12_conf
      have hLa1 : L a₁ = univ.erase (c_trip g₁) :=
        (hL_def a₁).trans
          ((periodic_palette_eq hA3 hφ hmax2 hc_nl_trip ha₁ (filt a₁) (hfilt a₁)).1 g₁ hg1_i hg1_b)
      have hLa2 : L a₂ = univ.erase (c_trip g₂) :=
        (hL_def a₂).trans
          ((periodic_palette_eq hA3 hφ hmax2 hc_nl_trip ha₂ (filt a₂) (hfilt a₂)).1 g₂ hg2_i hg2_b)
      refine Or.inr ⟨m₁, hm₁, m₂, hm₂, a₁, a₂, hit1, hit2, ?_⟩
      rw [hLa1, hLa2]; exact erase_ne hc_ne
    · simp only [not_forall] at hall
      rcases hall with ⟨m, hm, a, ha, hit, hmiss⟩
      have hLa : L a = univ :=
        (hL_def a).trans ((periodic_palette_eq hA3 hφ hmax2 hc_nl_trip ha (filt a) (hfilt a)).2
          hmiss)
      refine Or.inl ⟨m, hm, a, hit, ?_⟩
      rw [hLa, card_univ, Fintype.card_fin]

lemma color_bucket_three_of_star_coloring {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : α → β → Prop} [DecidableRel R] {q : ℕ} (hq5 : q ≤ 5)
    (hA3 : ∀ a : α, #(bNhds R a) = 3) (hB : ∀ b : β, #(aNhds R b) ≤ q)
    {φ : bipEdges R → Fin q} (hφ : IsBSingular R q φ)
    (hmax3 : ∀ ψ, IsBSingular R q ψ → score3 R ψ ≤ score3 R φ) (i : Fin q)
    (h_hyper : ∀ (J_set : Finset (lonelyA R φ i)) (E : J_set → Finset (type1Verts R φ)),
      (∀ j : J_set, 3 ≤ #(E j)) →
      (∀ w : type1Verts R φ, #(univ.filter fun j : J_set => w ∈ E j) ≤ 4) →
      ∃ col : type1Verts R φ → Fin 3, ∀ j : J_set, ∃ u ∈ E j, ∃ v ∈ E j, col u ≠ col v) :
    ∃ ci : bipEdges R → Fin 3,
      ∀ x ∈ univ.filter (fun e => φ e = i), ∀ y ∈ univ.filter (fun e => φ e = i),
      BipConflict R x.1 y.1 → ci x ≠ ci y := by
  classical
  have hmax2 : ∀ ψ, IsBSingular R q ψ → score2 R ψ ≤ score2 R φ :=
    fun ψ hψ => score2_le_of_score3_le (hmax3 ψ hψ)
  let f := parentA R φ i
  rcases locked_hypergraph_bounds hq5 hA3 hB hφ hmax3 hmax2 i with
    ⟨J_set, pri, hJ_mem, hpri_inc, hpri_witness, hcard3, hdeg4⟩
  rcases h_hyper J_set (fun j => lockedHyperedge hA3 hφ hmax2 i j.1) hcard3 hdeg4 with
    ⟨col_star, hcol_star⟩
  rcases triplex_edge_coloring_of_star_primary hA3 hφ i pri hpri_inc col_star with
    ⟨c_trip, hc_trip, hc_pri⟩
  rcases extend_triplex_to_nonlonely (le_rfl : 3 ≤ 3) hA3 hφ hmax2 i c_trip hc_trip with
    ⟨c_nl, hc_nl_trip, hc_nl⟩
  set S_nl := univ.filter fun e : bipEdges R => φ e = i ∧ e.1.1 ∉ lonelyA R φ i
  let filt : lonelyA R φ i → Finset (bipEdges R) := fun a =>
    S_nl.filter fun g : bipEdges R => BipConflict R (lonelyEdge a).1 g.1
  have hfilt : ∀ (a : lonelyA R φ i) (g : bipEdges R), g ∈ filt a ↔
      (φ g = i ∧ g.1.1 ∉ lonelyA R φ i) ∧ BipConflict R (lonelyEdge a).1 g.1 := by
    intro a g; simp [filt, S_nl]
  let L : lonelyA R φ i → Finset (Fin 3) := fun a => univ \ ((filt a).image c_nl)
  have hL_ge2 : ∀ a : lonelyA R φ i, isPeriodic f a → 2 ≤ #(L a) := by
    intro a ha
    rcases periodic_palette_eq hA3 hφ hmax2 hc_nl_trip ha (filt a) (hfilt a) with ⟨h_hit, h_miss⟩
    by_cases hex : ∃ g : bipEdges R, φ g = i ∧ g.1.2 = (periodicOutEdge hA3 hφ hmax2 ha).1.2
    · rcases hex with ⟨g, hgi, hgb⟩
      dsimp only [L]
      rw [h_hit g hgi hgb, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    · dsimp only [L]
      rw [h_miss hex, card_univ, Fintype.card_fin]; omega
  have hodd_L := odd_orbit_palette_cond hA3 hφ hmax2 hJ_mem hpri_witness hcol_star
    hc_trip hc_pri hc_nl_trip filt hfilt L (fun _ => rfl)
  rcases color_periodic_orbits_fin3 f parentA_ne_self L hL_ge2 hodd_L with
    ⟨col_per, hcol_mem, hcol_adj⟩
  set S_per := (univ.filter fun a : lonelyA R φ i => isPeriodic f a).image lonelyEdge
  let c_base : bipEdges R → Fin 3 := fun e =>
    if ha : e.1.1 ∈ lonelyA R φ i then col_per ⟨e.1.1, ha⟩ else c_nl e
  have hc_lon : ∀ a : lonelyA R φ i, c_base (lonelyEdge a) = col_per a := by
    intro a
    have ha_mem : (lonelyEdge a).1.1 ∈ lonelyA R φ i := (lonelyEdge_fst a).symm ▸ a.2
    have ha_eq : (⟨(lonelyEdge a).1.1, ha_mem⟩ : lonelyA R φ i) = a :=
      Subtype.ext (lonelyEdge_fst a)
    dsimp only [c_base]; split_ifs; exact congrArg col_per ha_eq
  have hc_snl : ∀ e ∈ S_nl, c_base e = c_nl e := by
    intro e he; have hnl := (mem_filter.mp he).2.2; dsimp only [c_base]; split_ifs; rfl
  have hc_base : ∀ x ∈ S_nl ∪ S_per, ∀ y ∈ S_nl ∪ S_per,
      BipConflict R x.1 y.1 → c_base x ≠ c_base y := by
    intro x hx y hy hconf
    rcases mem_union.mp hx with hx_nl | hx_per <;> rcases mem_union.mp hy with hy_nl | hy_per
    · rw [hc_snl x hx_nl, hc_snl y hy_nl]; exact hc_nl x hx_nl y hy_nl hconf
    · rcases mem_image.mp hy_per with ⟨p, hp_f, rfl⟩
      rw [hc_snl x hx_nl, hc_lon p]
      have hnot_img := (mem_sdiff.mp (hcol_mem p (mem_filter.mp hp_f).2)).2
      exact fun heq => hnot_img (mem_image.mpr ⟨x,
        mem_filter.mpr ⟨hx_nl, bipConflict_symm R x (lonelyEdge p) hconf⟩, heq⟩)
    · rcases mem_image.mp hx_per with ⟨a, ha_f, rfl⟩
      rw [hc_lon a, hc_snl y hy_nl]
      have hnot_img := (mem_sdiff.mp (hcol_mem a (mem_filter.mp ha_f).2)).2
      exact fun heq => hnot_img (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy_nl, hconf⟩, heq.symm⟩)
    · rcases mem_image.mp hx_per with ⟨a, ha_f, rfl⟩
      rcases mem_image.mp hy_per with ⟨p, hp_f, rfl⟩
      rw [hc_lon a, hc_lon p]
      rcases (bipConflict_lonelyEdge_iff hA3 hφ hmax2).mp hconf with hfp | hfa
      · exact hcol_adj a p (mem_filter.mp ha_f).2 hfp
      · exact (hcol_adj p a (mem_filter.mp hp_f).2 hfa).symm
  refine extend_nonlonely_and_periodic_to_bucket (le_rfl : 3 ≤ 3) hA3 hφ hmax2 i S_per ?_
    c_base hc_base
  intro e; simp [S_per, f]

/-- Reduces the HYZ `B`-singular `3 * q` strong edge coloring theorem (`1 ≤ q ≤ 5`) to `Fin 3`
2-coloring of 3-uniform hypergraphs of maximum degree at most `4`. -/
lemma strong_colorable_three_mul_of_three_uniform_d4.{u}
    (h_d4 : ∀ (W J : Type u) [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
      (E : J → Finset W), (∀ j : J, #(E j) = 3) →
      (∀ w : W, #(univ.filter fun j : J => w ∈ E j) ≤ 4) →
      ∃ col : W → Fin 3, ∀ j : J, ∃ u ∈ E j, ∃ v ∈ E j, col u ≠ col v)
    (q : ℕ) (hq1 : 1 ≤ q) (hq5 : q ≤ 5) {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hdisj : Disjoint A B)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hA : ∀ a ∈ A, G.degree a ≤ 3) (hB : ∀ b ∈ B, G.degree b ≤ q) :
    ∃ c : G.edgeFinset → Fin (3 * q), IsStrongEdgeColoring G (3 * q) c := by
  classical
  let R0 : A → B → Prop := fun a b => G.Adj a.1 b.1
  refine strong_coloring_of_bip_relation G A B hdisj hbip R0 (fun _ _ => Iff.rfl) ?_
  refine bip_strong_coloring_of_padR R0 ?_
  have hA3 : ∀ a : A, #(bNhds (PadR R0) a) = 3 :=
    fun a => card_bNhds_padR R0 a
      ((card_bNhds_eq_degree_left G A B hdisj hbip a).trans_le (hA a.1 a.2))
  have hBq : ∀ b' : PadB R0, #(aNhds (PadR R0) b') ≤ q :=
    card_aNhds_padR_le R0 hq1 fun b =>
      (card_aNhds_eq_degree_right G A B hdisj hbip b).trans_le (hB b.1 b.2)
  rcases exists_max_score3_isBSingular (PadR R0) hBq with ⟨φ, hφ, hmax3⟩
  refine bip_strong_colorable_mul_of_buckets φ fun i =>
    color_bucket_three_of_star_coloring hq5 hA3 hBq hφ hmax3 i ?_
  intro J_set E hE3_ge hD4_le
  rcases exists_three_subsets_of_card_ge_three E hE3_ge hD4_le with ⟨E₃, hsub, hE3_eq, hD4_3⟩
  rcases h_d4 (type1Verts (PadR R0) φ) J_set E₃ hE3_eq hD4_3 with ⟨col, hcol⟩
  refine ⟨col, fun j => ?_⟩
  rcases hcol j with ⟨u, hu, v, hv, huv⟩
  exact ⟨u, hsub j hu, v, hsub j hv, huv⟩

/-! ### Section 8a: Brooks Theorem for `Δ(H) ≤ 3` Without `K_4` Components -/

/-- Induced subgraph of `H` on the subtype of a `Finset V`. -/
def subGraphFinset {V : Type*} (H : SimpleGraph V) (S : Finset V) : SimpleGraph S where
  Adj u v := H.Adj u.1 v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => H.ne_of_adj h rfl⟩

instance subGraphFinset_decidableAdj {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V) : DecidableRel (subGraphFinset H S).Adj :=
  fun u v => inferInstanceAs (Decidable (H.Adj u.1 v.1))

lemma subGraphFinset_degree_eq {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (u : S) :
    (subGraphFinset H S).degree u = #(S.filter (H.Adj u.1)) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rw [← card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext x
  simp only [mem_image, SimpleGraph.mem_neighborFinset, mem_filter]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hxS, hadj⟩
    exact ⟨⟨x, hxS⟩, hadj, rfl⟩

lemma subGraphFinset_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (u : S) :
    (subGraphFinset H S).degree u ≤ H.degree u.1 := by
  rw [subGraphFinset_degree_eq, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_le_card fun x hx => ?_
  exact (H.mem_neighborFinset u.1 x).mpr (mem_filter.mp hx).2

lemma subGraphFinset_degree_add_one_le_of_adj_out {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (u : S) {z : V}
    (hz : z ∉ S) (hadj : H.Adj u.1 z) :
    (subGraphFinset H S).degree u + 1 ≤ H.degree u.1 := by
  rw [subGraphFinset_degree_eq, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hz_mem : z ∈ H.neighborFinset u.1 := (H.mem_neighborFinset u.1 z).mpr hadj
  have hsub : S.filter (H.Adj u.1) ⊆ (H.neighborFinset u.1).erase z := by
    intro x hx
    rcases mem_filter.mp hx with ⟨hxS, hux⟩
    exact mem_erase.mpr ⟨fun hxz => hz (hxz ▸ hxS), (H.mem_neighborFinset u.1 x).mpr hux⟩
  have hle := card_le_card hsub
  rw [card_erase_of_mem hz_mem] at hle
  have hpos : 1 ≤ #(H.neighborFinset u.1) := card_pos.mpr ⟨z, hz_mem⟩
  omega

lemma subGraphFinset_degree_eq_of_closed {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S : Finset V}
    (hcl : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S) (u : S) :
    (subGraphFinset H S).degree u = H.degree u.1 := by
  rw [subGraphFinset_degree_eq, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext x
  simp only [mem_filter, SimpleGraph.mem_neighborFinset, and_iff_right_iff_imp]
  exact hcl u.1 u.2 x

lemma subGraphFinset_reachable_of_closed {V : Type*} (H : SimpleGraph V) {S : Finset V}
    (hcl : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S) {u v : S}
    (hr : H.Reachable u.1 v.1) : (subGraphFinset H S).Reachable u v := by
  rcases (reachable_iff_exists_hasWalkLen H u.1 v.1).mp hr with ⟨d, hd⟩
  have haux : ∀ d x z, HasWalkLen H.Adj d x z → ∀ (hx : x ∈ S) (hz : z ∈ S),
      (subGraphFinset H S).Reachable ⟨x, hx⟩ ⟨z, hz⟩ := by
    intro d' x z hwalk
    induction hwalk with
    | zero => intro hx _; exact .rfl
    | @succ _ x y z hadj _ ih =>
      intro hx hz
      have hy : y ∈ S := hcl x hx y hadj
      have hstep : (subGraphFinset H S).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hadj
      exact hstep.reachable.trans (ih hy hz)
  exact haux d u.1 v.1 hd u.2 v.2

lemma exists_boundary_of_reachable_out {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (S : Finset V) (u : S) {y₀ : V} (hy₀ : y₀ ∉ S)
    (hr : H.Reachable u.1 y₀) :
    ∃ r : S, (subGraphFinset H S).Reachable u r ∧ ∃ z : V, z ∉ S ∧ H.Adj r.1 z := by
  rcases (reachable_iff_exists_hasWalkLen H u.1 y₀).mp hr with ⟨d, hd⟩
  have haux : ∀ d x w, HasWalkLen H.Adj d x w → ∀ (hx : x ∈ S), w ∉ S →
      ∃ r : S, (subGraphFinset H S).Reachable ⟨x, hx⟩ r ∧ ∃ z : V, z ∉ S ∧ H.Adj r.1 z := by
    intro d' x w hwalk
    induction hwalk with
    | zero =>
      intro hx hw
      exact False.elim (hw hx)
    | @succ _ x y _ hadj _ ih =>
      intro hx hw
      by_cases hy : y ∈ S
      · rcases ih hy hw with ⟨r, hreach, z, hz, hadjz⟩
        have hstep : (subGraphFinset H S).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hadj
        exact ⟨r, hstep.reachable.trans hreach, z, hz, hadjz⟩
      · exact ⟨⟨x, hx⟩, .rfl, y, hy, hadj⟩
  exact haux d u.1 y₀ hd u.2 hy₀

/-- Ordered edges `(u, w)` of `H` with `u ∈ S` and `w ∉ S`. -/
def cutPairs {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V) : Finset (V × V) :=
  (S ×ˢ (univ \ S)).filter fun p => H.Adj p.1 p.2

lemma mem_cutPairs {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {S : Finset V} {p : V × V} :
    p ∈ cutPairs H S ↔ p.1 ∈ S ∧ p.2 ∉ S ∧ H.Adj p.1 p.2 := by
  simp [cutPairs, and_assoc]

lemma exists_shift_fin3_avoid_two (a1 b1 a2 b2 : Fin 3) :
    ∃ k : Fin 3, a1 + k ≠ b1 ∧ a2 + k ≠ b2 := by
  decide +revert

/-- Walk reachability inside a vertex subset `S : Finset V`. -/
inductive ReachOn {V : Type*} (H : SimpleGraph V) (S : Finset V) : V → V → Prop
  | refl {u : V} : u ∈ S → ReachOn H S u u
  | step {u v w : V} : u ∈ S → H.Adj u v → ReachOn H S v w → ReachOn H S u w

lemma ReachOn.left_mem {V : Type*} {H : SimpleGraph V} {S : Finset V} {u w : V}
    (hr : ReachOn H S u w) : u ∈ S := by
  cases hr with
  | refl hu => exact hu
  | step hu _ _ => exact hu

lemma ReachOn.right_mem {V : Type*} {H : SimpleGraph V} {S : Finset V} {u w : V}
    (hr : ReachOn H S u w) : w ∈ S := by
  induction hr with
  | refl hu => exact hu
  | step _ _ _ ih => exact ih

lemma ReachOn.trans {V : Type*} {H : SimpleGraph V} {S : Finset V} {u v w : V}
    (h1 : ReachOn H S u v) (h2 : ReachOn H S v w) : ReachOn H S u w := by
  induction h1 with
  | refl _ => exact h2
  | step hu hadj _ ih => exact .step hu hadj (ih h2)

lemma ReachOn.single {V : Type*} {H : SimpleGraph V} {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (hadj : H.Adj u v) : ReachOn H S u v :=
  .step hu hadj (.refl hv)

lemma ReachOn.symm {V : Type*} {H : SimpleGraph V} {S : Finset V} {u w : V}
    (hr : ReachOn H S u w) : ReachOn H S w u := by
  induction hr with
  | refl hu => exact .refl hu
  | step hu hadj hvw ih => exact ih.trans (.single hvw.left_mem hu hadj.symm)

lemma ReachOn.mono {V : Type*} {H : SimpleGraph V} {S T : Finset V} (hST : S ⊆ T) {u w : V}
    (hr : ReachOn H S u w) : ReachOn H T u w := by
  induction hr with
  | refl hu => exact .refl (hST hu)
  | step hu hadj _ ih => exact .step (hST hu) hadj ih

lemma ReachOn.exit_of_not_mem {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {S T : Finset V} {u w : V} (hr : ReachOn H S u w) (hu : u ∈ T) (hw : w ∉ T) :
    ∃ p ∈ T, ∃ q ∈ S \ T, ReachOn H T u p ∧ H.Adj p q := by
  induction hr with
  | refl _ => exact False.elim (hw hu)
  | @step x y _ _ hadj hyz ih =>
    by_cases hyT : y ∈ T
    · rcases ih hyT hw with ⟨p, hpT, q, hqST, hyp, hadjpq⟩
      exact ⟨p, hpT, q, hqST, .step hu hadj hyp, hadjpq⟩
    · exact ⟨x, hu, y, mem_sdiff.mpr ⟨hyz.left_mem, hyT⟩, .refl hu, hadj⟩

lemma ReachOn.exists_hasWalkLen {V : Type*} {H : SimpleGraph V} {S : Finset V} {u w : V}
    (hr : ReachOn H S u w) :
    ∃ d, HasWalkLen (fun x y => x ∈ S ∧ y ∈ S ∧ H.Adj x y) d u w := by
  induction hr with
  | refl _ => exact ⟨0, .zero _⟩
  | @step x y _ hx hadj hyz ih =>
    rcases ih with ⟨d, hd⟩
    exact ⟨d + 1, .succ ⟨hx, hyz.left_mem, hadj⟩ hd⟩

/-- Reverse-BFS `Fin 3`-coloring from a non-adjacent neighbor pair `(a, b)` of `v` when
`H - {a, b}` is connected. -/
lemma three_color_of_cherry_and_reachOn {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hdeg : ∀ w : V, H.degree w ≤ 3)
    {v a b : V} (hab : a ≠ b) (hva : H.Adj v a) (hvb : H.Adj v b) (hnab : ¬ H.Adj a b)
    (hreach : ∀ w ∈ (univ.erase a).erase b, ReachOn H ((univ.erase a).erase b) w v) :
    ∃ col : V → Fin 3, ∀ x y : V, H.Adj x y → col x ≠ col y := by
  classical
  set V' : Finset V := (univ.erase a).erase b
  have hv_ne_a : v ≠ a := H.ne_of_adj hva
  have hv_ne_b : v ≠ b := H.ne_of_adj hvb
  have hv_mem : v ∈ V' := mem_erase.mpr ⟨hv_ne_b, mem_erase.mpr ⟨hv_ne_a, mem_univ v⟩⟩
  let adj' : V → V → Prop := fun x y => x ∈ V' ∧ y ∈ V' ∧ H.Adj x y
  have hex : ∀ w : V, ∃ d, w ∉ V' ∨ HasWalkLen adj' d w v := by
    intro w
    by_cases hw : w ∈ V'
    · rcases (hreach w hw).exists_hasWalkLen with ⟨d, hd⟩
      exact ⟨d, Or.inr hd⟩
    · exact ⟨0, Or.inl hw⟩
  let dist : V → ℕ := fun w => Nat.find (hex w)
  have hdist_v : dist v = 0 :=
    Nat.le_zero.mp (Nat.find_min' (hex v) (Or.inr (.zero v)))
  have hdist_zero : ∀ w ∈ V', dist w = 0 → w = v := by
    intro w hw h0
    have hspec : w ∉ V' ∨ HasWalkLen adj' (dist w) w v := Nat.find_spec (hex w)
    rw [h0] at hspec
    rcases hspec with hnot | hwalk
    · exact False.elim (hnot hw)
    · cases hwalk
      rfl
  have hdist_succ : ∀ w ∈ V', ∀ d : ℕ, dist w = d + 1 →
      ∃ u ∈ V', H.Adj w u ∧ dist u ≤ d := by
    intro w hw d hdw
    have hspec : w ∉ V' ∨ HasWalkLen adj' (dist w) w v := Nat.find_spec (hex w)
    rw [hdw] at hspec
    rcases hspec with hnot | hwalk
    · exact False.elim (hnot hw)
    · cases hwalk with
      | succ hadj hp =>
        exact ⟨_, hadj.2.1, hadj.2.2, Nat.find_min' (hex _) (Or.inr hp)⟩
  let B₀ : Finset V := {a, b}
  let maxD : ℕ := univ.sup dist
  let layer : ℕ → Finset V := fun t => B₀ ∪ V'.filter (fun w => maxD + 1 - t ≤ dist w)
  have h_down : ∀ t : ℕ, t ≤ maxD → ∃ col : V → Fin 3,
      col a = 0 ∧ col b = 0 ∧
      (∀ x ∈ layer t, ∀ y ∈ layer t, H.Adj x y → col x ≠ col y) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun _ => 0, rfl, rfl, fun x hx y hy hxy => ?_⟩
      have hxB : x ∈ B₀ := by
        rcases mem_union.mp hx with h | h
        · exact h
        · have hle : dist x ≤ maxD := le_sup (mem_univ x)
          have hge : maxD + 1 ≤ dist x := (mem_filter.mp h).2
          omega
      have hyB : y ∈ B₀ := by
        rcases mem_union.mp hy with h | h
        · exact h
        · have hle : dist y ≤ maxD := le_sup (mem_univ y)
          have hge : maxD + 1 ≤ dist y := (mem_filter.mp h).2
          omega
      have hne : x ≠ y := H.ne_of_adj hxy
      simp only [B₀, mem_insert, mem_singleton] at hxB hyB
      rcases hxB with rfl | rfl <;> rcases hyB with rfl | rfl
      · exact False.elim (hne rfl)
      · exact False.elim (hnab hxy)
      · exact False.elim (hnab hxy.symm)
      · exact False.elim (hne rfl)
    | succ t ih =>
      intro ht_le
      rcases ih (by omega) with ⟨col, hca, hcb, hcol⟩
      set S := layer t
      set U := layer (t + 1)
      set T := U \ S
      have hSU : S ⊆ U := by
        intro w hw
        rcases mem_union.mp hw with hB | hF
        · exact mem_union_left _ hB
        · rcases mem_filter.mp hF with ⟨hwV, hge⟩
          exact mem_union_right _ (mem_filter.mpr ⟨hwV, by omega⟩)
      have hunion : S ∪ T = U := union_sdiff_of_subset hSU
      have hdegT : ∀ w ∈ T, #((S ∪ T).filter (H.Adj w)) < 3 := by
        rw [hunion]
        intro w hw
        rcases mem_sdiff.mp hw with ⟨hwU, hwS⟩
        have hwF : w ∈ V'.filter (fun z => maxD + 1 - (t + 1) ≤ dist z) := by
          rcases mem_union.mp hwU with hB | hF
          · exact False.elim (hwS (mem_union_left _ hB))
          · exact hF
        rcases mem_filter.mp hwF with ⟨hwV, hge⟩
        have hlt : dist w < maxD + 1 - t := by
          by_contra hnot
          exact hwS (mem_union_right _ (mem_filter.mpr ⟨hwV, by omega⟩))
        have hpos : 1 ≤ dist w := by omega
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : dist w ≠ 0) with ⟨d, hdw⟩
        rw [Nat.succ_eq_add_one] at hdw
        rcases hdist_succ w hwV d hdw with ⟨u, huV, hadj_wu, hdu⟩
        have hu_notB : u ∉ B₀ := by
          have hub : u ≠ b := (mem_erase.mp huV).1
          have hua : u ≠ a := (mem_erase.mp (mem_erase.mp huV).2).1
          simp [B₀, hua, hub]
        have hu_notU : u ∉ U := by
          intro huU
          rcases mem_union.mp huU with hB | hF
          · exact hu_notB hB
          · have hge_u := (mem_filter.mp hF).2
            omega
        have hu_nb : u ∈ H.neighborFinset w := (H.mem_neighborFinset w u).mpr hadj_wu
        have hsub : U.filter (H.Adj w) ⊆ (H.neighborFinset w).erase u := by
          intro z hz
          rcases mem_filter.mp hz with ⟨hzU, hwz⟩
          exact mem_erase.mpr ⟨fun hzu => hu_notU (hzu ▸ hzU),
            (H.mem_neighborFinset w z).mpr hwz⟩
        have hc_er : #((H.neighborFinset w).erase u) ≤ 2 := by
          rw [card_erase_of_mem hu_nb, SimpleGraph.card_neighborFinset_eq_degree]
          have := hdeg w; omega
        exact ((card_le_card hsub).trans hc_er).trans_lt (by omega)
      rcases greedy_extend_set H.Adj (fun x hx => H.ne_of_adj hx rfl) (fun _ _ h => h.symm)
        S T disjoint_sdiff_self_right col hcol hdegT with ⟨col', hS_eq, hcol'⟩
      rw [hunion] at hcol'
      have haS : a ∈ S := mem_union_left _ (by simp [B₀])
      have hbS : b ∈ S := mem_union_left _ (by simp [B₀])
      exact ⟨col', (hS_eq a haS).trans hca, (hS_eq b hbS).trans hcb, hcol'⟩
  rcases h_down maxD le_rfl with ⟨col, hca, hcb, hcol⟩
  have hmem_layer : ∀ w : V, w ≠ v → w ∈ layer maxD := by
    intro w hwv
    by_cases hwB : w ∈ B₀
    · exact mem_union_left _ hwB
    · have hwV : w ∈ V' := by
        have hne_ab : ¬(w = a ∨ w = b) := by simpa [B₀] using hwB
        exact mem_erase.mpr ⟨fun h => hne_ab (Or.inr h),
          mem_erase.mpr ⟨fun h => hne_ab (Or.inl h), mem_univ w⟩⟩
      have hdw_ne : dist w ≠ 0 := fun h0 => hwv (hdist_zero w hwV h0)
      exact mem_union_right _ (mem_filter.mpr ⟨hwV, by omega⟩)
  set rest := ((H.neighborFinset v).erase a).erase b
  have ha_nb : a ∈ H.neighborFinset v := (H.mem_neighborFinset v a).mpr hva
  have hb_nb : b ∈ (H.neighborFinset v).erase a :=
    mem_erase.mpr ⟨hab.symm, (H.mem_neighborFinset v b).mpr hvb⟩
  have hrest_le : #rest ≤ 1 := by
    dsimp only [rest]
    rw [card_erase_of_mem hb_nb, card_erase_of_mem ha_nb,
      SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg v; omega
  have himg_sub : (H.neighborFinset v).image col ⊆ insert 0 (rest.image col) := by
    intro c hc
    rcases mem_image.mp hc with ⟨z, hz_nb, rfl⟩
    by_cases hza : z = a
    · rw [hza, hca]; exact mem_insert_self 0 _
    · by_cases hzb : z = b
      · rw [hzb, hcb]; exact mem_insert_self 0 _
      · refine mem_insert_of_mem (mem_image.mpr ⟨z, ?_, rfl⟩)
        exact mem_erase.mpr ⟨hzb, mem_erase.mpr ⟨hza, hz_nb⟩⟩
  have hcard_lt : #((H.neighborFinset v).image col) < #(univ : Finset (Fin 3)) := by
    have h1 : #((H.neighborFinset v).image col) ≤ #(insert 0 (rest.image col)) :=
      card_le_card himg_sub
    have h2 : #(insert (0 : Fin 3) (rest.image col)) ≤ 1 + #(rest.image col) := by
      have := card_insert_le (0 : Fin 3) (rest.image col); omega
    have h3 : #(rest.image col) ≤ #rest := card_image_le
    rw [card_univ, Fintype.card_fin]
    omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hcard_lt with ⟨cv, _, hcv_not⟩
  refine ⟨Function.update col v cv, fun x y hxy => ?_⟩
  by_cases hxv : x = v
  · subst hxv
    have hyv : y ≠ x := (H.ne_of_adj hxy).symm
    rw [Function.update_self, Function.update_of_ne hyv]
    exact fun heq => hcv_not (mem_image.mpr ⟨y, (H.mem_neighborFinset x y).mpr hxy, heq.symm⟩)
  · by_cases hyv : y = v
    · subst hyv
      rw [Function.update_of_ne hxv, Function.update_self]
      exact fun heq => hcv_not (mem_image.mpr ⟨x,
        (H.mem_neighborFinset y x).mpr hxy.symm, heq⟩)
    · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
      exact hcol x (hmem_layer x hxv) y (hmem_layer y hyv) hxy

/-- Every 3-regular, 3-edge-connected graph is 2-vertex-connected. -/
lemma reachOn_erase_singleton_of_three_reg_three_ec {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hreg : ∀ v : V, H.degree v = 3)
    (h3ec : ∀ S : Finset V, S.Nonempty → (univ \ S).Nonempty → 3 ≤ #(cutPairs H S))
    (z : V) {u w : V} (hu : u ∈ univ.erase z) (hw : w ∈ univ.erase z) :
    ReachOn H (univ.erase z) u w := by
  classical
  by_contra hnr
  set Q := (univ.erase z).filter (fun x => ReachOn H (univ.erase z) u x)
  set P := (univ.erase z) \ Q
  have huQ : u ∈ Q := mem_filter.mpr ⟨hu, .refl hu⟩
  have hwP : w ∈ P := mem_sdiff.mpr ⟨hw, fun h => hnr (mem_filter.mp h).2⟩
  have hzQ : z ∉ Q := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  have hzP : z ∉ P := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
  have hno_qp : ∀ q ∈ Q, ∀ p ∈ P, ¬ H.Adj q p := by
    intro q hq p hp hadj
    have hq_er := (mem_filter.mp hq).1
    have hq_r := (mem_filter.mp hq).2
    have hp_er := (mem_sdiff.mp hp).1
    have hp_notQ := (mem_sdiff.mp hp).2
    exact hp_notQ (mem_filter.mpr ⟨hp_er, hq_r.trans (.single hq_er hp_er hadj)⟩)
  have hcutQ : #(cutPairs H Q) ≤ #(Q.filter (H.Adj z)) := by
    have hsub : cutPairs H Q ⊆ (Q.filter (H.Adj z)).image (fun q => (q, z)) := by
      intro e he
      rcases mem_cutPairs.mp he with ⟨he1, he2, hadj⟩
      have he2_eq : e.2 = z := by
        by_contra hne
        have he2_er : e.2 ∈ univ.erase z := mem_erase.mpr ⟨hne, mem_univ _⟩
        exact hno_qp e.1 he1 e.2 (mem_sdiff.mpr ⟨he2_er, he2⟩) hadj
      refine mem_image.mpr ⟨e.1, mem_filter.mpr ⟨he1, he2_eq ▸ hadj.symm⟩, ?_⟩
      ext <;> simp [he2_eq]
    exact (card_le_card hsub).trans card_image_le
  have hcutP : #(cutPairs H P) ≤ #(P.filter (H.Adj z)) := by
    have hsub : cutPairs H P ⊆ (P.filter (H.Adj z)).image (fun p => (p, z)) := by
      intro e he
      rcases mem_cutPairs.mp he with ⟨he1, he2, hadj⟩
      have he2_eq : e.2 = z := by
        by_contra hne
        have he2_er : e.2 ∈ univ.erase z := mem_erase.mpr ⟨hne, mem_univ _⟩
        have he2_Q : e.2 ∈ Q := by
          by_contra hnotQ
          exact he2 (mem_sdiff.mpr ⟨he2_er, hnotQ⟩)
        exact hno_qp e.2 he2_Q e.1 he1 hadj.symm
      refine mem_image.mpr ⟨e.1, mem_filter.mpr ⟨he1, he2_eq ▸ hadj.symm⟩, ?_⟩
      ext <;> simp [he2_eq]
    exact (card_le_card hsub).trans card_image_le
  have hdisj : Disjoint (Q.filter (H.Adj z)) (P.filter (H.Adj z)) := by
    rw [Finset.disjoint_left]
    intro x hxQ hxP
    exact (mem_sdiff.mp (mem_filter.mp hxP).1).2 (mem_filter.mp hxQ).1
  have hunion_le : #(Q.filter (H.Adj z)) + #(P.filter (H.Adj z)) ≤ H.degree z := by
    rw [← card_union_of_disjoint hdisj, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_le_card fun x hx => ?_
    rcases mem_union.mp hx with h | h <;>
      exact (H.mem_neighborFinset z x).mpr (mem_filter.mp h).2
  have h3Q := h3ec Q ⟨u, huQ⟩ ⟨z, mem_sdiff.mpr ⟨mem_univ z, hzQ⟩⟩
  have h3P := h3ec P ⟨w, hwP⟩ ⟨z, mem_sdiff.mpr ⟨mem_univ z, hzP⟩⟩
  have hdz := hreg z
  omega

/-- Any walk between distinct non-adjacent vertices contains an induced 2-path `a - v - b`. -/
lemma exists_cherry_of_reachable_nonadj {V : Type*} (H : SimpleGraph V) {x y : V}
    (hne : x ≠ y) (hnadj : ¬ H.Adj x y) (hr : H.Reachable x y) :
    ∃ v a b : V, a ≠ b ∧ H.Adj v a ∧ H.Adj v b ∧ ¬ H.Adj a b := by
  classical
  rcases (reachable_iff_exists_hasWalkLen H x y).mp hr with ⟨d₀, hd₀⟩
  have haux : ∀ d : ℕ, ∀ u w : V, HasWalkLen H.Adj d u w → u ≠ w → ¬ H.Adj u w →
      ∃ v a b : V, a ≠ b ∧ H.Adj v a ∧ H.Adj v b ∧ ¬ H.Adj a b := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro u w hwalk huw hnuw
      cases d with
      | zero =>
        cases hwalk
        exact False.elim (huw rfl)
      | succ d1 =>
        cases d1 with
        | zero =>
          rcases hwalk with _ | ⟨hadj, h0⟩
          cases h0
          exact False.elim (hnuw hadj)
        | succ d2 =>
          rcases hwalk with _ | ⟨hadj1, _ | ⟨hadj2, hrest⟩⟩
          rename_i m z
          by_cases huz_eq : u = z
          · subst huz_eq
            exact ih d2 (by omega) u w hrest huw hnuw
          · by_cases huz_adj : H.Adj u z
            · exact ih (d2 + 1) (by omega) u w (.succ huz_adj hrest) huw hnuw
            · exact ⟨m, u, z, huz_eq, hadj1.symm, hadj2, huz_adj⟩
  exact haux d₀ x y hd₀ hne hnadj

/-- Separated subset witness for a 2-vertex cut `(x, y)` in `H`. -/
def IsTwoCutComp {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (x y : V) (Q : Finset V) : Prop :=
  x ≠ y ∧ Q.Nonempty ∧ Q ⊆ (univ.erase x).erase y ∧
    (((univ.erase x).erase y) \ Q).Nonempty ∧
    ∀ q ∈ Q, ∀ r ∈ ((univ.erase x).erase y) \ Q, ¬ H.Adj q r

lemma IsTwoCutComp.symm_pair {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {x y : V} {Q : Finset V} (h : IsTwoCutComp H x y Q) : IsTwoCutComp H y x Q := by
  rcases h with ⟨hxy, hQne, hQsub, hRne, hno⟩
  have her : (univ.erase y).erase x = (univ.erase x).erase y := Finset.erase_right_comm
  refine ⟨hxy.symm, hQne, ?_, ?_, ?_⟩
  · rwa [her]
  · rwa [her]
  · rwa [her]

/-- In a 3-regular, 3-edge-connected non-clique graph `H`, there exist `v, a, b` with
`a ≠ b`, `H.Adj v a`, `H.Adj v b`, `¬ H.Adj a b`, and `H - {a, b}` connected. -/
lemma exists_cherry_and_reachOn_of_three_reg_three_ec {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hconn : ∀ x y : V, H.Reachable x y)
    (hreg : ∀ v : V, H.degree v = 3)
    (hnocliqe : ∃ x₀ y₀ : V, x₀ ≠ y₀ ∧ ¬ H.Adj x₀ y₀)
    (h3ec : ∀ S : Finset V, S.Nonempty → (univ \ S).Nonempty → 3 ≤ #(cutPairs H S)) :
    ∃ v a b : V, a ≠ b ∧ H.Adj v a ∧ H.Adj v b ∧ ¬ H.Adj a b ∧
      (∀ w ∈ (univ.erase a).erase b, ReachOn H ((univ.erase a).erase b) w v) := by
  classical
  by_cases h3vc : ∀ a b : V, a ≠ b →
      ∀ u ∈ (univ.erase a).erase b, ∀ w ∈ (univ.erase a).erase b,
      ReachOn H ((univ.erase a).erase b) u w
  · rcases hnocliqe with ⟨x₀, y₀, hne₀, hnadj₀⟩
    rcases exists_cherry_of_reachable_nonadj H hne₀ hnadj₀ (hconn x₀ y₀) with
      ⟨v, a, b, hab, hva, hvb, hnab⟩
    have hv_mem : v ∈ (univ.erase a).erase b :=
      mem_erase.mpr ⟨H.ne_of_adj hvb, mem_erase.mpr ⟨H.ne_of_adj hva, mem_univ v⟩⟩
    exact ⟨v, a, b, hab, hva, hvb, hnab, fun w hw => h3vc a b hab w hw v hv_mem⟩
  · push Not at h3vc
    rcases h3vc with ⟨x₀, y₀, hxy₀, u₀, hu₀, w₀, hw₀, hnr₀⟩
    set U₀ := (univ.erase x₀).erase y₀
    set Q₀ := U₀.filter (fun z => ReachOn H U₀ u₀ z)
    have hcut₀ : IsTwoCutComp H x₀ y₀ Q₀ := by
      refine ⟨hxy₀, ⟨u₀, mem_filter.mpr ⟨hu₀, .refl hu₀⟩⟩, filter_subset _ _,
        ⟨w₀, mem_sdiff.mpr ⟨hw₀, fun h => hnr₀ (mem_filter.mp h).2⟩⟩, ?_⟩
      intro q hq r hr hadj
      have hqU := (mem_filter.mp hq).1
      have hqR := (mem_filter.mp hq).2
      have hrU := (mem_sdiff.mp hr).1
      exact (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨hrU, hqR.trans (.single hqU hrU hadj)⟩)
    have hex_cut : ∃ k : ℕ, ∃ x y : V, ∃ Q : Finset V, IsTwoCutComp H x y Q ∧ #Q = k :=
      ⟨#Q₀, x₀, y₀, Q₀, hcut₀, rfl⟩
    let k_best := Nat.find hex_cut
    rcases Nat.find_spec hex_cut with ⟨x₁, y₁, Q, hcut₁, hkQ⟩
    have hleast : ∀ x' y' : V, ∀ Q' : Finset V, IsTwoCutComp H x' y' Q' → #Q ≤ #Q' := by
      intro x' y' Q' h'
      rw [hkQ]
      exact Nat.find_min' hex_cut ⟨x', y', Q', h', rfl⟩
    have hsum_xy : ∀ x y : V, IsTwoCutComp H x y Q →
        3 ≤ #(Q.filter (H.Adj x)) + #(Q.filter (H.Adj y)) := by
      intro x y hcut
      rcases hcut with ⟨_, hQne, hQsub, _, hno⟩
      have hxQ : x ∉ Q := fun h => (mem_erase.mp (mem_erase.mp (hQsub h)).2).1 rfl
      have h3 := h3ec Q hQne ⟨x, mem_sdiff.mpr ⟨mem_univ x, hxQ⟩⟩
      have hsub : cutPairs H Q ⊆
          (Q.filter (H.Adj x)).image (fun q => (q, x)) ∪
          (Q.filter (H.Adj y)).image (fun q => (q, y)) := by
        intro e he
        rcases mem_cutPairs.mp he with ⟨he1, he2, hadj⟩
        by_cases hex : e.2 = x
        · refine mem_union_left _ (mem_image.mpr ⟨e.1,
            mem_filter.mpr ⟨he1, hex ▸ hadj.symm⟩, ?_⟩)
          ext <;> simp [hex]
        · by_cases hey : e.2 = y
          · refine mem_union_right _ (mem_image.mpr ⟨e.1,
              mem_filter.mpr ⟨he1, hey ▸ hadj.symm⟩, ?_⟩)
            ext <;> simp [hey]
          · have he2_R : e.2 ∈ ((univ.erase x).erase y) \ Q :=
              mem_sdiff.mpr ⟨mem_erase.mpr ⟨hey, mem_erase.mpr ⟨hex, mem_univ _⟩⟩, he2⟩
            exact False.elim (hno e.1 he1 e.2 he2_R hadj)
      have hle1 := (card_le_card hsub).trans (card_union_le _ _)
      have hle2 : #((Q.filter (H.Adj x)).image (fun q => (q, x))) ≤ #(Q.filter (H.Adj x)) :=
        card_image_le
      have hle3 : #((Q.filter (H.Adj y)).image (fun q => (q, y))) ≤ #(Q.filter (H.Adj y)) :=
        card_image_le
      omega
    have hex_xy : ∃ x y : V, IsTwoCutComp H x y Q ∧ 2 ≤ #(Q.filter (H.Adj x)) := by
      have h3 := hsum_xy x₁ y₁ hcut₁
      by_cases h2 : 2 ≤ #(Q.filter (H.Adj x₁))
      · exact ⟨x₁, y₁, hcut₁, h2⟩
      · exact ⟨y₁, x₁, hcut₁.symm_pair, by omega⟩
    rcases hex_xy with ⟨x, y, hcut, hxQ2⟩
    rcases hcut with ⟨hxy, hQne, hQsub, hRne, hno⟩
    set R := ((univ.erase x).erase y) \ Q
    have hxR_pos : (R.filter (H.Adj x)).Nonempty := by
      by_contra hR_emp
      rw [Finset.not_nonempty_iff_eq_empty] at hR_emp
      rcases hRne with ⟨r₀, hr₀⟩
      rcases hQne with ⟨q₀, hq₀⟩
      have hr₀_ey : r₀ ∈ univ.erase y :=
        mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hr₀).1).1, mem_univ _⟩
      have hq₀_ey : q₀ ∈ univ.erase y :=
        mem_erase.mpr ⟨(mem_erase.mp (hQsub hq₀)).1, mem_univ _⟩
      have hr_on := reachOn_erase_singleton_of_three_reg_three_ec H hreg h3ec y hr₀_ey hq₀_ey
      have hq₀_notR : q₀ ∉ R := fun h => (mem_sdiff.mp h).2 hq₀
      rcases hr_on.exit_of_not_mem hr₀ hq₀_notR with ⟨p, hpR, z, hz_out, _, hadj_pz⟩
      rcases mem_sdiff.mp hz_out with ⟨hz_ey, hz_notR⟩
      have hzy : z ≠ y := (mem_erase.mp hz_ey).1
      by_cases hzx : z = x
      · subst hzx
        have hp_mem : p ∈ R.filter (H.Adj z) := mem_filter.mpr ⟨hpR, hadj_pz.symm⟩
        rw [hR_emp] at hp_mem
        exact notMem_empty p hp_mem
      · have hz_Q : z ∈ Q := by
          by_contra hz_notQ
          exact hz_notR (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzy,
            mem_erase.mpr ⟨hzx, mem_univ _⟩⟩, hz_notQ⟩)
        exact hno z hz_Q p hpR hadj_pz.symm
    have hdisj_QR : Disjoint (Q.filter (H.Adj x)) (R.filter (H.Adj x)) := by
      rw [Finset.disjoint_left]
      intro z hzQ hzR
      exact (mem_sdiff.mp (mem_filter.mp hzR).1).2 (mem_filter.mp hzQ).1
    have hsub_nb : Q.filter (H.Adj x) ∪ R.filter (H.Adj x) ⊆ H.neighborFinset x := by
      intro z hz
      rcases mem_union.mp hz with h | h <;>
        exact (H.mem_neighborFinset x z).mpr (mem_filter.mp h).2
    have hsum_le3 : #(Q.filter (H.Adj x)) + #(R.filter (H.Adj x)) ≤ 3 := by
      rw [← card_union_of_disjoint hdisj_QR]
      exact (card_le_card hsub_nb).trans (by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x])
    have hxR1 : 1 ≤ #(R.filter (H.Adj x)) := card_pos.mpr hxR_pos
    have hxQ_eq2 : #(Q.filter (H.Adj x)) = 2 := by omega
    rcases Finset.one_lt_card.mp (by omega : 1 < #(Q.filter (H.Adj x))) with
      ⟨a, ha_f, c, hc_f, hac⟩
    rcases hxR_pos with ⟨b, hb_f⟩
    rcases mem_filter.mp ha_f with ⟨haQ, hxa⟩
    rcases mem_filter.mp hc_f with ⟨hcQ, hxc⟩
    rcases mem_filter.mp hb_f with ⟨hbR, hxb⟩
    have hab : a ≠ b := fun h => (mem_sdiff.mp hbR).2 (h ▸ haQ)
    have hnab : ¬ H.Adj a b := hno a haQ b hbR
    set V' := (univ.erase a).erase b
    have hx_ne_a : x ≠ a := H.ne_of_adj hxa
    have hx_ne_b : x ≠ b := H.ne_of_adj hxb
    have hy_ne_a : y ≠ a := fun h => (mem_erase.mp (hQsub haQ)).1 h.symm
    have hy_ne_b : y ≠ b := fun h => (mem_erase.mp (mem_sdiff.mp hbR).1).1 h.symm
    have hcb : c ≠ b := fun h => (mem_sdiff.mp hbR).2 (h ▸ hcQ)
    have hxV : x ∈ V' := mem_erase.mpr ⟨hx_ne_b, mem_erase.mpr ⟨hx_ne_a, mem_univ x⟩⟩
    have hyV : y ∈ V' := mem_erase.mpr ⟨hy_ne_b, mem_erase.mpr ⟨hy_ne_a, mem_univ y⟩⟩
    have hcV : c ∈ V' := mem_erase.mpr ⟨hcb, mem_erase.mpr ⟨hac.symm, mem_univ c⟩⟩
    have hcy_reach : ReachOn H (insert y (Q.erase a)) c y := by
      by_contra hncy
      set U_xa := (univ.erase x).erase a
      set Q_c := (Q.erase a).filter (fun z => ReachOn H (Q.erase a) c z)
      have hc_er : c ∈ Q.erase a := mem_erase.mpr ⟨hac.symm, hcQ⟩
      have hQc_sub : Q_c ⊆ U_xa := by
        intro z hz
        have hz_qa := (mem_filter.mp hz).1
        have hza := (mem_erase.mp hz_qa).1
        have hzx := (mem_erase.mp (mem_erase.mp (hQsub (erase_subset _ _ hz_qa))).2).1
        exact mem_erase.mpr ⟨hza, mem_erase.mpr ⟨hzx, mem_univ z⟩⟩
      have hb_Uxa : b ∈ U_xa \ Q_c := by
        have hbx : b ≠ x := hx_ne_b.symm
        have hba : b ≠ a := hab.symm
        refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hba, mem_erase.mpr ⟨hbx, mem_univ b⟩⟩, ?_⟩
        intro hbQc
        exact (mem_sdiff.mp hbR).2 (erase_subset _ _ (mem_filter.mp hbQc).1)
      have hcut_xa : IsTwoCutComp H x a Q_c := by
        refine ⟨hx_ne_a, ⟨c, mem_filter.mpr ⟨hc_er, .refl hc_er⟩⟩, hQc_sub, ⟨b, hb_Uxa⟩, ?_⟩
        intro q hq z hz hadj_qz
        rcases mem_filter.mp hq with ⟨hq_qa, hcq⟩
        have hqQ : q ∈ Q := erase_subset _ _ hq_qa
        rcases mem_sdiff.mp hz with ⟨hz_uxa, hz_notQc⟩
        have hza : z ≠ a := (mem_erase.mp hz_uxa).1
        have hzx : z ≠ x := (mem_erase.mp (mem_erase.mp hz_uxa).2).1
        by_cases hzy : z = y
        · subst hzy
          have hsub_ins : Q.erase a ⊆ insert z (Q.erase a) := subset_insert _ _
          have hcq' := hcq.mono hsub_ins
          have hq_ins : q ∈ insert z (Q.erase a) := hsub_ins hq_qa
          exact hncy (hcq'.trans (.single hq_ins (mem_insert_self z _) hadj_qz))
        · have hz_Q : z ∈ Q := by
            by_contra hz_notQ
            have hz_R : z ∈ R :=
              mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, mem_univ z⟩⟩, hz_notQ⟩
            exact hno q hqQ z hz_R hadj_qz
          have hz_qa : z ∈ Q.erase a := mem_erase.mpr ⟨hza, hz_Q⟩
          exact hz_notQc (mem_filter.mpr ⟨hz_qa, hcq.trans (.single hq_qa hz_qa hadj_qz)⟩)
      have hle_Qc := hleast x a Q_c hcut_xa
      have hlt_Qc : #Q_c < #Q := by
        have h1 : #Q_c ≤ #(Q.erase a) := card_le_card (filter_subset _ _)
        rw [card_erase_of_mem haQ] at h1
        have hposQ : 1 ≤ #Q := card_pos.mpr ⟨a, haQ⟩
        omega
      omega
    have hsub_insV : insert y (Q.erase a) ⊆ V' := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz_qa
      · exact hyV
      · have hza : z ≠ a := (mem_erase.mp hz_qa).1
        have hzb : z ≠ b := fun h => (mem_sdiff.mp hbR).2 (h ▸ erase_subset _ _ hz_qa)
        exact mem_erase.mpr ⟨hzb, mem_erase.mpr ⟨hza, mem_univ z⟩⟩
    have hyx_reach : ReachOn H V' y x :=
      (hcy_reach.mono hsub_insV).symm.trans (.single hcV hxV hxc.symm)
    refine ⟨x, a, b, hab, hxa, hxb, hnab, fun w hw => ?_⟩
    have hwb : w ≠ b := (mem_erase.mp hw).1
    have hwa : w ≠ a := (mem_erase.mp (mem_erase.mp hw).2).1
    by_cases hwx : w = x
    · subst hwx
      exact .refl hxV
    · by_cases hwy : w = y
      · subst hwy
        exact hyx_reach
      · have hw_uxy : w ∈ (univ.erase x).erase y :=
          mem_erase.mpr ⟨hwy, mem_erase.mpr ⟨hwx, mem_univ w⟩⟩
        by_cases hwQ : w ∈ Q
        · have hw_qa : w ∈ Q.erase a := mem_erase.mpr ⟨hwa, hwQ⟩
          have hw_ea : w ∈ univ.erase a := mem_erase.mpr ⟨hwa, mem_univ w⟩
          have hx_ea : x ∈ univ.erase a := mem_erase.mpr ⟨hx_ne_a, mem_univ x⟩
          have hx_not_qa : x ∉ Q.erase a := fun h =>
            (mem_erase.mp (mem_erase.mp (hQsub (erase_subset _ _ h))).2).1 rfl
          have hr_ea := reachOn_erase_singleton_of_three_reg_three_ec H hreg h3ec a hw_ea hx_ea
          rcases hr_ea.exit_of_not_mem hw_qa hx_not_qa with ⟨p, hp_qa, z, hz_out, hwp, hadj_pz⟩
          have hQA_sub : Q.erase a ⊆ V' := (subset_insert y (Q.erase a)).trans hsub_insV
          have hwp' : ReachOn H V' w p := hwp.mono hQA_sub
          have hpV : p ∈ V' := hQA_sub hp_qa
          have hpQ : p ∈ Q := erase_subset _ _ hp_qa
          rcases mem_sdiff.mp hz_out with ⟨hz_ea, hz_not_qa⟩
          have hza : z ≠ a := (mem_erase.mp hz_ea).1
          have hz_notQ : z ∉ Q := fun hzQ => hz_not_qa (mem_erase.mpr ⟨hza, hzQ⟩)
          by_cases hzx : z = x
          · exact hwp'.trans (.single hpV hxV (hzx ▸ hadj_pz))
          · by_cases hzy : z = y
            · exact (hwp'.trans (.single hpV hyV (hzy ▸ hadj_pz))).trans hyx_reach
            · have hz_R : z ∈ R :=
                mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, mem_univ z⟩⟩, hz_notQ⟩
              exact False.elim (hno p hpQ z hz_R hadj_pz)
        · have hwR : w ∈ R := mem_sdiff.mpr ⟨hw_uxy, hwQ⟩
          have hw_rb : w ∈ R.erase b := mem_erase.mpr ⟨hwb, hwR⟩
          have hw_eb : w ∈ univ.erase b := mem_erase.mpr ⟨hwb, mem_univ w⟩
          have hx_eb : x ∈ univ.erase b := mem_erase.mpr ⟨hx_ne_b, mem_univ x⟩
          have hx_not_rb : x ∉ R.erase b := fun h =>
            (mem_erase.mp (mem_erase.mp (mem_sdiff.mp (erase_subset _ _ h)).1).2).1 rfl
          have hr_eb := reachOn_erase_singleton_of_three_reg_three_ec H hreg h3ec b hw_eb hx_eb
          rcases hr_eb.exit_of_not_mem hw_rb hx_not_rb with ⟨p, hp_rb, z, hz_out, hwp, hadj_pz⟩
          have hRB_sub : R.erase b ⊆ V' := by
            intro u hu
            have hub : u ≠ b := (mem_erase.mp hu).1
            have hua : u ≠ a := fun h => (mem_sdiff.mp (erase_subset _ _ hu)).2 (h ▸ haQ)
            exact mem_erase.mpr ⟨hub, mem_erase.mpr ⟨hua, mem_univ u⟩⟩
          have hwp' : ReachOn H V' w p := hwp.mono hRB_sub
          have hpV : p ∈ V' := hRB_sub hp_rb
          have hpR : p ∈ R := erase_subset _ _ hp_rb
          rcases mem_sdiff.mp hz_out with ⟨hz_eb, hz_not_rb⟩
          have hzb : z ≠ b := (mem_erase.mp hz_eb).1
          have hz_notR : z ∉ R := fun hzR => hz_not_rb (mem_erase.mpr ⟨hzb, hzR⟩)
          by_cases hzx : z = x
          · exact hwp'.trans (.single hpV hxV (hzx ▸ hadj_pz))
          · by_cases hzy : z = y
            · exact (hwp'.trans (.single hpV hyV (hzy ▸ hadj_pz))).trans hyx_reach
            · have hz_Q : z ∈ Q := by
                by_contra hz_notQ
                exact hz_notR (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzy,
                  mem_erase.mpr ⟨hzx, mem_univ z⟩⟩, hz_notQ⟩)
              exact False.elim (hno z hz_Q p hpR hadj_pz.symm)

/-- Brooks' theorem for `Δ(H) ≤ 3`: every finite simple graph `H` of maximum degree at most `3`
with no `K_4` connected component admits a proper `Fin 3` vertex coloring. -/
lemma three_color_of_deg_le_three_no_k4 :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
    (∀ v : V, H.degree v ≤ 3) →
    (∀ v : V, ¬ (H.degree v = 3 ∧ ∀ x y : V, H.Reachable v x → H.Reachable v y →
      x ≠ y → H.Adj x y)) →
    ∃ col : V → Fin 3, ∀ u v : V, H.Adj u v → col u ≠ col v := by
  have h_ind : ∀ n : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], Fintype.card V = n →
      (∀ v : V, H.degree v ≤ 3) →
      (∀ v : V, ¬ (H.degree v = 3 ∧ ∀ x y : V, H.Reachable v x → H.Reachable v y →
        x ≠ y → H.Adj x y)) →
      ∃ col : V → Fin 3, ∀ u v : V, H.Adj u v → col u ≠ col v := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro V _ _ H _ hn hdeg hnok4
      by_cases hpos : Fintype.card V = 0
      · refine ⟨fun _ => 0, fun u => ?_⟩
        have := Fintype.card_pos_iff.mpr ⟨u⟩
        omega
      · by_cases hzero_cut : ∃ S : Finset V, S.Nonempty ∧ (univ \ S).Nonempty ∧
            #(cutPairs H S) = 0
        · rcases hzero_cut with ⟨S, hSne, hSc_ne, hcut0⟩
          set Sc := univ \ S
          have hno_cross : ∀ x ∈ S, ∀ y, y ∉ S → ¬ H.Adj x y := by
            intro x hx y hy hadj
            have hmem : (x, y) ∈ cutPairs H S := mem_cutPairs.mpr ⟨hx, hy, hadj⟩
            have hemp : cutPairs H S = ∅ := card_eq_zero.mp hcut0
            rw [hemp] at hmem
            exact notMem_empty _ hmem
          have hclS : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S := by
            intro x hx y hadj
            by_contra hy
            exact hno_cross x hx y hy hadj
          have hclSc : ∀ x ∈ Sc, ∀ y, H.Adj x y → y ∈ Sc := by
            intro x hx y hadj
            refine mem_sdiff.mpr ⟨mem_univ y, fun hyS => ?_⟩
            exact hno_cross y hyS x (mem_sdiff.mp hx).2 hadj.symm
          have hcardS : Fintype.card S < n := by
            rw [← hn, Fintype.card_coe]
            rcases hSc_ne with ⟨z, hz⟩
            have hlt : #S < #(insert z S) := by
              rw [card_insert_of_notMem (mem_sdiff.mp hz).2]; omega
            exact hlt.trans_le (card_le_card (subset_univ _))
          have hcardSc : Fintype.card Sc < n := by
            rw [← hn, Fintype.card_coe]
            rcases hSne with ⟨z, hz⟩
            have hz_not : z ∉ Sc := fun h => (mem_sdiff.mp h).2 hz
            have hlt : #Sc < #(insert z Sc) := by
              rw [card_insert_of_notMem hz_not]; omega
            exact hlt.trans_le (card_le_card (subset_univ _))
          have hdegS : ∀ u : S, (subGraphFinset H S).degree u ≤ 3 :=
            fun u => (subGraphFinset_degree_le H S u).trans (hdeg u.1)
          have hdegSc : ∀ u : Sc, (subGraphFinset H Sc).degree u ≤ 3 :=
            fun u => (subGraphFinset_degree_le H Sc u).trans (hdeg u.1)
          have hnok4S : ∀ u : S, ¬ ((subGraphFinset H S).degree u = 3 ∧
              ∀ x y : S, (subGraphFinset H S).Reachable u x →
              (subGraphFinset H S).Reachable u y → x ≠ y → (subGraphFinset H S).Adj x y) := by
            rintro u ⟨hdu3, hcliq⟩
            rw [subGraphFinset_degree_eq_of_closed H hclS u] at hdu3
            refine hnok4 u.1 ⟨hdu3, fun x y hrx hry hxy => ?_⟩
            have hreach_in : ∀ z : V, H.Reachable u.1 z → z ∈ S := by
              intro z hrz
              rcases (reachable_iff_exists_hasWalkLen H u.1 z).mp hrz with ⟨d, hd⟩
              have haux : ∀ d a b, HasWalkLen H.Adj d a b → a ∈ S → b ∈ S := by
                intro d' a b hw; induction hw with
                | zero => exact id
                | succ hadj _ ihw => intro ha; exact ihw (hclS _ ha _ hadj)
              exact haux d u.1 z hd u.2
            have hxS : x ∈ S := hreach_in x hrx
            have hyS : y ∈ S := hreach_in y hry
            exact hcliq ⟨x, hxS⟩ ⟨y, hyS⟩ (subGraphFinset_reachable_of_closed H hclS hrx)
              (subGraphFinset_reachable_of_closed H hclS hry)
              (fun h => hxy (congrArg Subtype.val h))
          have hnok4Sc : ∀ u : Sc, ¬ ((subGraphFinset H Sc).degree u = 3 ∧
              ∀ x y : Sc, (subGraphFinset H Sc).Reachable u x →
              (subGraphFinset H Sc).Reachable u y → x ≠ y → (subGraphFinset H Sc).Adj x y) := by
            rintro u ⟨hdu3, hcliq⟩
            rw [subGraphFinset_degree_eq_of_closed H hclSc u] at hdu3
            refine hnok4 u.1 ⟨hdu3, fun x y hrx hry hxy => ?_⟩
            have hreach_in : ∀ z : V, H.Reachable u.1 z → z ∈ Sc := by
              intro z hrz
              rcases (reachable_iff_exists_hasWalkLen H u.1 z).mp hrz with ⟨d, hd⟩
              have haux : ∀ d a b, HasWalkLen H.Adj d a b → a ∈ Sc → b ∈ Sc := by
                intro d' a b hw; induction hw with
                | zero => exact id
                | succ hadj _ ihw => intro ha; exact ihw (hclSc _ ha _ hadj)
              exact haux d u.1 z hd u.2
            have hxS : x ∈ Sc := hreach_in x hrx
            have hyS : y ∈ Sc := hreach_in y hry
            exact hcliq ⟨x, hxS⟩ ⟨y, hyS⟩ (subGraphFinset_reachable_of_closed H hclSc hrx)
              (subGraphFinset_reachable_of_closed H hclSc hry)
              (fun h => hxy (congrArg Subtype.val h))
          rcases ih (Fintype.card S) hcardS S (subGraphFinset H S) rfl hdegS hnok4S with
            ⟨c1, hc1⟩
          rcases ih (Fintype.card Sc) hcardSc Sc (subGraphFinset H Sc) rfl hdegSc hnok4Sc with
            ⟨c2, hc2⟩
          refine ⟨fun v => if hv : v ∈ S then c1 ⟨v, hv⟩
            else c2 ⟨v, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩, fun u v huv => ?_⟩
          by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
          · simp only [huS, hvS, dite_true]
            exact hc1 ⟨u, huS⟩ ⟨v, hvS⟩ huv
          · exact False.elim (hno_cross u huS v hvS huv)
          · exact False.elim (hno_cross v hvS u huS huv.symm)
          · simp only [huS, hvS, dite_false]
            exact hc2 ⟨u, mem_sdiff.mpr ⟨mem_univ u, huS⟩⟩ ⟨v, mem_sdiff.mpr ⟨mem_univ v, hvS⟩⟩ huv
        · have hconn : ∀ x y : V, H.Reachable x y := by
            classical
            intro x y
            by_contra hnr
            set S := univ.filter (H.Reachable x)
            have hxS : x ∈ S := mem_filter.mpr ⟨mem_univ x, .rfl⟩
            have hySc : y ∈ univ \ S :=
              mem_sdiff.mpr ⟨mem_univ y, fun h => hnr (mem_filter.mp h).2⟩
            have hcut0 : #(cutPairs H S) = 0 := by
              rw [card_eq_zero, eq_empty_iff_forall_notMem]
              intro p hp
              rcases mem_cutPairs.mp hp with ⟨hp1, hp2, hadj⟩
              exact hp2 (mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hp1).2).trans hadj.reachable⟩)
            exact hzero_cut ⟨S, ⟨x, hxS⟩, ⟨y, hySc⟩, hcut0⟩
          by_cases hex_le2 : ∃ v₀ : V, H.degree v₀ ≤ 2
          · rcases hex_le2 with ⟨v₀, hv₀⟩
            exact three_color_of_deg_le_three_and_exists_deg_le_two H hdeg
              (fun w => ⟨v₀, hconn w v₀, hv₀⟩)
          · have hreg : ∀ v : V, H.degree v = 3 := by
              intro v
              have h1 := hdeg v
              have h2 : ¬ (H.degree v ≤ 2) := fun h => hex_le2 ⟨v, h⟩
              omega
            by_cases hex_cut2 : ∃ S : Finset V, S.Nonempty ∧ (univ \ S).Nonempty ∧
                #(cutPairs H S) ≤ 2
            · rcases hex_cut2 with ⟨S, hSne, hSc_ne, hcut_le2⟩
              set Sc := univ \ S
              have hcut_pos : 1 ≤ #(cutPairs H S) := by
                have hne0 : #(cutPairs H S) ≠ 0 := fun h0 => hzero_cut ⟨S, hSne, hSc_ne, h0⟩
                omega
              have hreachS : ∀ u : S, ∃ r : S, (subGraphFinset H S).Reachable u r ∧
                  (subGraphFinset H S).degree r ≤ 2 := by
                intro u
                rcases hSc_ne with ⟨y₀, hy₀⟩
                rcases exists_boundary_of_reachable_out H S u (mem_sdiff.mp hy₀).2
                  (hconn u.1 y₀) with ⟨r, hr, z, hz, hadj_rz⟩
                have hle := subGraphFinset_degree_add_one_le_of_adj_out H S r hz hadj_rz
                have := hdeg r.1
                exact ⟨r, hr, by omega⟩
              have hreachSc : ∀ u : Sc, ∃ r : Sc, (subGraphFinset H Sc).Reachable u r ∧
                  (subGraphFinset H Sc).degree r ≤ 2 := by
                intro u
                rcases hSne with ⟨x₀, hx₀⟩
                have hx₀_not : x₀ ∉ Sc := fun h => (mem_sdiff.mp h).2 hx₀
                rcases exists_boundary_of_reachable_out H Sc u hx₀_not
                  (hconn u.1 x₀) with ⟨r, hr, z, hz, hadj_rz⟩
                have hle := subGraphFinset_degree_add_one_le_of_adj_out H Sc r hz hadj_rz
                have := hdeg r.1
                exact ⟨r, hr, by omega⟩
              rcases three_color_of_deg_le_three_and_exists_deg_le_two (subGraphFinset H S)
                (fun u => (subGraphFinset_degree_le H S u).trans (hdeg u.1)) hreachS with
                ⟨c1, hc1⟩
              rcases three_color_of_deg_le_three_and_exists_deg_le_two (subGraphFinset H Sc)
                (fun u => (subGraphFinset_degree_le H Sc u).trans (hdeg u.1)) hreachSc with
                ⟨c2, hc2⟩
              rcases card_pos.mp hcut_pos with ⟨p1, hp1⟩
              have hex_two : ∃ p2 ∈ cutPairs H S, ∀ p ∈ cutPairs H S, p = p1 ∨ p = p2 := by
                by_cases her_ne : ((cutPairs H S).erase p1).Nonempty
                · rcases her_ne with ⟨p2, hp2_er⟩
                  refine ⟨p2, erase_subset _ _ hp2_er, fun p hp => ?_⟩
                  by_cases hp_eq1 : p = p1
                  · exact Or.inl hp_eq1
                  · by_cases hp_eq2 : p = p2
                    · exact Or.inr hp_eq2
                    · exfalso
                      have hmem2 : p ∈ ((cutPairs H S).erase p1).erase p2 :=
                        mem_erase.mpr ⟨hp_eq2, mem_erase.mpr ⟨hp_eq1, hp⟩⟩
                      have hpos2 : 1 ≤ #(((cutPairs H S).erase p1).erase p2) :=
                        card_pos.mpr ⟨p, hmem2⟩
                      rw [card_erase_of_mem hp2_er, card_erase_of_mem hp1] at hpos2
                      omega
                · rw [Finset.not_nonempty_iff_eq_empty] at her_ne
                  refine ⟨p1, hp1, fun p hp => Or.inl ?_⟩
                  by_contra hne1
                  have hmem : p ∈ (cutPairs H S).erase p1 := mem_erase.mpr ⟨hne1, hp⟩
                  rw [her_ne] at hmem
                  exact notMem_empty _ hmem
              rcases hex_two with ⟨p2, hp2, hpair_cov⟩
              rcases mem_cutPairs.mp hp1 with ⟨hp1S, hp1Sc_not, _⟩
              rcases mem_cutPairs.mp hp2 with ⟨hp2S, hp2Sc_not, _⟩
              have hp1Sc : p1.2 ∈ Sc := mem_sdiff.mpr ⟨mem_univ _, hp1Sc_not⟩
              have hp2Sc : p2.2 ∈ Sc := mem_sdiff.mpr ⟨mem_univ _, hp2Sc_not⟩
              rcases exists_shift_fin3_avoid_two
                (c1 ⟨p1.1, hp1S⟩) (c2 ⟨p1.2, hp1Sc⟩)
                (c1 ⟨p2.1, hp2S⟩) (c2 ⟨p2.2, hp2Sc⟩) with ⟨k, hk1, hk2⟩
              refine ⟨fun v => if hv : v ∈ S then c1 ⟨v, hv⟩ + k
                else c2 ⟨v, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩, fun u v huv => ?_⟩
              by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
              · simp only [huS, hvS, dite_true]
                intro heq
                exact hc1 ⟨u, huS⟩ ⟨v, hvS⟩ huv (add_right_cancel heq)
              · simp only [huS, hvS, dite_true, dite_false]
                have hp_mem : (u, v) ∈ cutPairs H S := mem_cutPairs.mpr ⟨huS, hvS, huv⟩
                rcases hpair_cov (u, v) hp_mem with heq1 | heq2
                · have hu1 : u = p1.1 := congrArg Prod.fst heq1
                  have hv1 : v = p1.2 := congrArg Prod.snd heq1
                  subst hu1 hv1
                  exact hk1
                · have hu2 : u = p2.1 := congrArg Prod.fst heq2
                  have hv2 : v = p2.2 := congrArg Prod.snd heq2
                  subst hu2 hv2
                  exact hk2
              · simp only [huS, hvS, dite_true, dite_false]
                have hp_mem : (v, u) ∈ cutPairs H S := mem_cutPairs.mpr ⟨hvS, huS, huv.symm⟩
                rcases hpair_cov (v, u) hp_mem with heq1 | heq2
                · have hv1 : v = p1.1 := congrArg Prod.fst heq1
                  have hu1 : u = p1.2 := congrArg Prod.snd heq1
                  subst hv1 hu1
                  exact hk1.symm
                · have hv2 : v = p2.1 := congrArg Prod.fst heq2
                  have hu2 : u = p2.2 := congrArg Prod.snd heq2
                  subst hv2 hu2
                  exact hk2.symm
              · simp only [huS, hvS, dite_false]
                exact hc2 ⟨u, mem_sdiff.mpr ⟨mem_univ u, huS⟩⟩
                  ⟨v, mem_sdiff.mpr ⟨mem_univ v, hvS⟩⟩ huv
            · have h3ec : ∀ S : Finset V, S.Nonempty → (univ \ S).Nonempty →
                  3 ≤ #(cutPairs H S) := by
                intro S h1 h2
                have hnot : ¬ (#(cutPairs H S) ≤ 2) := fun h => hex_cut2 ⟨S, h1, h2, h⟩
                omega
              rcases Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V) with ⟨v₀⟩
              have hnocliqe : ∃ x₀ y₀ : V, x₀ ≠ y₀ ∧ ¬ H.Adj x₀ y₀ := by
                by_contra hall
                push Not at hall
                exact hnok4 v₀ ⟨hreg v₀, fun x y _ _ hxy => hall x y hxy⟩
              rcases exists_cherry_and_reachOn_of_three_reg_three_ec H hconn hreg hnocliqe h3ec
                with ⟨v, a, b, hab, hva, hvb, hnab, hreach⟩
              exact three_color_of_cherry_and_reachOn H hdeg hab hva hvb hnab hreach
  intro V _ _ H _ hdeg hnok4
  exact h_ind (Fintype.card V) V H rfl hdeg hnok4

/-! ### Section 8b: `K_4` Component Peeling on `pairGraph E om` and `D ≤ 4` 3-Coloring -/

lemma exists_fin3_triple_avoid (cx : Fin 3) :
    ∃ c1 c2 c3 : Fin 3, c1 ≠ cx ∧ c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 := by
  decide +revert

/-- Predicate that vertex `w` belongs to a 4-clique connected component of `H`. -/
def IsK4Comp {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (w : W) : Prop :=
  H.degree w = 3 ∧ ∀ x y : W, H.Reachable w x → H.Reachable w y → x ≠ y → H.Adj x y

lemma isK4Comp_reachable_iff {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {w : W} (hw : IsK4Comp H w) (z : W) :
    H.Reachable w z ↔ z ∈ insert w (H.neighborFinset w) := by
  constructor
  · intro hrz
    by_cases hzw : z = w
    · subst hzw
      exact mem_insert_self z _
    · exact mem_insert_of_mem ((H.mem_neighborFinset w z).mpr (hw.2 w z .rfl hrz (Ne.symm hzw)))
  · intro hz
    rcases mem_insert.mp hz with rfl | hz_nb
    · exact .rfl
    · exact ((H.mem_neighborFinset w z).mp hz_nb).reachable

lemma isK4Comp_card_comp {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {w : W} [DecidablePred (H.Reachable w)]
    (hw : IsK4Comp H w) :
    #(univ.filter (H.Reachable w)) = 4 := by
  have heq : univ.filter (H.Reachable w) = insert w (H.neighborFinset w) := by
    ext z
    simp [isK4Comp_reachable_iff hw]
  have hnot : w ∉ H.neighborFinset w :=
    fun h => H.ne_of_adj ((H.mem_neighborFinset w w).mp h) rfl
  rw [heq, card_insert_of_notMem hnot, SimpleGraph.card_neighborFinset_eq_degree, hw.1]

lemma isK4Comp_of_reachable {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hdeg : ∀ z : W, H.degree z ≤ 3)
    {w u : W} (hw : IsK4Comp H w) (hru : H.Reachable w u) : IsK4Comp H u := by
  classical
  refine ⟨?_, fun x y hux huy hxy => hw.2 x y (hru.trans hux) (hru.trans huy) hxy⟩
  set C := univ.filter (H.Reachable w)
  have hC4 : #C = 4 := isK4Comp_card_comp hw
  have huC : u ∈ C := mem_filter.mpr ⟨mem_univ u, hru⟩
  have hsub : C.erase u ⊆ H.neighborFinset u := by
    intro z hz
    rcases mem_erase.mp hz with ⟨hzu, hzC⟩
    have hrz : H.Reachable w z := (mem_filter.mp hzC).2
    exact (H.mem_neighborFinset u z).mpr (hw.2 u z hru hrz (Ne.symm hzu))
  have hle1 : 3 ≤ H.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hc3 : #(C.erase u) = 3 := by rw [card_erase_of_mem huC, hC4]
    rw [← hc3]
    exact card_le_card hsub
  have hle2 := hdeg u
  omega

/-- At most one hyperedge `j` can have residual pair `{a, b}` when `a` is also adjacent in
`pairGraph E om` to distinct vertices `c, d` outside `{a, b}`. -/
lemma eq_of_erase_om_eq_pair {W J : Type*} [DecidableEq W] [Fintype J] [DecidableEq J]
    (E : J → Finset W) (hE3 : ∀ j : J, #(E j) = 3)
    {om : J → W} (hom : IsValidOm E om)
    {a b c d : W} (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hac_adj : (pairGraph E om).Adj a c) (had_adj : (pairGraph E om).Adj a d)
    {j₁ j₂ : J} (hj1 : (E j₁).erase (om j₁) = {a, b})
    (hj2 : (E j₂).erase (om j₂) = {a, b}) : j₁ = j₂ := by
  rcases hac_adj.2 with ⟨jc, hac_jc, hc_jc⟩
  rcases had_adj.2 with ⟨jd, had_jd, hd_jd⟩
  have hjc_ne1 : jc ≠ j₁ := by
    intro heq; rw [heq, hj1] at hc_jc
    rcases mem_insert.mp hc_jc with rfl | hc_b
    · exact hac rfl
    · exact hbc (mem_singleton.mp hc_b).symm
  have hjc_ne2 : jc ≠ j₂ := by
    intro heq; rw [heq, hj2] at hc_jc
    rcases mem_insert.mp hc_jc with rfl | hc_b
    · exact hac rfl
    · exact hbc (mem_singleton.mp hc_b).symm
  have hjd_ne1 : jd ≠ j₁ := by
    intro heq; rw [heq, hj1] at hd_jd
    rcases mem_insert.mp hd_jd with rfl | hd_b
    · exact had rfl
    · exact hbd (mem_singleton.mp hd_b).symm
  have hjd_ne2 : jd ≠ j₂ := by
    intro heq; rw [heq, hj2] at hd_jd
    rcases mem_insert.mp hd_jd with rfl | hd_b
    · exact had rfl
    · exact hbd (mem_singleton.mp hd_b).symm
  have hjc_ne_jd : jc ≠ jd := by
    intro heq; rw [← heq] at hd_jd
    have hc2 : #((E jc).erase (om jc)) = 2 := by
      rw [card_erase_of_mem (hom.1 jc), hE3 jc]
    have hsub : ({a, c, d} : Finset W) ⊆ (E jc).erase (om jc) := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact hac_jc
      · rcases mem_insert.mp hw with rfl | hw
        · exact hc_jc
        · exact (mem_singleton.mp hw) ▸ hd_jd
    have ha_not : a ∉ ({c, d} : Finset W) := by simp [hac, had]
    have hc_not : c ∉ ({d} : Finset W) := by simp [hcd]
    have hc3 : #({a, c, d} : Finset W) = 3 := by
      rw [card_insert_of_notMem ha_not, card_insert_of_notMem hc_not, card_singleton]
    have hle := card_le_card hsub
    omega
  by_contra hj12
  set Sa := univ.filter (fun j : J => a ∈ (E j).erase (om j))
  have ha1 : a ∈ (E j₁).erase (om j₁) := by rw [hj1]; exact mem_insert_self a _
  have ha2 : a ∈ (E j₂).erase (om j₂) := by rw [hj2]; exact mem_insert_self a _
  have hsub4 : ({j₁, j₂, jc, jd} : Finset J) ⊆ Sa := by
    intro j hj
    refine mem_filter.mpr ⟨mem_univ j, ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact ha1
    · rcases mem_insert.mp hj with rfl | hj
      · exact ha2
      · rcases mem_insert.mp hj with rfl | hj
        · exact hac_jc
        · exact (mem_singleton.mp hj) ▸ had_jd
  have n1 : j₁ ∉ ({j₂, jc, jd} : Finset J) := by
    simp [hj12, hjc_ne1.symm, hjd_ne1.symm]
  have n2 : j₂ ∉ ({jc, jd} : Finset J) := by
    simp [hjc_ne2.symm, hjd_ne2.symm]
  have n3 : jc ∉ ({jd} : Finset J) := by simp [hjc_ne_jd]
  have hc4 : #({j₁, j₂, jc, jd} : Finset J) = 4 := by
    rw [card_insert_of_notMem n1, card_insert_of_notMem n2, card_insert_of_notMem n3,
      card_singleton]
  have hle4 : 4 ≤ pairDeg E om a := by
    dsimp [pairDeg]
    rw [← hc4]
    exact card_le_card hsub4
  have hle3 := hom.2 a
  omega

/-- Every 3-uniform hypergraph in `Type 0` of maximum degree at most `4` admits a non-monochromatic
`Fin 3` vertex coloring. -/
lemma three_color_three_uniform_of_deg_le_four_type0
    {W J : Type} [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    (E : J → Finset W) (hE3 : ∀ j : J, #(E j) = 3)
    (hD4 : ∀ w : W, #(univ.filter fun j : J => w ∈ E j) ≤ 4) :
    ∃ col : W → Fin 3, ∀ j : J, ∃ u ∈ E j, ∃ v ∈ E j, col u ≠ col v := by
  classical
  rcases exists_isValidOm_of_deg_le_four E hE3 hD4 with ⟨om, hom⟩
  set H := pairGraph E om
  have hdegH : ∀ w : W, H.degree w ≤ 3 :=
    fun w => (pairGraph_degree_le_pairDeg E om hE3 hom.1 w).trans (hom.2 w)
  have hp_card : ∀ j : J, #((E j).erase (om j)) = 2 := fun j => by
    rw [card_erase_of_mem (hom.1 j), hE3 j]
  set U₀ : Finset W := univ.filter (IsK4Comp H)
  have hclU₀ : ∀ u ∈ U₀, ∀ v : W, H.Adj u v → v ∈ U₀ := fun u hu v hadj =>
    mem_filter.mpr ⟨mem_univ v, isK4Comp_of_reachable hdegH (mem_filter.mp hu).2 hadj.reachable⟩
  set Out : Finset W := univ \ U₀
  have hclOut : ∀ u ∈ Out, ∀ v : W, H.Adj u v → v ∈ Out := by
    intro u hu v hadj
    refine mem_sdiff.mpr ⟨mem_univ v, fun hvU => ?_⟩
    exact (mem_sdiff.mp hu).2 (hclU₀ v hvU u hadj.symm)
  have hnok4Out : ∀ u : Out, ¬ ((subGraphFinset H Out).degree u = 3 ∧
      ∀ x y : Out, (subGraphFinset H Out).Reachable u x →
      (subGraphFinset H Out).Reachable u y → x ≠ y → (subGraphFinset H Out).Adj x y) := by
    rintro u ⟨hdu3, hcliq⟩
    rw [subGraphFinset_degree_eq_of_closed H hclOut u] at hdu3
    refine (mem_sdiff.mp u.2).2 (mem_filter.mpr ⟨mem_univ u.1, hdu3, fun x y hrx hry hxy => ?_⟩)
    have hreach_in : ∀ z : W, H.Reachable u.1 z → z ∈ Out := by
      intro z hrz
      rcases (reachable_iff_exists_hasWalkLen H u.1 z).mp hrz with ⟨d, hd⟩
      have haux : ∀ d a b, HasWalkLen H.Adj d a b → a ∈ Out → b ∈ Out := by
        intro d' a b hw; induction hw with
        | zero => exact id
        | succ hadj _ ihw => intro ha; exact ihw (hclOut _ ha _ hadj)
      exact haux d u.1 z hd u.2
    have hxO : x ∈ Out := hreach_in x hrx
    have hyO : y ∈ Out := hreach_in y hry
    exact hcliq ⟨x, hxO⟩ ⟨y, hyO⟩ (subGraphFinset_reachable_of_closed H hclOut hrx)
      (subGraphFinset_reachable_of_closed H hclOut hry)
      (fun h => hxy (congrArg Subtype.val h))
  rcases three_color_of_deg_le_three_no_k4 (subGraphFinset H Out)
    (fun u => (subGraphFinset_degree_le H Out u).trans (hdegH u.1)) hnok4Out with ⟨c_out, hc_out⟩
  let col₀ : W → Fin 3 := fun w => if hw : w ∈ Out then c_out ⟨w, hw⟩ else 0
  have hinv₀ : ∀ j : J, Disjoint ((E j).erase (om j)) U₀ →
      ∃ u ∈ E j, ∃ v ∈ E j, u ∉ U₀ ∧ v ∉ U₀ ∧ col₀ u ≠ col₀ v := by
    intro j hdisj
    rcases Finset.one_lt_card.mp (by rw [hp_card j]; omega) with ⟨u, hu, v, hv, huv⟩
    have hu_not : u ∉ U₀ := Finset.disjoint_left.mp hdisj hu
    have hv_not : v ∉ U₀ := Finset.disjoint_left.mp hdisj hv
    have huO : u ∈ Out := mem_sdiff.mpr ⟨mem_univ u, hu_not⟩
    have hvO : v ∈ Out := mem_sdiff.mpr ⟨mem_univ v, hv_not⟩
    have hadj : (subGraphFinset H Out).Adj ⟨u, huO⟩ ⟨v, hvO⟩ := ⟨huv, j, hu, hv⟩
    refine ⟨u, erase_subset _ _ hu, v, erase_subset _ _ hv, hu_not, hv_not, ?_⟩
    dsimp only [col₀]
    simp only [huO, hvO, dite_true]
    exact hc_out ⟨u, huO⟩ ⟨v, hvO⟩ hadj
  have h_peel : ∀ m : ℕ, ∀ U : Finset W, #U = m → U ⊆ U₀ →
      (∀ u ∈ U, ∀ v : W, H.Adj u v → v ∈ U) →
      ∀ col : W → Fin 3,
      (∀ j : J, Disjoint ((E j).erase (om j)) U →
        ∃ u ∈ E j, ∃ v ∈ E j, u ∉ U ∧ v ∉ U ∧ col u ≠ col v) →
      ∃ col_f : W → Fin 3, ∀ j : J, ∃ u ∈ E j, ∃ v ∈ E j, col_f u ≠ col_f v := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro U hm hUU₀ hclU col hinv
      by_cases hU_ne : U.Nonempty
      · have hpdegU : ∀ u ∈ U, pairDeg E om u = 3 := by
          intro u hu
          have hu3 : H.degree u = 3 := ((mem_filter.mp (hUU₀ hu)).2).1
          have hle1 : H.degree u ≤ pairDeg E om u := pairGraph_degree_le_pairDeg E om hE3 hom.1 u
          have hle2 := hom.2 u
          omega
        have hJcut0 : #(univ.filter fun j : J => #(((E j).erase (om j)) ∩ U) = 1) = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro j hj
          have hc1 : #(((E j).erase (om j)) ∩ U) = 1 := (mem_filter.mp hj).2
          rcases card_pos.mp (by omega : 0 < #(((E j).erase (om j)) ∩ U)) with ⟨p, hp⟩
          rcases mem_inter.mp hp with ⟨hp_er, hpU⟩
          have hq_pos : 0 < #(((E j).erase (om j)).erase p) := by
            rw [card_erase_of_mem hp_er, hp_card j]; omega
          rcases card_pos.mp hq_pos with ⟨q, hq_er2⟩
          rcases mem_erase.mp hq_er2 with ⟨hqp, hq_er⟩
          have hadj_pq : H.Adj p q := ⟨hqp.symm, j, hp_er, hq_er⟩
          have hqU : q ∈ U := hclU p hpU q hadj_pq
          have hsub2 : ({p, q} : Finset W) ⊆ ((E j).erase (om j)) ∩ U := by
            intro z hz
            rcases mem_insert.mp hz with rfl | hz
            · exact mem_inter.mpr ⟨hp_er, hpU⟩
            · exact (mem_singleton.mp hz) ▸ mem_inter.mpr ⟨hq_er, hqU⟩
          have hc2 : #({p, q} : Finset W) = 2 := card_pair hqp.symm
          have hle := card_le_card hsub2
          omega
        have hex_jstar : ∃ j_star : J, (E j_star).erase (om j_star) ⊆ U ∧ om j_star ∉ U := by
          by_contra hall
          push Not at hall
          have hineq := pairDeg_sum_le_of_om_closed E hE3 hD4 hom.1 U hall
          rw [hJcut0, Finset.sum_congr rfl hpdegU, Finset.sum_const, smul_eq_mul] at hineq
          have hU_pos : 1 ≤ #U := card_pos.mpr hU_ne
          omega
        rcases hex_jstar with ⟨j_star, hj_subU, hx_notU⟩
        set x := om j_star
        rcases Finset.card_eq_two.mp (hp_card j_star) with ⟨a, b, hab, hj_ab⟩
        have ha_er : a ∈ (E j_star).erase x := by rw [hj_ab]; exact mem_insert_self a _
        have hb_er : b ∈ (E j_star).erase x := by
          rw [hj_ab]; exact mem_insert_of_mem (mem_singleton_self b)
        have haU : a ∈ U := hj_subU ha_er
        have haK4 : IsK4Comp H a := (mem_filter.mp (hUU₀ haU)).2
        set K := univ.filter (H.Reachable a)
        have hK_card : #K = 4 := isK4Comp_card_comp haK4
        have hclK : ∀ u ∈ K, ∀ v : W, H.Adj u v → v ∈ K := fun u hu v hadj =>
          mem_filter.mpr ⟨mem_univ v, ((mem_filter.mp hu).2).trans hadj.reachable⟩
        have hKU : K ⊆ U := by
          intro z hz
          rcases (reachable_iff_exists_hasWalkLen H a z).mp (mem_filter.mp hz).2 with ⟨d, hd⟩
          have haux : ∀ d u v, HasWalkLen H.Adj d u v → u ∈ U → v ∈ U := by
            intro d' u v hw; induction hw with
            | zero => exact id
            | succ hadj _ ihw => intro hu; exact ihw (hclU _ hu _ hadj)
          exact haux d a z hd haU
        have haK : a ∈ K := mem_filter.mpr ⟨mem_univ a, .rfl⟩
        have hadj_ab : H.Adj a b := ⟨hab, j_star, ha_er, hb_er⟩
        have hbK : b ∈ K := hclK a haK b hadj_ab
        have hb_erK : b ∈ K.erase a := mem_erase.mpr ⟨hab.symm, hbK⟩
        have hcd_card : #((K.erase a).erase b) = 2 := by
          rw [card_erase_of_mem hb_erK, card_erase_of_mem haK, hK_card]
        rcases Finset.card_eq_two.mp hcd_card with ⟨c, d, hcd, hK_cd⟩
        have hc_er2 : c ∈ (K.erase a).erase b := by rw [hK_cd]; exact mem_insert_self c _
        have hd_er2 : d ∈ (K.erase a).erase b := by
          rw [hK_cd]; exact mem_insert_of_mem (mem_singleton_self d)
        have hbc : b ≠ c := (mem_erase.mp hc_er2).1.symm
        have hac : a ≠ c := (mem_erase.mp (mem_erase.mp hc_er2).2).1.symm
        have hcK : c ∈ K := (mem_erase.mp (mem_erase.mp hc_er2).2).2
        have hbd : b ≠ d := (mem_erase.mp hd_er2).1.symm
        have had : a ≠ d := (mem_erase.mp (mem_erase.mp hd_er2).2).1.symm
        have hdK : d ∈ K := (mem_erase.mp (mem_erase.mp hd_er2).2).2
        have hac_adj : H.Adj a c := haK4.2 a c .rfl (mem_filter.mp hcK).2 hac
        have had_adj : H.Adj a d := haK4.2 a d .rfl (mem_filter.mp hdK).2 had
        have hK_mem : ∀ w ∈ K, w = a ∨ w = b ∨ w = c ∨ w = d := by
          intro w hw
          by_cases hwa : w = a
          · exact Or.inl hwa
          · by_cases hwb : w = b
            · exact Or.inr (Or.inl hwb)
            · have hw_er2 : w ∈ (K.erase a).erase b :=
                mem_erase.mpr ⟨hwb, mem_erase.mpr ⟨hwa, hw⟩⟩
              rw [hK_cd] at hw_er2
              rcases mem_insert.mp hw_er2 with rfl | hw_d
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (mem_singleton.mp hw_d)))
        rcases exists_fin3_triple_avoid (col x) with ⟨c1, c2, c3, hc1x, hc12, hc13, hc23⟩
        let col' : W → Fin 3 := fun w =>
          if w = a ∨ w = b then c1
          else if w = c then c2
          else if w = d then c3
          else col w
        have hcol'_a : col' a = c1 := by simp [col']
        have hcol'_b : col' b = c1 := by simp [col']
        have hcol'_c : col' c = c2 := by simp [col', hac.symm, hbc.symm]
        have hcol'_d : col' d = c3 := by simp [col', had.symm, hbd.symm, hcd.symm]
        have hcol'_out : ∀ w : W, w ∉ K → col' w = col w := by
          intro w hwK
          have hwa : w ≠ a := fun h => hwK (h ▸ haK)
          have hwb : w ≠ b := fun h => hwK (h ▸ hbK)
          have hwc : w ≠ c := fun h => hwK (h ▸ hcK)
          have hwd : w ≠ d := fun h => hwK (h ▸ hdK)
          simp [col', hwa, hwb, hwc, hwd]
        set U' := U \ K
        have hlt_m : #U' < m := by
          rw [← hm]
          have hsub_er : U' ⊆ U.erase a := by
            intro w hw
            rcases mem_sdiff.mp hw with ⟨hwU, hwK⟩
            exact mem_erase.mpr ⟨fun h => hwK (h ▸ haK), hwU⟩
          have hle_er := card_le_card hsub_er
          rw [card_erase_of_mem haU] at hle_er
          have hposU : 1 ≤ #U := card_pos.mpr ⟨a, haU⟩
          omega
        have hclU' : ∀ u ∈ U', ∀ v : W, H.Adj u v → v ∈ U' := by
          intro u hu v hadj
          rcases mem_sdiff.mp hu with ⟨huU, huK⟩
          exact mem_sdiff.mpr ⟨hclU u huU v hadj, fun hvK => huK (hclK v hvK u hadj.symm)⟩
        refine ih #U' hlt_m U' rfl (sdiff_subset.trans hUU₀) hclU' col' fun j hdisj' => ?_
        set P := (E j).erase (om j)
        by_cases hPK : ∃ p ∈ P, p ∈ K
        · rcases hPK with ⟨p, hpP, hpK⟩
          have hP_subK : P ⊆ K := by
            intro q hqP
            by_cases hqp : q = p
            · exact hqp ▸ hpK
            · exact hclK p hpK q ⟨Ne.symm hqp, j, hpP, hqP⟩
          by_cases hP_ab : P ⊆ {a, b}
          · have hP_eq : P = {a, b} := by
              refine eq_of_subset_of_card_le hP_ab ?_
              rw [card_pair hab, hp_card j]
            have hj_eq : j = j_star :=
              eq_of_erase_om_eq_pair E hE3 hom hac had hbc hbd hcd hac_adj had_adj hP_eq hj_ab
            subst hj_eq
            have ha_notU' : a ∉ U' := fun h => (mem_sdiff.mp h).2 haK
            have hx_notU' : x ∉ U' := fun h => hx_notU (mem_sdiff.mp h).1
            have hx_notK : x ∉ K := fun h => hx_notU (hKU h)
            refine ⟨a, erase_subset _ _ ha_er, x, hom.1 j, ha_notU', hx_notU', ?_⟩
            rw [hcol'_a, hcol'_out x hx_notK]
            exact hc1x
          · have hex_cd : ∃ u ∈ P, u ∉ ({a, b} : Finset W) := by
              by_contra hall
              push Not at hall
              exact hP_ab hall
            rcases hex_cd with ⟨u, huP, hu_nab⟩
            have huK : u ∈ K := hP_subK huP
            have hu_cd : u = c ∨ u = d := by
              rcases hK_mem u huK with rfl | rfl | huc | hud
              · exact False.elim (hu_nab (mem_insert_self u _))
              · exact False.elim (hu_nab (mem_insert_of_mem (mem_singleton_self u)))
              · exact Or.inl huc
              · exact Or.inr hud
            have hv_pos : 0 < #(P.erase u) := by
              rw [card_erase_of_mem huP, hp_card j]; omega
            rcases card_pos.mp hv_pos with ⟨v, hv_er⟩
            rcases mem_erase.mp hv_er with ⟨hvu, hvP⟩
            have hvK : v ∈ K := hP_subK hvP
            have hu_notU' : u ∉ U' := fun h => (mem_sdiff.mp h).2 huK
            have hv_notU' : v ∉ U' := fun h => (mem_sdiff.mp h).2 hvK
            refine ⟨u, erase_subset _ _ huP, v, erase_subset _ _ hvP, hu_notU', hv_notU', ?_⟩
            rcases hu_cd with rfl | rfl
            · rw [hcol'_c]
              rcases hK_mem v hvK with rfl | rfl | rfl | rfl
              · rw [hcol'_a]; exact hc12.symm
              · rw [hcol'_b]; exact hc12.symm
              · exact False.elim (hvu rfl)
              · rw [hcol'_d]; exact hc23
            · rw [hcol'_d]
              rcases hK_mem v hvK with rfl | rfl | rfl | rfl
              · rw [hcol'_a]; exact hc13.symm
              · rw [hcol'_b]; exact hc13.symm
              · rw [hcol'_c]; exact hc23.symm
              · exact False.elim (hvu rfl)
        · have hdisjU : Disjoint P U := by
            rw [Finset.disjoint_left]
            intro w hwP hwU
            by_cases hwK : w ∈ K
            · exact hPK ⟨w, hwP, hwK⟩
            · exact Finset.disjoint_left.mp hdisj' hwP (mem_sdiff.mpr ⟨hwU, hwK⟩)
          rcases hinv j hdisjU with ⟨u, huE, v, hvE, huU, hvU, hne_col⟩
          have hu_notU' : u ∉ U' := fun h => huU (mem_sdiff.mp h).1
          have hv_notU' : v ∉ U' := fun h => hvU (mem_sdiff.mp h).1
          have hu_notK : u ∉ K := fun h => huU (hKU h)
          have hv_notK : v ∉ K := fun h => hvU (hKU h)
          refine ⟨u, huE, v, hvE, hu_notU', hv_notU', ?_⟩
          rw [hcol'_out u hu_notK, hcol'_out v hv_notK]
          exact hne_col
      · rw [Finset.not_nonempty_iff_eq_empty] at hU_ne
        subst hU_ne
        refine ⟨col, fun j => ?_⟩
        rcases hinv j (Finset.disjoint_empty_right _) with ⟨u, huE, v, hvE, _, _, hne⟩
        exact ⟨u, huE, v, hvE, hne⟩
  exact h_peel #U₀ U₀ rfl Subset.rfl hclU₀ col₀ hinv₀

/-- Universe-polymorphic `Fin 3` 2-coloring of 3-uniform hypergraphs with maximum degree `≤ 4`. -/
lemma three_color_three_uniform_of_deg_le_four.{u}
    (W J : Type u) [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    (E : J → Finset W) (hE3 : ∀ j : J, #(E j) = 3)
    (hD4 : ∀ w : W, #(univ.filter fun j : J => w ∈ E j) ≤ 4) :
    ∃ col : W → Fin 3, ∀ j : J, ∃ u ∈ E j, ∃ v ∈ E j, col u ≠ col v := by
  let eW := Fintype.equivFin W
  let eJ := Fintype.equivFin J
  let E0 : Fin (Fintype.card J) → Finset (Fin (Fintype.card W)) :=
    fun j0 => (E (eJ.symm j0)).map eW.toEmbedding
  have hE0_3 : ∀ j0, #(E0 j0) = 3 := fun j0 => by
    simp [E0, hE3 (eJ.symm j0)]
  have hD0_4 : ∀ w0, #(univ.filter fun j0 => w0 ∈ E0 j0) ≤ 4 := by
    intro w0
    have hinj : Function.Injective eJ.symm := eJ.symm.injective
    rw [← card_image_of_injective _ hinj]
    refine (card_le_card ?_).trans (hD4 (eW.symm w0))
    intro j hj
    rcases mem_image.mp hj with ⟨j0, hj0, rfl⟩
    have hmem : w0 ∈ (E (eJ.symm j0)).map eW.toEmbedding := (mem_filter.mp hj0).2
    rcases mem_map.mp hmem with ⟨w, hw, heq⟩
    have hw_eq : w = eW.symm w0 := by
      simpa using congrArg eW.symm heq
    exact mem_filter.mpr ⟨mem_univ _, hw_eq ▸ hw⟩
  rcases three_color_three_uniform_of_deg_le_four_type0 E0 hE0_3 hD0_4 with ⟨col0, hcol0⟩
  refine ⟨fun w => col0 (eW w), fun j => ?_⟩
  rcases hcol0 (eJ j) with ⟨u0, hu0, v0, hv0, huv0⟩
  rcases mem_map.mp hu0 with ⟨u, hu, rfl⟩
  rcases mem_map.mp hv0 with ⟨v, hv, rfl⟩
  rw [eJ.symm_apply_apply] at hu hv
  exact ⟨u, hu, v, hv, huv0⟩

end BSingular3DeltaInternal

/-- Bensmail-Lagoutte-Valicov `(A₁, A₂)`-optimized `4 * q` strong edge coloring (`q ≥ 1`). -/
theorem strong_colorable_four_mul_of_maxDegree_le_three
    (q : ℕ) (hq : 1 ≤ q) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hdisj : Disjoint A B) (hcov : ∀ v : V, v ∈ A ∨ v ∈ B)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hA : ∀ a ∈ A, G.degree a ≤ 3) (hB : ∀ b ∈ B, G.degree b ≤ q) :
    ∃ c : G.edgeFinset → Fin (4 * q), IsStrongEdgeColoring G (4 * q) c := by
  classical
  let _ := hcov
  let R0 : A → B → Prop := fun a b => G.Adj a.1 b.1
  refine BSingular3DeltaInternal.strong_coloring_of_bip_relation G A B hdisj hbip R0
    (fun _ _ => Iff.rfl) ?_
  refine BSingular3DeltaInternal.bip_strong_coloring_of_padR R0 ?_
  have hA3 : ∀ a : A, #(BSingular3DeltaInternal.bNhds (BSingular3DeltaInternal.PadR R0) a) = 3 :=
    fun a => BSingular3DeltaInternal.card_bNhds_padR R0 a
      ((BSingular3DeltaInternal.card_bNhds_eq_degree_left G A B hdisj hbip a).trans_le
        (hA a.1 a.2))
  have hBq : ∀ b' : BSingular3DeltaInternal.PadB R0,
      #(BSingular3DeltaInternal.aNhds (BSingular3DeltaInternal.PadR R0) b') ≤ q :=
    BSingular3DeltaInternal.card_aNhds_padR_le R0 hq fun b =>
      (BSingular3DeltaInternal.card_aNhds_eq_degree_right G A B hdisj hbip b).trans_le
        (hB b.1 b.2)
  rcases BSingular3DeltaInternal.exists_max_score2_isBSingular
    (BSingular3DeltaInternal.PadR R0) hBq with ⟨φ, hφ, hmax⟩
  exact BSingular3DeltaInternal.bip_strong_colorable_mul_of_buckets φ fun i =>
    BSingular3DeltaInternal.color_bucket_four hA3 hφ hmax i

/-- Huang-Yu-Zhou `B`-singular `3 * q` strong edge coloring theorem (`1 ≤ q ≤ 5`). -/
theorem strong_colorable_three_mul_of_maxDegree_le_three_and_q_le_five
    (q : ℕ) (hq1 : 1 ≤ q) (hq5 : q ≤ 5) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hdisj : Disjoint A B) (hcov : ∀ v : V, v ∈ A ∨ v ∈ B)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hA : ∀ a ∈ A, G.degree a ≤ 3) (hB : ∀ b ∈ B, G.degree b ≤ q) :
    ∃ c : G.edgeFinset → Fin (3 * q), IsStrongEdgeColoring G (3 * q) c := by
  let _ := hcov
  exact BSingular3DeltaInternal.strong_colorable_three_mul_of_three_uniform_d4
    BSingular3DeltaInternal.three_color_three_uniform_of_deg_le_four
    q hq1 hq5 G A B hdisj hbip hA hB

end BipartiteStrongEdge
