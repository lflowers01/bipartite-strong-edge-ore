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

/-!
# Self-Contained `1`-Swap `B`-Singular `(2, q)` Theorem and `min(Δ_A, Δ_B) ≤ 2` Proof

Proves Nakprasit's `2 * q` strong edge coloring bound for `(2, q)`-bipartite graphs via an
elementary `1`-swap optimization over finite `B`-singular edge labelings (requiring zero Eulerian
trail or multigraph edge-coloring machinery), and combines it with Tseng's leaf reduction to prove
Adnan-Wang Conjecture 1.1 (`adnan_wang_of_min_part_maxDegree_le_two_proof`) for all Ore-degrees.
-/

public section

namespace BipartiteStrongEdge

open Finset SimpleGraph

/-- A labeling `φ : G.edgeFinset → Fin q` is `B`-singular if at every `b ∈ B`, incident edges
receive pairwise distinct `φ`-labels. -/
@[expose] def IsBSingular {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (q : ℕ)
    (φ : G.edgeFinset → Fin q) : Prop :=
  ∀ b ∈ B, ∀ e₁ e₂ : G.edgeFinset, b ∈ e₁.1 → b ∈ e₂.1 → φ e₁ = φ e₂ → e₁ = e₂

/-- Vertices `a ∈ A` of degree `2` whose two incident edges lie in the same `φ`-bucket. -/
@[expose] noncomputable def duplexVerts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) {q : ℕ}
    (φ : G.edgeFinset → Fin q) : Finset V := by
  classical
  exact A.filter (fun a =>
    G.degree a = 2 ∧ ∀ e₁ e₂ : G.edgeFinset, a ∈ e₁.1 → a ∈ e₂.1 → φ e₁ = φ e₂)

theorem exists_isBSingular {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hdisj : Disjoint A B)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    {q : ℕ} (hB : ∀ b ∈ B, G.degree b ≤ q) :
    ∃ φ : G.edgeFinset → Fin q, IsBSingular G B q φ := by
  classical
  by_cases hq0 : q = 0
  · refine ⟨fun e => ?_, fun b _ e₁ => ?_⟩
    · exfalso
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := mem_edgeFinset.mp he
        rcases hbip u v huv with ⟨_, hvB⟩ | ⟨huB, _⟩
        · have hpos := huv.degree_pos_right
          have hle0 := hB v hvB
          omega
        · have hpos := huv.degree_pos_left
          have hle0 := hB u huB
          omega
    · exfalso
      rcases e₁ with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := mem_edgeFinset.mp he
        rcases hbip u v huv with ⟨_, hvB⟩ | ⟨huB, _⟩
        · have hpos := huv.degree_pos_right
          have hle0 := hB v hvB
          omega
        · have hpos := huv.degree_pos_left
          have hle0 := hB u huB
          omega
  · have hq_pos : 0 < q := by omega
    have hex_ends : ∀ e : G.edgeFinset, ∃ a b, a ∈ A ∧ b ∈ B ∧ G.Adj a b ∧ e.1 = s(a, b) := by
      intro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := mem_edgeFinset.mp he
        rcases hbip u v huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
        · exact ⟨u, v, huA, hvB, huv, rfl⟩
        · exact ⟨v, u, hvA, huB, huv.symm, Sym2.eq_swap⟩
    let bEnd (e : G.edgeFinset) : V := Classical.choose (Classical.choose_spec (hex_ends e))
    have hbEnd_eq : ∀ (e : G.edgeFinset) {b : V}, b ∈ B → b ∈ e.1 → b = bEnd e := by
      intro e b hbB hbe
      rcases Classical.choose_spec (Classical.choose_spec (hex_ends e)) with ⟨haA, _, _, heq⟩
      rw [heq] at hbe
      rcases Sym2.mem_iff.mp hbe with rfl | rfl
      · exact False.elim (Finset.disjoint_left.mp hdisj haA hbB)
      · rfl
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
    let localLabel (b : V) (e : G.edgeFinset) : Fin q :=
      if hb : b ∈ B ∧ b ∈ e.1 then Fin.castLE (hB b hb.1) (locEqv b ⟨e, hb.2⟩)
      else ⟨0, hq_pos⟩
    let φ₀ : G.edgeFinset → Fin q := fun e => localLabel (bEnd e) e
    refine ⟨φ₀, fun b hb e₁ e₂ he₁ he₂ hφ => ?_⟩
    have hb₁ : bEnd e₁ = b := (hbEnd_eq e₁ hb he₁).symm
    have hb₂ : bEnd e₂ = b := (hbEnd_eq e₂ hb he₂).symm
    change localLabel (bEnd e₁) e₁ = localLabel (bEnd e₂) e₂ at hφ
    rw [hb₁, hb₂] at hφ
    have hbh₁ : b ∈ B ∧ b ∈ e₁.1 := ⟨hb, he₁⟩
    have hbh₂ : b ∈ B ∧ b ∈ e₂.1 := ⟨hb, he₂⟩
    simp only [localLabel, hbh₁, hbh₂] at hφ
    have hval : (locEqv b ⟨e₁, he₁⟩).1 = (locEqv b ⟨e₂, he₂⟩).1 :=
      congrArg (fun z : Fin q => z.1) hφ
    have hinj := (locEqv b).injective (Fin.ext hval)
    exact congrArg Subtype.val hinj

/-- **1-Swap Lemma**: in a `#(duplexVerts G A φ)`-maximal `B`-singular labeling `φ`, if
`e = s(a, b)` is single (`a ∉ duplexVerts G A φ`), then no neighbor `a' ∈ N_G(b) \ {a}` is
incident to an edge in bucket `φ e`. -/
theorem nakprasit_single_no_adj_in_bucket {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hdisj : Disjoint A B)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hA : ∀ a ∈ A, G.degree a ≤ 2) {q : ℕ}
    {φ : G.edgeFinset → Fin q} (hφ_bsing : IsBSingular G B q φ)
    (hφ_max : ∀ ψ : G.edgeFinset → Fin q, IsBSingular G B q ψ →
      #(duplexVerts G A ψ) ≤ #(duplexVerts G A φ))
    {a b : V} (haA : a ∈ A) (hbB : b ∈ B) (e : G.edgeFinset) (he_eq : e.1 = s(a, b))
    (hnot_dup : a ∉ duplexVerts G A φ)
    {a' : V} (ha' : a' ∈ G.neighborFinset b) (hne_a : a' ≠ a)
    (e' : G.edgeFinset) (ha'e' : a' ∈ e'.1) : φ e' ≠ φ e := by
  classical
  intro hφ_eq_i
  have hadj_a'b : G.Adj a' b := ((G.mem_neighborFinset b a').mp ha').symm
  have ha'A : a' ∈ A := by
    rcases hbip a' b hadj_a'b with ⟨h, _⟩ | ⟨_, hbA⟩
    · exact h
    · exact False.elim (Finset.disjoint_left.mp hdisj hbA hbB)
  let eb' : G.edgeFinset := ⟨s(a', b), mem_edgeFinset.mpr hadj_a'b⟩
  have he_ne_eb' : eb' ≠ e := by
    intro heq
    have ha'_in : a' ∈ e.1 := heq ▸ Sym2.mem_mk_left a' b
    rw [he_eq] at ha'_in
    rcases Sym2.mem_iff.mp ha'_in with rfl | rfl
    · exact hne_a rfl
    · exact Finset.disjoint_left.mp hdisj ha'A hbB
  have hb_in_e : b ∈ e.1 := he_eq ▸ Sym2.mem_mk_right a b
  have hb_in_eb' : b ∈ eb'.1 := Sym2.mem_mk_right a' b
  have hφ_eb'_ne : φ eb' ≠ φ e := fun h => he_ne_eb' (hφ_bsing b hbB eb' e hb_in_eb' hb_in_e h)
  have he'_ne_eb' : e' ≠ eb' := fun h => hφ_eb'_ne (h ▸ hφ_eq_i)
  have he'_ne_e : e' ≠ e := by
    intro h
    have ha'_in : a' ∈ e.1 := h ▸ ha'e'
    rw [he_eq] at ha'_in
    rcases Sym2.mem_iff.mp ha'_in with rfl | rfl
    · exact hne_a rfl
    · exact Finset.disjoint_left.mp hdisj ha'A hbB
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
  have ha'_not_dup : a' ∉ duplexVerts G A φ := by
    intro hmem
    simp only [duplexVerts, mem_filter] at hmem
    have heq_ee' : φ eb' = φ e' := hmem.2.2 eb' e' (Sym2.mem_mk_left _ _) ha'e'
    exact hφ_eb'_ne (heq_ee'.trans hφ_eq_i)
  let ψ : G.edgeFinset → Fin q := fun x =>
    if x = e then φ eb' else if x = eb' then φ e else φ x
  have hψ_e : ψ e = φ eb' := by simp [ψ]
  have hψ_eb' : ψ eb' = φ e := by simp [ψ, he_ne_eb']
  have hψ_other : ∀ x : G.edgeFinset, x ≠ e → x ≠ eb' → ψ x = φ x := by
    intro x hxe hxeb
    simp [ψ, hxe, hxeb]
  have hb_only : ∀ (x : G.edgeFinset) {b₀ : V}, b₀ ∈ B → b₀ ∈ x.1 →
      (x = e ∨ x = eb') → b₀ = b := by
    intro x b₀ hb₀ hbx hor
    rcases hor with rfl | rfl
    · rw [he_eq] at hbx
      rcases Sym2.mem_iff.mp hbx with rfl | rfl
      · exact False.elim (Finset.disjoint_left.mp hdisj haA hb₀)
      · rfl
    · rcases Sym2.mem_iff.mp hbx with rfl | rfl
      · exact False.elim (Finset.disjoint_left.mp hdisj ha'A hb₀)
      · rfl
  have hψ_bsing : IsBSingular G B q ψ := by
    intro b₀ hb₀ x₁ x₂ hx₁ hx₂ hψeq
    by_cases hb₀_eq : b₀ = b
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
  have hdup_sub : insert a' (duplexVerts G A φ) ⊆ duplexVerts G A ψ := by
    intro z hz
    simp only [duplexVerts, mem_filter]
    rcases mem_insert.mp hz with rfl | hz_dup
    · refine ⟨ha'A, hdeg_a'2, fun x₁ x₂ hx₁ hx₂ => ?_⟩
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
    · have hz_ne_a : z ≠ a := fun h => hnot_dup (h ▸ hz_dup)
      have hz_ne_a' : z ≠ a' := fun h => ha'_not_dup (h ▸ hz_dup)
      simp only [duplexVerts, mem_filter] at hz_dup
      rcases hz_dup with ⟨hzA, hzd1, hzd2⟩
      refine ⟨hzA, hzd1, fun x₁ x₂ hx₁ hx₂ => ?_⟩
      have ha_only : ∀ (x : G.edgeFinset), z ∈ x.1 → x ≠ e ∧ x ≠ eb' := by
        intro x hzx
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [h, he_eq] at hzx
          rcases Sym2.mem_iff.mp hzx with rfl | rfl
          · exact hz_ne_a rfl
          · exact Finset.disjoint_left.mp hdisj hzA hbB
        · rw [h] at hzx
          rcases Sym2.mem_iff.mp hzx with rfl | rfl
          · exact hz_ne_a' rfl
          · exact Finset.disjoint_left.mp hdisj hzA hbB
      rcases ha_only x₁ hx₁ with ⟨hx₁_e, hx₁_eb'⟩
      rcases ha_only x₂ hx₂ with ⟨hx₂_e, hx₂_eb'⟩
      rw [hψ_other x₁ hx₁_e hx₁_eb', hψ_other x₂ hx₂_e hx₂_eb']
      exact hzd2 x₁ x₂ hx₁ hx₂
  have hlt_dup : #(duplexVerts G A φ) < #(duplexVerts G A ψ) := by
    have hcard_ins := card_le_card hdup_sub
    rw [card_insert_of_notMem ha'_not_dup] at hcard_ins
    omega
  exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt_dup (hφ_max ψ hψ_bsing))

/-- **1-Swap `(2, q)` Theorem**: every finite bipartite graph with `Δ_A ≤ 2` and `Δ_B ≤ q`
admits a strong edge coloring with `2 * q` colors. -/
theorem strong_colorable_two_mul_of_maxDegree_le_two
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hA : ∀ a ∈ A, G.degree a ≤ 2) {q : ℕ} (hB : ∀ b ∈ B, G.degree b ≤ q) :
    ∃ c : G.edgeFinset → Fin (2 * q), IsStrongEdgeColoring G (2 * q) c := by
  classical
  by_cases hq0 : q = 0
  · have hempty : G.edgeFinset = ∅ := by
      ext e
      simp only [mem_edgeFinset, notMem_empty, iff_false]
      intro he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := he
        rcases hbip u v huv with ⟨_, hvB⟩ | ⟨huB, _⟩
        · have hpos : 0 < G.degree v := huv.degree_pos_right
          have hle0 : G.degree v ≤ 0 := hq0 ▸ hB v hvB
          omega
        · have hpos : 0 < G.degree u := huv.degree_pos_left
          have hle0 : G.degree u ≤ 0 := hq0 ▸ hB u huB
          omega
    exact strong_colorable_of_edgeFinset_eq_empty G hempty (2 * q)
  · have hex_ends : ∀ e : G.edgeFinset, ∃ a b, a ∈ A ∧ b ∈ B ∧ G.Adj a b ∧ e.1 = s(a, b) := by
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
    let validSet : Finset (G.edgeFinset → Fin q) := univ.filter (IsBSingular G B q)
    have hvalid_ne : validSet.Nonempty := by
      obtain ⟨φ₀, hφ₀⟩ := exists_isBSingular G hdisj hbip hB
      exact ⟨φ₀, mem_filter.mpr ⟨mem_univ φ₀, hφ₀⟩⟩
    let score : (G.edgeFinset → Fin q) → ℕ := fun ψ => #(duplexVerts G A ψ)
    obtain ⟨φ, hφ_mem, hφ_eq⟩ :=
      mem_image.mp (max'_mem (validSet.image score) (hvalid_ne.image score))
    have hφ_bsing : IsBSingular G B q φ := (mem_filter.mp hφ_mem).2
    have hφ_max : ∀ ψ, IsBSingular G B q ψ → #(duplexVerts G A ψ) ≤ #(duplexVerts G A φ) := by
      intro ψ hψ
      change score ψ ≤ score φ
      rw [hφ_eq]
      exact le_max' _ _ (mem_image_of_mem score (mem_filter.mpr ⟨mem_univ ψ, hψ⟩))
    obtain ⟨dupSubCol, hdup_inj⟩ : ∃ f : G.edgeFinset → Fin 2,
        ∀ a ∈ duplexVerts G A φ,
          ∀ e₁ e₂ : G.edgeFinset, a ∈ e₁.1 → a ∈ e₂.1 → f e₁ = f e₂ → e₁ = e₂ := by
      let toIncA (a : V) (x : {e : G.edgeFinset // a ∈ e.1}) : G.incidenceFinset a :=
        ⟨x.1.1, (G.mem_incidenceFinset (e := x.1.1)).mpr ⟨mem_edgeFinset.mp x.1.2, x.2⟩⟩
      let dupEqv : ∀ a ∈ duplexVerts G A φ, {e : G.edgeFinset // a ∈ e.1} ≃ Fin 2 := by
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
        if h : a ∈ duplexVerts G A φ ∧ a ∈ e.1 then dupEqv a h.1 ⟨e, h.2⟩ else 0
      refine ⟨fun e => locA (aEnd e) e, fun a ha e₁ e₂ he₁ he₂ hf => ?_⟩
      have haA : a ∈ A := (mem_filter.mp ha).1
      have ha₁ : aEnd e₁ = a := (haEnd_eq e₁ haA he₁).symm
      have ha₂ : aEnd e₂ = a := (haEnd_eq e₂ haA he₂).symm
      change locA (aEnd e₁) e₁ = locA (aEnd e₂) e₂ at hf
      rw [ha₁, ha₂] at hf
      have hh₁ : a ∈ duplexVerts G A φ ∧ a ∈ e₁.1 := ⟨ha, he₁⟩
      have hh₂ : a ∈ duplexVerts G A φ ∧ a ∈ e₂.1 := ⟨ha, he₂⟩
      simp only [locA, hh₁, hh₂] at hf
      exact congrArg Subtype.val ((dupEqv a ha).injective hf)
    have hsingle_conf : ∀ (e f : G.edgeFinset), aEnd e ∉ duplexVerts G A φ → φ f = φ e →
        EdgesConflict G e.1 f.1 →
        aEnd f ∈ duplexVerts G A φ ∧ bEnd f ∈ (G.neighborFinset (aEnd e)).erase (bEnd e) := by
      intro e f he_sing hφf hconf
      rcases hend_spec e with ⟨haA, hbB, hab, he_eq⟩
      rcases hend_spec f with ⟨hafA, hbfB, _, hf_eq⟩
      rw [he_eq] at hconf
      rcases (edgesConflict_adj_iff_mem_neighborUnion G hab f.1).mp hconf with
        ⟨hne_fe, w, hwf, hwu⟩
      have hef_ne : f ≠ e := fun h => hne_fe (h ▸ he_eq)
      have haf_ne_ae : aEnd f ≠ aEnd e := by
        intro ha_eq
        apply he_sing
        simp only [duplexVerts, mem_filter]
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
        refine ⟨haA, ?_, ?_⟩
        · have hne_val : e.1 ≠ f.1 := fun h => hef_ne (Subtype.ext h.symm)
          have hc := congrArg Finset.card hpair_eq
          rw [card_pair hne_val, card_incidenceFinset_eq_degree] at hc
          exact hc.symm
        · intro x₁ x₂ hx₁ hx₂
          have hmem : ∀ x : G.edgeFinset, aEnd e ∈ x.1 → x = e ∨ x = f := by
            intro x hx
            have hinc : x.1 ∈ G.incidenceFinset (aEnd e) :=
              (G.mem_incidenceFinset (e := x.1)).mpr ⟨mem_edgeFinset.mp x.2, hx⟩
            rw [← hpair_eq] at hinc
            rcases mem_insert.mp hinc with h1 | h2
            · exact Or.inl (Subtype.ext h1)
            · exact Or.inr (Subtype.ext (mem_singleton.mp h2))
          rcases hmem x₁ hx₁ with rfl | rfl <;> rcases hmem x₂ hx₂ with rfl | rfl <;>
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
            exact nakprasit_single_no_adj_in_bucket G hdisj hbip hA hφ_bsing hφ_max
              haA hbB e he_eq he_sing hwb haf_ne_ae f (hf_eq ▸ Sym2.mem_mk_left _ _) hφf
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
      have hdf_dup : aEnd f ∈ duplexVerts G A φ := by
        by_contra hnot_f
        have hae_nb : aEnd e ∈ G.neighborFinset (bEnd f) :=
          (G.mem_neighborFinset (bEnd f) (aEnd e)).mpr
            (((G.mem_neighborFinset (aEnd e) (bEnd f)).mp (mem_of_mem_erase hbf_in)).symm)
        exact nakprasit_single_no_adj_in_bucket G hdisj hbip hA hφ_bsing hφ_max
          hafA hbfB f hf_eq hnot_f hae_nb haf_ne_ae.symm e (he_eq ▸ Sym2.mem_mk_left _ _) hφf.symm
      exact ⟨hdf_dup, hbf_in⟩
    obtain ⟨subCol, hsub_dup, hsub_sing⟩ : ∃ s : G.edgeFinset → Fin 2,
        (∀ e, aEnd e ∈ duplexVerts G A φ → s e = dupSubCol e) ∧
        (∀ e f, aEnd e ∉ duplexVerts G A φ → aEnd f ∈ duplexVerts G A φ → φ f = φ e →
          EdgesConflict G e.1 f.1 → s e ≠ dupSubCol f) := by
      have hex_one : ∀ e : G.edgeFinset, ∃ col : Fin 2,
          (aEnd e ∈ duplexVerts G A φ → col = dupSubCol e) ∧
          (aEnd e ∉ duplexVerts G A φ → ∀ f : G.edgeFinset, aEnd f ∈ duplexVerts G A φ →
            φ f = φ e → EdgesConflict G e.1 f.1 → col ≠ dupSubCol f) := by
        intro e
        by_cases hd : aEnd e ∈ duplexVerts G A φ
        · exact ⟨dupSubCol e, fun _ => rfl, fun hnot => False.elim (hnot hd)⟩
        · let badF : Finset G.edgeFinset :=
            univ.filter (fun f =>
              aEnd f ∈ duplexVerts G A φ ∧ φ f = φ e ∧ EdgesConflict G e.1 f.1)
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
    let packCol (x : Fin q) (y : Fin 2) : Fin (2 * q) := ⟨2 * x.1 + y.1, by omega⟩
    refine ⟨fun e => packCol (φ e) (subCol e), fun e₁ e₂ hconf heq => ?_⟩
    dsimp only [packCol] at heq
    have hval_eq : 2 * (φ e₁).1 + (subCol e₁).1 = 2 * (φ e₂).1 + (subCol e₂).1 :=
      congrArg (fun z : Fin (2 * q) => z.1) heq
    have hφ_lt₁ := (φ e₁).2
    have hφ_lt₂ := (φ e₂).2
    have hs_lt₁ := (subCol e₁).2
    have hs_lt₂ := (subCol e₂).2
    have hφ_eq12 : φ e₁ = φ e₂ := Fin.ext (by omega)
    have hsub_eq : subCol e₁ = subCol e₂ := Fin.ext (by omega)
    by_cases hd₁ : aEnd e₁ ∈ duplexVerts G A φ
    · by_cases hd₂ : aEnd e₂ ∈ duplexVerts G A φ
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
          rcases (edgesConflict_adj_iff_mem_neighborUnion G hab₁ e₂.1).mp hconf with
            ⟨_, w, hw, hwu⟩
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
    · by_cases hd₂ : aEnd e₂ ∈ duplexVerts G A φ
      · exact hsub_sing e₁ e₂ hd₁ hd₂ hφ_eq12.symm hconf (hsub_eq.trans (hsub_dup e₂ hd₂))
      · exact hd₂ (hsingle_conf e₁ e₂ hd₁ hφ_eq12.symm hconf).1

/-- **Headline Theorem #1 (`adnan_wang_of_min_part_maxDegree_le_two`)**:
Every finite simple bipartite graph `G` with `HasSideBoundedBipartition G 2` admits a strong edge
coloring with `(oreDegree G) ^ 2 / 4` colors across all Ore-degrees. -/
theorem adnan_wang_of_min_part_maxDegree_le_two_proof {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hside : HasSideBoundedBipartition G 2) :
    ∃ c : G.edgeFinset → Fin ((oreDegree G) ^ 2 / 4),
      IsStrongEdgeColoring G ((oreDegree G) ^ 2 / 4) c := by
  by_cases hle4 : oreDegree G ≤ 4
  · exact strong_colorable_of_side_three_and_oreDegree_le_four G
      (hside.mono_bound (by decide)) hle4
  · classical
    set θ₀ : ℕ := oreDegree G
    have h4lt : 4 < θ₀ := by omega
    suffices hgen : ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
        #H.edgeFinset = m → HasSideBoundedBipartition H 2 → oreDegree H ≤ θ₀ →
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
        rcases hsideH with ⟨A, B, hdisj, _, hbip, hdegA⟩
        have hdegB : ∀ b ∈ B, H.degree b ≤ θ₀ - 2 := by
          intro b _
          by_cases hb0 : H.degree b = 0
          · omega
          · obtain ⟨y, hby⟩ := (H.degree_pos_iff_exists_adj b).mp (by omega)
            have hy1 := hby.degree_pos_right
            have hy_ne1 := hleaf y
            have hsum := (degree_add_degree_le_oreDegree H hby).trans horeH
            omega
        obtain ⟨c₀, hc₀⟩ := strong_colorable_two_mul_of_maxDegree_le_two H hdisj hbip hdegA hdegB
        have hbound : 2 * (θ₀ - 2) ≤ θ₀ ^ 2 / 4 := by
          rcases Nat.even_or_odd θ₀ with ⟨k, hθk⟩ | ⟨k, hθk⟩
          · set d : ℕ := k - 3
            have hk : k = d + 3 := by omega
            have h1 : k + k - 2 = 2 * d + 4 := by omega
            have h2 : k + k = 2 * (d + 3) := by omega
            rw [hθk, h1, h2, two_mul_sq (d + 3)]
            have hexp : (d + 3) * (d + 3) = d * d + 6 * d + 9 := by
              rw [Nat.add_mul, Nat.mul_add]
              omega
            rw [hexp]
            omega
          · set d : ℕ := k - 2
            have hk : k = d + 2 := by omega
            have h1 : 2 * k + 1 - 2 = 2 * d + 3 := by omega
            have h2 : 2 * k + 1 = 2 * (d + 2) + 1 := by omega
            rw [hθk, h1, h2, two_mul_add_one_sq (d + 2)]
            have hexp : (d + 2) * (d + 2) = d * d + 4 * d + 4 := by
              rw [Nat.add_mul, Nat.mul_add]
              omega
            rw [hexp]
            omega
        exact hc₀.mono_colors hbound

end BipartiteStrongEdge
