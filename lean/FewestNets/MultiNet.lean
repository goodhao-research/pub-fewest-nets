/- Modified by Cyril Regner, Goodhao Research (2026).
   Based on Robert D. Barish, Durer-Counterexample-Lean4, revision 02aa6aaba14b1159a0e1bb9f40023bb4fba7ea71.
   Source: FlatDurer/AllAxes/Counting.lean
   Modified the component count for a partition into several developments.
   Apache License 2.0. See upstream/LICENSE.
-/
module

public import FlatDurer.AllAxes.Counting

public section

/-!
# Multi-piece edge unfoldings and the quotient-graph lower bound

A `p`-piece edge unfolding (multi-net) of a triangulated surface `F` partitions `F` into `p`
pairwise disjoint subsets `piece 0, …, piece (p - 1)`, each admitting a connected, non-overlapping
planar development (`IsNet (piece i) (φ i)`). Distinct pieces are laid out independently (no
disjointness between different pieces is required).

Main results:
* `hasMultiNet_one_iff`: `HasMultiNet F 1 ↔ ∃ φ, IsNet F φ`, confirming exact compatibility with
  Barish's `FlatDurer.IsNet`.
* `card_vert_le_card_edgeSet_add_card_cc`: for any finite simple graph `G`,
  `|V(G)| ≤ |E(G)| + |π₀(G)|`.
* `multi_net_lower_bound`: if `C` pairwise disjoint nonempty cells of `F` each admit no net, some
  face lies outside all cells, and every cross-cell shared edge belongs to a coarse edge set `E`
  where each edge lies in at most two faces of `F`, then every `p`-piece multi-net satisfies
  `2 * C + 1 ≤ E.card + p`.
-/

namespace FewestNets

open FlatDurer
open FlatDurer.AllAxes

/-! ## Definition of `p`-piece edge unfoldings -/

/-- A `p`-piece edge unfolding of the triangulated surface `F`: a partition of `F` into `p`
pairwise disjoint subfamilies `piece i`, each admitting a non-overlapping edge unfolding `φ i`.
Empty pieces are permitted, so `HasMultiNet F p` expresses unfoldability in at most `p` pieces. -/
@[expose] def IsMultiNet (F : Finset (Finset E3)) (p : ℕ)
    (piece : Fin p → Finset (Finset E3)) (φ : Fin p → Finset E3 → E3 → E2) : Prop :=
  (∀ i, piece i ⊆ F) ∧
  (∀ i j, i ≠ j → Disjoint (piece i) (piece j)) ∧
  (∀ T ∈ F, ∃ i, T ∈ piece i) ∧
  (∀ i, IsNet (piece i) (φ i))

/-- The triangulated surface `F` admits a `p`-piece (or fewer) non-overlapping edge unfolding. -/
@[expose] def HasMultiNet (F : Finset (Finset E3)) (p : ℕ) : Prop :=
  ∃ piece φ, IsMultiNet F p piece φ

/-- A strict `p`-piece edge unfolding where every piece is nonempty. -/
@[expose] def IsNonemptyMultiNet (F : Finset (Finset E3)) (p : ℕ)
    (piece : Fin p → Finset (Finset E3)) (φ : Fin p → Finset E3 → E3 → E2) : Prop :=
  IsMultiNet F p piece φ ∧ ∀ i, (piece i).Nonempty

/-- The triangulated surface `F` admits a strict `p`-piece non-overlapping edge unfolding. -/
@[expose] def HasNonemptyMultiNet (F : Finset (Finset E3)) (p : ℕ) : Prop :=
  ∃ piece φ, IsNonemptyMultiNet F p piece φ

theorem hasMultiNet_of_nonempty {F : Finset (Finset E3)} {p : ℕ}
    (h : HasNonemptyMultiNet F p) : HasMultiNet F p := by
  obtain ⟨piece, φ, hmn, _⟩ := h
  exact ⟨piece, φ, hmn⟩

/-- Compatibility check: `1`-piece multi-nets are equivalent to single-piece nets `IsNet`. -/
theorem hasMultiNet_one_iff {F : Finset (Finset E3)} :
    HasMultiNet F 1 ↔ ∃ φ, IsNet F φ := by
  constructor
  · rintro ⟨piece, φ, hsub, _, hcov, hnet⟩
    have heq : piece 0 = F := by
      apply Finset.Subset.antisymm (hsub 0)
      intro T hT
      obtain ⟨i, hi⟩ := hcov T hT
      rwa [Fin.eq_zero i] at hi
    exact ⟨φ 0, heq ▸ hnet 0⟩
  · rintro ⟨φ, hnet⟩
    refine ⟨fun _ => F, fun _ => φ, fun _ => Finset.Subset.rfl, ?_, fun T hT => ⟨0, hT⟩, fun _ => hnet⟩
    intro i j hij
    exact absurd (Fin.eq_zero i ▸ Fin.eq_zero j ▸ rfl) hij

/-- Compatibility check for nonempty `1`-piece multi-nets on nonempty surfaces. -/
theorem hasNonemptyMultiNet_one_iff {F : Finset (Finset E3)} (hF : F.Nonempty) :
    HasNonemptyMultiNet F 1 ↔ ∃ φ, IsNet F φ := by
  constructor
  · intro h; exact hasMultiNet_one_iff.1 (hasMultiNet_of_nonempty h)
  · rintro ⟨φ, hnet⟩
    refine ⟨fun _ => F, fun _ => φ, ⟨fun _ => Finset.Subset.rfl, ?_, fun T hT => ⟨0, hT⟩, fun _ => hnet⟩,
      fun _ => hF⟩
    intro i j hij
    exact absurd (Fin.eq_zero i ▸ Fin.eq_zero j ▸ rfl) hij

/-- Restricting a net to a connected subset yields a net. -/
theorem isNet_of_subset {F G : Finset (Finset E3)} {φ : Finset E3 → E3 → E2}
    (hsub : G ⊆ F) (hnet : IsNet F φ) (hcon : IsConnected G φ) : IsNet G φ := by
  refine ⟨?_, hcon, ?_⟩
  · intro T hT p hp q hq
    exact hnet.1 T (hsub hT) p hp q hq
  · rintro ⟨T, hT, T', hT', hne, hint⟩
    exact hnet.2.2 ⟨T, hsub hT, T', hsub hT', hne, hint⟩

/-! ## Finite-graph component inequality: `|V| ≤ |E| + |π₀|` -/

private theorem reach_induce_component {V : Type*} (G : SimpleGraph V) (c : G.ConnectedComponent)
    {u v : V} (hu : G.connectedComponentMk u = c) (hv : G.connectedComponentMk v = c)
    (hreach : G.Reachable u v) :
    (G.induce {x : V | G.connectedComponentMk x = c}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b d hab p' ih =>
    have hb : G.connectedComponentMk b = c :=
      (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hab)).symm.trans hu
    have hstep : (G.induce {x : V | G.connectedComponentMk x = c}).Adj ⟨a, hu⟩ ⟨b, hb⟩ := hab
    exact (SimpleGraph.Adj.reachable hstep).trans (ih hb hv)

/-- For any finite simple graph `G`, `|V(G)| ≤ |E(G)| + |π₀(G)|`. -/
theorem card_vert_le_card_edgeSet_add_card_cc {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nat.card V ≤ Nat.card G.edgeSet + Nat.card G.ConnectedComponent := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let comp (c : G.ConnectedComponent) := {x : V // G.connectedComponentMk x = c}
  let H (c : G.ConnectedComponent) : SimpleGraph (comp c) :=
    G.induce {x : V | G.connectedComponentMk x = c}
  have hHconn : ∀ c, (H c).Connected := by
    intro c
    obtain ⟨v₀, hv₀⟩ := c.exists_rep
    have : Nonempty (comp c) := ⟨⟨v₀, hv₀⟩⟩
    refine ⟨?_⟩
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    have hr : G.Reachable u v := SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)
    exact reach_induce_component G c hu hv hr
  have hcomp_bound : ∀ c, Nat.card (comp c) ≤ Nat.card (H c).edgeSet + 1 :=
    fun c => (hHconn c).card_vert_le_card_edgeSet_add_one
  -- Sum over all components
  have hV_sum : Nat.card V = ∑ c : G.ConnectedComponent, Nat.card (comp c) := by
    have e : (Σ c : G.ConnectedComponent, comp c) ≃ V :=
      Equiv.sigmaFiberEquiv G.connectedComponentMk
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Nat.card_eq_fintype_card]
  have hE_sum : (∑ c : G.ConnectedComponent, Nat.card (H c).edgeSet) ≤ Nat.card G.edgeSet := by
    have : ∀ c, Fintype (H c).edgeSet := fun c => Fintype.ofFinite _
    have : Fintype G.edgeSet := Fintype.ofFinite _
    let emb : (Σ c : G.ConnectedComponent, (H c).edgeSet) → G.edgeSet := fun ⟨c, ⟨e, he⟩⟩ =>
      ⟨e.map Subtype.val, by
        induction e using Sym2.ind with
        | h x y =>
          simpa [H, SimpleGraph.mem_edgeSet] using he⟩
    have hemb_inj : Function.Injective emb := by
      rintro ⟨c₁, ⟨e₁, he₁⟩⟩ ⟨c₂, ⟨e₂, he₂⟩⟩ h
      have hmap : e₁.map Subtype.val = e₂.map Subtype.val := congrArg Subtype.val h
      induction e₁ using Sym2.ind with
      | h x₁ y₁ =>
        induction e₂ using Sym2.ind with
        | h x₂ y₂ =>
          change s(x₁.1, y₁.1) = s(x₂.1, y₂.1) at hmap
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hmap
          have hc : c₁ = c₂ := by
            rcases hmap with ⟨hx, _⟩ | ⟨hx, _⟩
            · exact x₁.2.symm.trans (hx ▸ x₂.2)
            · exact x₁.2.symm.trans (hx ▸ y₂.2)
          subst hc
          have hpair : s(x₁, y₁) = s(x₂, y₂) := by
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
            rcases hmap with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · exact Or.inl ⟨Subtype.ext hx, Subtype.ext hy⟩
            · exact Or.inr ⟨Subtype.ext hx, Subtype.ext hy⟩
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext hpair))
    have hcard := Nat.card_le_card_of_injective emb hemb_inj
    simpa [Nat.card_eq_fintype_card, Fintype.card_sigma] using hcard
  have hsum_le : (∑ c : G.ConnectedComponent, Nat.card (comp c)) ≤
      (∑ c : G.ConnectedComponent, Nat.card (H c).edgeSet) + Nat.card G.ConnectedComponent := by
    calc ∑ c : G.ConnectedComponent, Nat.card (comp c)
        ≤ ∑ c : G.ConnectedComponent, (Nat.card (H c).edgeSet + 1) :=
          Finset.sum_le_sum fun c _ => hcomp_bound c
      _ = (∑ c : G.ConnectedComponent, Nat.card (H c).edgeSet) +
          ∑ _c : G.ConnectedComponent, 1 := Finset.sum_add_distrib
      _ = (∑ c : G.ConnectedComponent, Nat.card (H c).edgeSet) + Nat.card G.ConnectedComponent := by
          simp [Nat.card_eq_fintype_card]
  omega

/-! ## General quotient-graph lower bound for multi-nets -/

open Classical in
/-- **Multi-net quotient-graph lower bound.**
Given a `p`-piece multi-net of `F` and `C` pairwise disjoint nonempty cells, none of which admits
a net, together with at least one outside face and a set `E` of coarse edges covering every
cross-cell shared edge with each edge in at most two faces of `F`, we have
`2 * C + 1 ≤ E.card + p`. -/
theorem multi_net_lower_bound {F : Finset (Finset E3)} {p : ℕ}
    {piece : Fin p → Finset (Finset E3)} {φ : Fin p → Finset E3 → E3 → E2}
    (hmn : IsMultiNet F p piece φ)
    {C : ℕ} (cell : Fin C → Finset (Finset E3))
    (hsub : ∀ k, cell k ⊆ F)
    (hnonempty : ∀ k, (cell k).Nonempty)
    (hdisj : ∀ k l, k ≠ l → Disjoint (cell k) (cell l))
    (hout : ∃ T ∈ F, ∀ k, T ∉ cell k)
    (hnoNet : ∀ k, ∀ ψ, ¬ IsNet (cell k) ψ)
    (E : Finset (Finset E3))
    (hcross : ∀ k, ∀ A ∈ cell k, ∀ B ∈ F, B ∉ cell k → ∀ u v, u ≠ v → u ∈ A → v ∈ A →
      u ∈ B → v ∈ B → ({u, v} : Finset E3) ∈ E)
    (htwo : ∀ e ∈ E, (F.filter fun T => e ⊆ T).card ≤ 2) :
    2 * C + 1 ≤ E.card + p := by
  classical
  obtain ⟨hpiece_sub, hpiece_disj, hpiece_cov, hpiece_net⟩ := hmn
  -- Unique piece owner for each face in `F`
  let owner : {T // T ∈ F} → Fin p := fun a => Classical.choose (hpiece_cov a.1 a.2)
  have owner_mem : ∀ a : {T // T ∈ F}, a.1 ∈ piece (owner a) :=
    fun a => Classical.choose_spec (hpiece_cov a.1 a.2)
  have piece_eq_of_mem : ∀ {T : Finset E3} {i j : Fin p}, T ∈ piece i → T ∈ piece j → i = j := by
    intro T i j hi hj
    by_contra hne
    exact Finset.disjoint_left.1 (hpiece_disj i j hne) hi hj
  -- Piece-respecting hinge relation
  let H : Finset E3 → Finset E3 → Prop := fun A B =>
    ∃ i : Fin p, A ∈ piece i ∧ B ∈ piece i ∧ Hinged (φ i) A B
  have H_symm : ∀ A B, H A B → H B A := by
    rintro A B ⟨i, hA, hB, hAB⟩
    exact ⟨i, hB, hA, hinged_symm hAB⟩
  have H_same_piece : ∀ {A B i}, H A B → A ∈ piece i → B ∈ piece i := by
    rintro A B i ⟨j, hAj, hBj, _⟩ hAi
    rwa [piece_eq_of_mem hAi hAj]
  -- Groups (cells + outside)
  let grp : Finset E3 → Option (Fin C) := fun T =>
    if h : ∃ k, T ∈ cell k then some (Classical.choose h) else none
  have grp_cell : ∀ k, ∀ T ∈ cell k, grp T = some k := by
    intro k T hT
    have h : ∃ k, T ∈ cell k := ⟨k, hT⟩
    simp only [grp, h, ↓reduceDIte, Option.some.injEq]
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj _ _ hne) (Classical.choose_spec h) hT
  have cell_of_grp : ∀ k T, grp T = some k → T ∈ cell k := by
    intro k T h
    by_cases hT : ∃ k, T ∈ cell k
    · simp only [grp, hT, ↓reduceDIte, Option.some.injEq] at h
      rw [← h]; exact Classical.choose_spec hT
    · simp [grp, hT] at h
  -- Within-group, within-piece hinges
  let W : Finset E3 → Finset E3 → Prop := fun A B => grp A = grp B ∧ H A B
  have W_symm : ∀ A B, W A B → W B A := fun A B h => ⟨h.1.symm, H_symm _ _ h.2⟩
  let R := Relation.ReflTransGen W
  have R_symm : ∀ A B, R A B → R B A := by
    intro A B h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hW ih => exact Relation.ReflTransGen.head (W_symm _ _ hW) ih
  have R_grp : ∀ A B, R A B → grp A = grp B := by
    intro A B h
    induction h with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans hbc.1
  have R_piece : ∀ A B i, R A B → A ∈ piece i → B ∈ piece i := by
    intro A B i h hA
    induction h with
    | refl => exact hA
    | tail _ hW ih => exact H_same_piece hW.2 ih
  -- Quotient vertices and quotient graph
  let s : Setoid {T // T ∈ F} :=
    ⟨fun a b => R a.1 b.1, ⟨fun _ => Relation.ReflTransGen.refl, fun h => R_symm _ _ h,
      fun h1 h2 => h1.trans h2⟩⟩
  let V := Quotient s
  let mk : {T // T ∈ F} → V := Quotient.mk s
  have mk_eq : ∀ a b, mk a = mk b → R a.1 b.1 := fun a b h => Quotient.exact h
  have mk_sound : ∀ a b, R a.1 b.1 → mk a = mk b := fun a b h => Quotient.sound h
  have grp_of_mk : ∀ a b, mk a = mk b → grp a.1 = grp b.1 := fun a b h => R_grp _ _ (mk_eq a b h)
  let rel : V → V → Prop := fun x y => ∃ a b : {T // T ∈ F}, mk a = x ∧ mk b = y ∧ H a.1 b.1
  have rel_symm : ∀ x y, rel x y → rel y x := by
    rintro x y ⟨a, b, ha, hb, hab⟩
    exact ⟨b, a, hb, ha, H_symm _ _ hab⟩
  let G : SimpleGraph V := SimpleGraph.fromRel rel
  have G_adj : ∀ x y, G.Adj x y ↔ x ≠ y ∧ rel x y := by
    intro x y
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact ⟨h1, h2⟩
      · exact ⟨h1, rel_symm _ _ h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inl h2⟩
  -- Every cell must split into at least two `R`-classes
  have hsplit : ∀ k, ∃ T ∈ cell k, ∃ T' ∈ cell k, ¬ R T T' := by
    intro k
    by_contra hall
    push Not at hall
    obtain ⟨T₁, hT₁⟩ := hnonempty k
    let i := owner ⟨T₁, hsub k hT₁⟩
    have hT₁i : T₁ ∈ piece i := owner_mem ⟨T₁, hsub k hT₁⟩
    have hcell_sub_i : cell k ⊆ piece i := fun T hT => R_piece T₁ T i (hall T₁ hT₁ T hT) hT₁i
    have hcell_con : IsConnected (cell k) (φ i) := by
      intro A hA B hB
      have hR : R A B := hall A hA B hB
      induction hR with
      | refl => exact Relation.ReflTransGen.refl
      | @tail B' B'' hAB' hW ih =>
        have g1 : grp B' = some k := (R_grp A B' hAB').symm.trans (grp_cell k A hA)
        have hB' : B' ∈ cell k := cell_of_grp k B' g1
        have hB'' : B'' ∈ cell k := cell_of_grp k B'' (hW.1.symm.trans g1)
        obtain ⟨j, hB'j, _, hhinge⟩ := hW.2
        have hji : j = i := piece_eq_of_mem hB'j (hcell_sub_i hB')
        subst hji
        exact (ih hB').tail ⟨hB', hB'', hhinge⟩
    exact hnoNet k (φ i) (isNet_of_subset hcell_sub_i (hpiece_net i) hcell_con)
  -- Injection of `2 * C + 1` vertices into `V`
  obtain ⟨T₀, hT₀F, hT₀out⟩ := hout
  have hgrp0 : grp T₀ = none := by
    have : ¬ ∃ k, T₀ ∈ cell k := fun ⟨k, hk⟩ => hT₀out k hk
    simp [grp, this]
  choose Tk hTk Tk' hTk' hnot using hsplit
  let ι : (Fin C × Bool) ⊕ Unit → V := fun x =>
    match x with
    | Sum.inl (k, false) => mk ⟨Tk k, hsub k (hTk k)⟩
    | Sum.inl (k, true) => mk ⟨Tk' k, hsub k (hTk' k)⟩
    | Sum.inr _ => mk ⟨T₀, hT₀F⟩
  have hι : Function.Injective ι := by
    intro x y hxy
    rcases x with ⟨k, bk⟩ | u <;> rcases y with ⟨l, bl⟩ | v
    · cases bk <;> cases bl <;> simp only [ι] at hxy
      · have hg := grp_of_mk _ _ hxy
        rw [grp_cell k _ (hTk k), grp_cell l _ (hTk l)] at hg
        cases hg; rfl
      · have hg := grp_of_mk _ _ hxy
        rw [grp_cell k _ (hTk k), grp_cell l _ (hTk' l)] at hg
        cases hg
        exact absurd (mk_eq _ _ hxy) (hnot k)
      · have hg := grp_of_mk _ _ hxy
        rw [grp_cell k _ (hTk' k), grp_cell l _ (hTk l)] at hg
        cases hg
        exact absurd (R_symm _ _ (mk_eq _ _ hxy)) (hnot k)
      · have hg := grp_of_mk _ _ hxy
        rw [grp_cell k _ (hTk' k), grp_cell l _ (hTk' l)] at hg
        cases hg; rfl
    · cases bk <;> simp only [ι] at hxy
      · have hg := grp_of_mk _ _ hxy
        rw [grp_cell k _ (hTk k), hgrp0] at hg; cases hg
      · have hg := grp_of_mk _ _ hxy
        rw [grp_cell k _ (hTk' k), hgrp0] at hg; cases hg
    · cases bl <;> simp only [ι] at hxy
      · have hg := grp_of_mk _ _ hxy
        rw [grp_cell l _ (hTk l), hgrp0] at hg; cases hg
      · have hg := grp_of_mk _ _ hxy
        rw [grp_cell l _ (hTk' l), hgrp0] at hg; cases hg
    · rfl
  have : Finite V := Quotient.finite s
  have hV : 2 * C + 1 ≤ Nat.card V := by
    have := Nat.card_le_card_of_injective ι hι
    simpa [Nat.card_sum, Nat.card_prod, mul_comm] using this
  -- Number of connected components of `G` is at most `p`
  have hreach_piece : ∀ (i : Fin p) (a : {T // T ∈ F}) (B : Finset E3),
      Relation.ReflTransGen (fun A B => A ∈ piece i ∧ B ∈ piece i ∧ Hinged (φ i) A B) a.1 B →
      ∀ hB : B ∈ F, G.Reachable (mk a) (mk ⟨B, hB⟩) := by
    intro i a B h
    induction h with
    | refl => intro hB; exact SimpleGraph.Reachable.refl _
    | @tail B' B'' _ hstep ih =>
      intro hB''
      have hB'F : B' ∈ F := hpiece_sub i hstep.1
      have r1 := ih hB'F
      by_cases heq : mk ⟨B', hB'F⟩ = mk ⟨B'', hB''⟩
      · rw [← heq]; exact r1
      · exact r1.trans (SimpleGraph.Adj.reachable ((G_adj _ _).2
          ⟨heq, ⟨B', hB'F⟩, ⟨B'', hB''⟩, rfl, rfl, ⟨i, hstep.1, hstep.2.1, hstep.2.2⟩⟩))
  let repFace : G.ConnectedComponent → {T // T ∈ F} := fun c =>
    Classical.choose (Quotient.exists_rep (Classical.choose c.exists_rep))
  have hrep_cc : ∀ c : G.ConnectedComponent, G.connectedComponentMk (mk (repFace c)) = c := by
    intro c
    have h1 : mk (repFace c) = Classical.choose c.exists_rep :=
      Classical.choose_spec (Quotient.exists_rep (Classical.choose c.exists_rep))
    rw [h1]
    exact Classical.choose_spec c.exists_rep
  let ccOwner : G.ConnectedComponent → Fin p := fun c => owner (repFace c)
  have hcc_inj : Function.Injective ccOwner := by
    intro c₁ c₂ hEq
    set i := ccOwner c₁
    have h1 : (repFace c₁).1 ∈ piece i := owner_mem (repFace c₁)
    have h2 : (repFace c₂).1 ∈ piece i := by
      have hEq' : i = owner (repFace c₂) := hEq
      have := owner_mem (repFace c₂)
      rwa [← hEq'] at this
    have hpath := (hpiece_net i).2.1 (repFace c₁).1 h1 (repFace c₂).1 h2
    have hreach := hreach_piece i (repFace c₁) (repFace c₂).1 hpath (repFace c₂).2
    rw [← hrep_cc c₁, ← hrep_cc c₂]
    exact SimpleGraph.ConnectedComponent.sound hreach
  have hCC_le : Nat.card G.ConnectedComponent ≤ p := by
    have := Nat.card_le_card_of_injective ccOwner hcc_inj
    simpa using this
  -- Edges of `G` are covered by coarse edges `E`
  let v₀ : V := mk ⟨T₀, hT₀F⟩
  let g : {e // e ∈ E} → Sym2 V := fun e =>
    if h : ∃ a b : {T // T ∈ F}, a ≠ b ∧ e.1 ⊆ a.1 ∧ e.1 ⊆ b.1 then
      s(mk (Classical.choose h), mk (Classical.choose (Classical.choose_spec h)))
    else s(v₀, v₀)
  have hpair : ∀ e ∈ E, ∀ a b a' : {T // T ∈ F}, a ≠ b → e ⊆ a.1 → e ⊆ b.1 → e ⊆ a'.1 →
      a' = a ∨ a' = b := by
    intro e he a b a' hab ha hb ha'
    by_contra hne
    push Not at hne
    have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    have h1 : a'.1 ≠ a.1 := fun h => hne.1 (Subtype.ext h)
    have h2 : a'.1 ≠ b.1 := fun h => hne.2 (Subtype.ext h)
    have hsubset : ({a.1, b.1, a'.1} : Finset (Finset E3)) ⊆ F.filter fun T => e ⊆ T := by
      intro T hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨a.2, ha⟩
      · exact Finset.mem_filter.2 ⟨b.2, hb⟩
      · exact Finset.mem_filter.2 ⟨a'.2, ha'⟩
    have := (Finset.card_le_card hsubset).trans (htwo e he)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] at this
    · omega
    · simpa using h2.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab', h1.symm⟩
  have hcover : ∀ x ∈ G.edgeSet, ∃ e, g e = x := by
    intro x hx
    induction x using Sym2.ind with
    | h v w =>
      rw [SimpleGraph.mem_edgeSet, G_adj] at hx
      obtain ⟨hvw, a, b, rfl, rfl, hab⟩ := hx
      have hgrp : grp a.1 ≠ grp b.1 := fun h => hvw (mk_sound a b
        (Relation.ReflTransGen.single ⟨h, hab⟩))
      have hab_ne : a ≠ b := fun h => hvw (by rw [h])
      obtain ⟨i, _, _, u, v', huv, hua, hva, hub, hvb, _, _⟩ := hab
      have he : ({u, v'} : Finset E3) ∈ E := by
        rcases hga : grp a.1 with _ | k
        · rcases hgb : grp b.1 with _ | l
          · exact absurd (hga.trans hgb.symm) hgrp
          · have hb := cell_of_grp l b.1 hgb
            have ha : a.1 ∉ cell l := fun h => by rw [grp_cell l _ h] at hga; cases hga
            exact hcross l b.1 hb a.1 a.2 ha u v' huv hub hvb hua hva
        · have ha := cell_of_grp k a.1 hga
          have hb : b.1 ∉ cell k := fun h => hgrp (by rw [hga, grp_cell k _ h])
          exact hcross k a.1 ha b.1 b.2 hb u v' huv hua hva hub hvb
      refine ⟨⟨{u, v'}, he⟩, ?_⟩
      have hsa : ({u, v'} : Finset E3) ⊆ a.1 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hsb : ({u, v'} : Finset E3) ⊆ b.1 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hex : ∃ a b : {T // T ∈ F}, a ≠ b ∧ ({u, v'} : Finset E3) ⊆ a.1 ∧
          ({u, v'} : Finset E3) ⊆ b.1 := ⟨a, b, hab_ne, hsa, hsb⟩
      have key : ∀ a' b' : {T // T ∈ F}, a' ≠ b' → ({u, v'} : Finset E3) ⊆ a'.1 →
          ({u, v'} : Finset E3) ⊆ b'.1 → s(mk a', mk b') = s(mk a, mk b) := by
        intro a' b' hne' ha' hb'
        rcases hpair _ he a b a' hab_ne hsa hsb ha' with h1 | h1 <;>
          rcases hpair _ he a b b' hab_ne hsa hsb hb' with h2 | h2
        · exact absurd (h1.trans h2.symm) hne'
        · rw [h1, h2]
        · rw [h1, h2, Sym2.eq_swap]
        · exact absurd (h1.trans h2.symm) hne'
      have hspec := Classical.choose_spec hex
      have hspec' := Classical.choose_spec hspec
      simp only [g, hex, ↓reduceDIte]
      exact key _ _ hspec'.1 hspec'.2.1 hspec'.2.2
  have hEle : Nat.card G.edgeSet ≤ E.card := by
    let f : {e : {e // e ∈ E} // g e ∈ G.edgeSet} → G.edgeSet := fun e => ⟨g e.1, e.2⟩
    have hf : Function.Surjective f := by
      rintro ⟨x, hx⟩
      obtain ⟨e, he⟩ := hcover x hx
      exact ⟨⟨e, he ▸ hx⟩, Subtype.ext he⟩
    calc Nat.card G.edgeSet ≤ Nat.card {e : {e // e ∈ E} // g e ∈ G.edgeSet} :=
          Nat.card_le_card_of_surjective f hf
      _ ≤ Nat.card {e // e ∈ E} := Finite.card_subtype_le _
      _ = E.card := Nat.card_eq_finsetCard E
  have hG := card_vert_le_card_edgeSet_add_card_cc G
  omega

end FewestNets
