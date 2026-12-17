/- Modified by Cyril Regner, Goodhao Research (2026).
   Based on Robert D. Barish, Durer-Counterexample-Lean4, revision 02aa6aaba14b1159a0e1bb9f40023bb4fba7ea71.
   Source: FlatDurer/AllAxes/Proof_ax_protected.lean
   Adapted the protected-cell argument to a variable grid and derived a lower bound on pieces.
   Apache License 2.0. See upstream/LICENSE.
-/
module

public import FewestNets.MultiNet
public import FewestNets.Parametric.Construction
public import FewestNets.Parametric.FaceCount
public import FewestNets.Parametric.VertexCount
public import FewestNets.Parametric.Rational
public import FewestNets.Parametric.ProtectedFaces
public import FlatDurer.Forest.Main

public section

/-!
# Asymptotic resolution of GFALOP Open Problem 22.1 (*Fewest Nets*) to `Θ(F)`

Using the parametric family `FewestNets.Parametric.axSolid` indexed by any integer `N ≥ 2⁹¹`
(with `hh = 2 / N`, `dd = hh³`, `gg = 2⁻⁶⁵⁵³⁷ · hh⁶`), we prove unconditionally in Lean 4:

* `parametric_family_theorem`: for EVERY `N ≥ 2⁹¹`, `P_N` is a rational strictly convex
  triangulated 3-polytope with `274 · (2N)² + 2 · (2N) + 6` vertices and
  `F(P_N) = 548 · (2N)² + 4 · (2N) + 8` triangular faces such that every `p`-piece
  non-overlapping edge unfolding satisfies `p ≥ 2 · (2N)² - 2 · (2N) + 1` and `F(P_N) ≤ 275 · p`.
* `open_problem_22_1_asymptotic_linear`: for every `F₀ : ℕ`, there exists a rational strictly
  convex triangulated 3-polytope `S` with `F₀ ≤ (faces S).card` whose every `p`-piece edge
  unfolding satisfies `(faces S).card ≤ 275 · p` (`p = Ω(F)`).
* `open_problem_22_1_sharp_slope_274`: asymptotic lower slope `1 / 274`, i.e., for every rational
  `a / b < 1 / 274` (`274 · a < b`) and every `F₀ : ℕ`, there exists `S` with `F₀ ≤ (faces S).card`
  and `a · (faces S).card ≤ b · p` for every `p`-piece edge unfolding.
-/

namespace FewestNets
namespace Infinite

open FlatDurer
open FlatDurer.AllAxes
open FewestNets.Parametric

section FixedParam
variable [P : AllAxesParams]

omit P in
private theorem squeezeLin_one_comp (u : E3) (L : E3 →ₗ[ℝ] E3) :
    (squeezeLin u 1).comp L = L := by
  ext x i
  simp [squeeze_one]

private theorem privFacts : PrivFacts where
  inj := fun _ hx _ hy _ _ h3 h71 h71' h => PtInj.int_eq hx hy h3 h71 h71' h
  lat := fun _ hx _ h3 h71 i j => PtInj.int_ne_latPt hx h3 h71 i j
  pole := fun _ hx _ h3 h71 => PtInj.int_ne_special hx h3 h71 (Or.inl rfl)
  apex := fun _ hx _ h3 h71 =>
    ⟨PtInj.int_ne_special hx h3 h71 (Or.inr (Or.inl rfl)),
     PtInj.int_ne_special hx h3 h71 (Or.inr (Or.inr (Or.inl rfl))),
     PtInj.int_ne_special hx h3 h71 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
     PtInj.int_ne_special hx h3 h71 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩

private theorem param_mem_cellIdx {x : CellIdx} :
    x ∈ cellIdx ↔ (-NN ≤ x.1.1 ∧ x.1.1 < NN) ∧ (-NN ≤ x.1.2 ∧ x.1.2 < NN) ∧ x.2 < 4 := by
  unfold cellIdx squareIdx
  rw [Finset.mem_product, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico, Finset.mem_range]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- Every cell `x ∈ cellIdx` of `P_N` is a `GoodCellMap (cellL x) εA τA` at `s = 1`. -/
theorem param_cell_good_all (x : CellIdx) (hx : x ∈ cellIdx) :
    GoodCellMap (cellL x) εA τA := by
  rcases x with ⟨⟨a, b⟩, k⟩
  obtain ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, _⟩ := param_mem_cellIdx.1 hx
  dsimp only at ha1 ha2 hb1 hb2
  have hpos : 0 < hh := prot_hh_pos
  have hNN : hh * (NN : ℝ) = 2 := hh_NN
  have hX : |hh * ((a : ℝ) + 1 / 2)| ≤ 2 := by
    have r1 : -(NN : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have r2 : (a : ℝ) + 1 ≤ (NN : ℝ) := by exact_mod_cast ha2
    rw [abs_le]
    constructor <;> nlinarith
  have hY : |hh * ((b : ℝ) + 1 / 2)| ≤ 2 := by
    have r1 : -(NN : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    have r2 : (b : ℝ) + 1 ≤ (NN : ℝ) := by exact_mod_cast hb2
    rw [abs_le]
    constructor <;> nlinarith
  set X : ℝ := hh * ((a : ℝ) + 1 / 2)
  set Y : ℝ := hh * ((b : ℝ) + 1 / 2)
  have hgood := prot_cell_good a b k (u := sig X Y) (norm_sig X Y) rfl hX hY
    (by simp [X]; linarith) (by simp [Y]; linarith) zero_lt_one le_rfl
  rwa [squeezeLin_one_comp] at hgood

/-- No cell `x ∈ cellIdx` of `P_N` admits a single-piece net. -/
theorem param_cell_no_net (x : CellIdx) (hx : x ∈ cellIdx) (ψ : Finset E3 → E3 → E2) :
    ¬ IsNet (genCellFaces (cellPoint x)) ψ := by
  rintro ⟨hdev, hcon, hnov⟩
  have hFC := facesConnected_of_isConnected_gen (cellPoint x) (ax_cell_inj x hx) ψ hcon
  obtain ⟨par, hpar, hhinge⟩ := forest_rimForest_of_connected _ hFC
  have hhinge' : ∀ a b, tIntEdgeB a b = true → ¬ IsParentEdge par a b →
      HingedGen (cellPt (cenPt x.1.1 x.1.2) (cellL x)) ψ a b := by
    intro a b hab hnp
    rcases hhinge a b hab hnp with h | h
    · exact h
    · intro f hf g hg hfg haf hbf hag hbg
      exact h f hf g hg hfg hbf haf hbg hag
  have hov := cell_overlap_of_forest_linear (cellL x) (cenPt x.1.1 x.1.2)
    (param_cell_good_all x hx) ψ hdev par hpar hhinge' (template_witness_robust par hpar)
  exact hnov hov

/-! ## Coarse edge skeleton for `P_N` -/

open Classical in
noncomputable def paramSpokeEdges : Finset (Finset E3) :=
  (squareIdx ×ˢ Finset.range 4).image fun y =>
    ({cenPt y.1.1 y.1.2,
      latPt (sqCorner y.1.1 y.1.2 y.2).1 (sqCorner y.1.1 y.1.2 y.2).2} : Finset E3)

open Classical in
noncomputable def paramHorizEdges : Finset (Finset E3) :=
  (Finset.Ico (-NN) NN ×ˢ Finset.Icc (-NN) NN).image fun y =>
    ({latPt y.1 y.2, latPt (y.1 + 1) y.2} : Finset E3)

open Classical in
noncomputable def paramVertEdges : Finset (Finset E3) :=
  (Finset.Icc (-NN) NN ×ˢ Finset.Ico (-NN) NN).image fun y =>
    ({latPt y.1 y.2, latPt y.1 (y.2 + 1)} : Finset E3)

open Classical in
noncomputable def paramMacroEdges : Finset (Finset E3) :=
  paramSpokeEdges ∪ paramHorizEdges ∪ paramVertEdges

theorem paramMacroEdges_card_le : paramMacroEdges.card ≤ 6 * (2 * P.N) ^ 2 + 2 * (2 * P.N) := by
  classical
  have h1 : paramSpokeEdges.card ≤ 4 * (2 * P.N) ^ 2 := by
    calc paramSpokeEdges.card ≤ (squareIdx ×ˢ Finset.range 4).card := Finset.card_image_le
      _ = 4 * (2 * P.N) ^ 2 := by simpa [cellIdx] using FaceCount.card_cellIdx
  have h2 : paramHorizEdges.card ≤ (2 * P.N) ^ 2 + 2 * P.N := by
    calc paramHorizEdges.card ≤ (Finset.Ico (-NN) NN ×ˢ Finset.Icc (-NN) NN).card := Finset.card_image_le
      _ = (2 * P.N) * (2 * P.N + 1) := by rw [Finset.card_product, VCount.Ico_card, VCount.Icc_card]
      _ = (2 * P.N) ^ 2 + 2 * P.N := by ring
  have h3 : paramVertEdges.card ≤ (2 * P.N) ^ 2 + 2 * P.N := by
    calc paramVertEdges.card ≤ (Finset.Icc (-NN) NN ×ˢ Finset.Ico (-NN) NN).card := Finset.card_image_le
      _ = (2 * P.N + 1) * (2 * P.N) := by rw [Finset.card_product, VCount.Icc_card, VCount.Ico_card]
      _ = (2 * P.N) ^ 2 + 2 * P.N := by ring
  have hu1 : paramMacroEdges.card ≤ (paramSpokeEdges ∪ paramHorizEdges).card + paramVertEdges.card :=
    Finset.card_union_le _ _
  have hu2 : (paramSpokeEdges ∪ paramHorizEdges).card ≤ paramSpokeEdges.card + paramHorizEdges.card :=
    Finset.card_union_le _ _
  omega

omit P in
private theorem sqCorner_mod4 (a b : ℤ) (k : ℕ) : sqCorner a b (k % 4) = sqCorner a b k := by
  simp [sqCorner]

theorem param_cross_mem_macroEdges (x : CellIdx) (hx : x ∈ cellIdx)
    {A B : Finset E3} (hA : A ∈ genCellFaces (cellPoint x)) (hB : B ∈ axFaces)
    (hBx : B ∉ genCellFaces (cellPoint x))
    {u v : E3} (huv : u ≠ v) (huA : u ∈ A) (hvA : v ∈ A) (huB : u ∈ B) (hvB : v ∈ B) :
    ({u, v} : Finset E3) ∈ paramMacroEdges := by
  classical
  obtain ⟨r, hr, rfl⟩ := prot_cross_corners privFacts hx hA hB hBx huA huB
  obtain ⟨r', hr', rfl⟩ := prot_cross_corners privFacts hx hA hB hBx hvA hvB
  have hrr' : r ≠ r' := fun h => huv (by rw [h])
  rcases x with ⟨⟨a, b⟩, k⟩
  obtain ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, hk⟩ := param_mem_cellIdx.1 hx
  dsimp only at ha1 ha2 hb1 hb2 hk
  have hsq : (a, b) ∈ squareIdx := by
    unfold squareIdx
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
    exact ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
  have hspoke : ∀ m : ℕ,
      ({cenPt a b, latPt (sqCorner a b m).1 (sqCorner a b m).2} : Finset E3) ∈ paramMacroEdges := by
    intro m
    refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    refine Finset.mem_image.2 ⟨((a, b), m % 4), Finset.mem_product.2 ⟨hsq, Finset.mem_range.2 (by omega)⟩, ?_⟩
    simp [sqCorner_mod4]
  have hhoriz : ∀ i j : ℤ, -NN ≤ i → i < NN → -NN ≤ j → j ≤ NN →
      ({latPt i j, latPt (i + 1) j} : Finset E3) ∈ paramMacroEdges := by
    intro i j hi1 hi2 hj1 hj2
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    exact Finset.mem_image.2 ⟨(i, j),
      Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨hi1, hi2⟩, Finset.mem_Icc.2 ⟨hj1, hj2⟩⟩, rfl⟩
  have hvert : ∀ i j : ℤ, -NN ≤ i → i ≤ NN → -NN ≤ j → j < NN →
      ({latPt i j, latPt i (j + 1)} : Finset E3) ∈ paramMacroEdges := by
    intro i j hi1 hi2 hj1 hj2
    refine Finset.mem_union_right _ ?_
    exact Finset.mem_image.2 ⟨(i, j),
      Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hi1, hi2⟩, Finset.mem_Ico.2 ⟨hj1, hj2⟩⟩, rfl⟩
  interval_cases r <;> interval_cases r'
  · exact absurd rfl hrr'
  · rw [prot_cellPoint_zero, prot_cellPoint_one]; exact hspoke k
  · rw [prot_cellPoint_zero, prot_cellPoint_two]; exact hspoke (k + 1)
  · rw [prot_cellPoint_one, prot_cellPoint_zero, Finset.pair_comm]; exact hspoke k
  · exact absurd rfl hrr'
  · rw [prot_cellPoint_one, prot_cellPoint_two]
    interval_cases k <;> simp only [sqCorner]
    · exact hhoriz a b ha1 ha2 hb1 (by omega)
    · exact hvert (a + 1) b (by omega) (by omega) hb1 hb2
    · rw [Finset.pair_comm]; exact hhoriz a (b + 1) ha1 ha2 (by omega) (by omega)
    · rw [Finset.pair_comm]; exact hvert a b ha1 (by omega) hb1 hb2
  · rw [prot_cellPoint_two, prot_cellPoint_zero, Finset.pair_comm]; exact hspoke (k + 1)
  · rw [prot_cellPoint_two, prot_cellPoint_one, Finset.pair_comm]
    interval_cases k <;> simp only [sqCorner]
    · exact hhoriz a b ha1 ha2 hb1 (by omega)
    · exact hvert (a + 1) b (by omega) (by omega) hb1 hb2
    · rw [Finset.pair_comm]; exact hhoriz a (b + 1) ha1 ha2 (by omega) (by omega)
    · rw [Finset.pair_comm]; exact hvert a b ha1 (by omega) hb1 hb2
  · exact absurd rfl hrr'

/-! ## Every coarse edge of `P_N` lies in at most two faces -/

private theorem param_cells_cen_lat {a b c₁ c₂ : ℤ} {m₁ m₂ : ℕ}
    (hm : ∀ k, k < 4 → (sqCorner a b k = (c₁, c₂) ∨ sqCorner a b (k + 1) = (c₁, c₂)) → k = m₁ ∨ k = m₂) :
    ∀ z ∈ cellIdx, ∀ r r', r < 3 → r' < 3 → cellPoint z r = cenPt a b → cellPoint z r' = latPt c₁ c₂ →
      z = ((a, b), m₁) ∨ z = ((a, b), m₂) := by
  intro z hz r r' hr hr' h1 h2
  have hz4 := (param_mem_cellIdx.1 hz).2.2
  interval_cases r
  · rw [prot_cellPoint_zero] at h1
    obtain ⟨e1, e2⟩ := prot_cenPt_inj h1
    obtain ⟨⟨a', b'⟩, k⟩ := z
    simp only at e1 e2 hz4 ⊢
    subst e1 e2
    interval_cases r'
    · rw [prot_cellPoint_zero] at h2; exact absurd h2.symm (prot_latPt_ne_cenPt _ _ _ _)
    · rw [prot_cellPoint_one] at h2
      have := prot_latPt_inj h2
      rcases hm k hz4 (Or.inl (Prod.ext this.1 this.2)) with h | h <;> simp [h]
    · rw [prot_cellPoint_two] at h2
      have := prot_latPt_inj h2
      rcases hm k hz4 (Or.inr (Prod.ext this.1 this.2)) with h | h <;> simp [h]
  · rw [prot_cellPoint_one] at h1; exact absurd h1 (prot_latPt_ne_cenPt _ _ _ _)
  · rw [prot_cellPoint_two] at h1; exact absurd h1 (prot_latPt_ne_cenPt _ _ _ _)

private theorem param_cells_lat_lat {c₁ c₂ d₁ d₂ : ℤ} {y₁ y₂ : CellIdx}
    (hm : ∀ a b : ℤ, ∀ k, k < 4 →
      ((sqCorner a b k = (c₁, c₂) ∧ sqCorner a b (k + 1) = (d₁, d₂)) ∨
        (sqCorner a b k = (d₁, d₂) ∧ sqCorner a b (k + 1) = (c₁, c₂))) →
      ((a, b), k) = y₁ ∨ ((a, b), k) = y₂)
    (hne : (c₁, c₂) ≠ (d₁, d₂)) :
    ∀ z ∈ cellIdx, ∀ r r', r < 3 → r' < 3 → cellPoint z r = latPt c₁ c₂ →
      cellPoint z r' = latPt d₁ d₂ → z = y₁ ∨ z = y₂ := by
  intro z hz r r' hr hr' h1 h2
  have hz4 := (param_mem_cellIdx.1 hz).2.2
  obtain ⟨⟨a, b⟩, k⟩ := z
  simp only at hz4
  have lp : ∀ (p : ℤ × ℤ) (e₁ e₂ : ℤ), latPt p.1 p.2 = latPt e₁ e₂ → p = (e₁, e₂) := fun p e₁ e₂ h =>
    Prod.ext (prot_latPt_inj h).1 (prot_latPt_inj h).2
  interval_cases r
  · rw [prot_cellPoint_zero] at h1; exact absurd h1.symm (prot_latPt_ne_cenPt _ _ _ _)
  · rw [prot_cellPoint_one] at h1
    have e1 := lp _ _ _ h1
    interval_cases r'
    · rw [prot_cellPoint_zero] at h2; exact absurd h2.symm (prot_latPt_ne_cenPt _ _ _ _)
    · rw [prot_cellPoint_one] at h2; exact absurd (e1.symm.trans (lp _ _ _ h2)) hne
    · rw [prot_cellPoint_two] at h2
      exact hm a b k hz4 (Or.inl ⟨e1, lp _ _ _ h2⟩)
  · rw [prot_cellPoint_two] at h1
    have e1 := lp _ _ _ h1
    interval_cases r'
    · rw [prot_cellPoint_zero] at h2; exact absurd h2.symm (prot_latPt_ne_cenPt _ _ _ _)
    · rw [prot_cellPoint_one] at h2
      exact hm a b k hz4 (Or.inr ⟨lp _ _ _ h2, e1⟩)
    · rw [prot_cellPoint_two] at h2; exact absurd (e1.symm.trans (lp _ _ _ h2)) hne

private theorem param_not_apex_cen (a b : ℤ) : ∀ T ∈ apexFaces ∪ polarFaces, cenPt a b ∉ T := by
  intro T hT hp
  rcases prot_mem_apex_polar hT hp with h | h | h | h | h | ⟨_, _, _, h⟩
  · exact prot_cenPt_ne_pole a b h
  · exact prot_cenPt_ne_apex a b _ (norm_sig _ _) h
  · exact prot_cenPt_ne_apex a b _ (norm_sig _ _) h
  · exact prot_cenPt_ne_apex a b _ (norm_sig _ _) h
  · exact prot_cenPt_ne_apex a b _ (norm_sig _ _) h
  · exact prot_latPt_ne_cenPt _ _ _ _ h.symm

private theorem param_pole_not_cell {x : CellIdx} (hx : x ∈ cellIdx) :
    ∀ T ∈ genCellFaces (cellPoint x), southPole ∉ T := by
  intro T hT hs
  obtain ⟨f, hf, rfl⟩ := prot_mem_genCellFaces.1 hT
  obtain ⟨t, htf, he⟩ := prot_exists_row_of_mem hs
  have ht := prot_tmem_lt hf htf
  by_cases h3 : 3 ≤ t
  · exact privFacts.pole x hx t h3 ht he.symm
  · interval_cases t
    · rw [prot_cellPoint_zero] at he; exact prot_cenPt_ne_pole _ _ he.symm
    · rw [prot_cellPoint_one] at he; exact prot_latPt_ne_pole _ _ he.symm
    · rw [prot_cellPoint_two] at he; exact prot_latPt_ne_pole _ _ he.symm

private theorem abs_hh_le_two {a : ℤ} (h1 : -NN ≤ a) (h2 : a ≤ NN) : |hh * (a : ℝ)| ≤ 2 := by
  have hp := prot_hh_pos
  have hNN := hh_NN
  have r1 : -(NN : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
  have r2 : (a : ℝ) ≤ (NN : ℝ) := by exact_mod_cast h2
  rw [abs_le]; constructor <;> nlinarith

private theorem not_apex_lat_interior {i j : ℤ}
    (hi1 : -NN < i) (hi2 : i < NN) (hj1 : -NN < j) (hj2 : j < NN) :
    ∀ T ∈ apexFaces ∪ polarFaces, latPt i j ∉ T := by
  intro T hT hp
  have ha := prot_latPt_ne_apexes (i := i) (j := j) (abs_hh_le_two (by omega) (by omega))
    (abs_hh_le_two (by omega) (by omega))
  rcases prot_mem_apex_polar hT hp with h | h | h | h | h | ⟨i', j', hb, h⟩
  · exact prot_latPt_ne_pole i j h
  · exact ha.1 h
  · exact ha.2.1 h
  · exact ha.2.2.1 h
  · exact ha.2.2.2 h
  · obtain ⟨rfl, rfl⟩ := prot_latPt_inj h
    omega

private theorem polar_not_two_latPt {i₁ j₁ i₂ j₂ : ℤ}
    (hi₁1 : -NN ≤ i₁) (hi₁2 : i₁ ≤ NN) (hj₁1 : -NN ≤ j₁) (hj₁2 : j₁ ≤ NN)
    (hi₂1 : -NN ≤ i₂) (hi₂2 : i₂ ≤ NN) (hj₂1 : -NN ≤ j₂) (hj₂2 : j₂ ≤ NN)
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    ∀ T ∈ polarFaces, ¬ (({latPt i₁ j₁, latPt i₂ j₂} : Finset E3) ⊆ T) := by
  intro T hT hsub
  have hp1 : latPt i₁ j₁ ∈ T := hsub (by simp)
  have hp2 : latPt i₂ j₂ ∈ T := hsub (by simp)
  have ha1 := prot_latPt_ne_apexes (i := i₁) (j := j₁) (abs_hh_le_two hi₁1 hi₁2) (abs_hh_le_two hj₁1 hj₁2)
  have ha2 := prot_latPt_ne_apexes (i := i₂) (j := j₂) (abs_hh_le_two hi₂1 hi₂2) (abs_hh_le_two hj₂1 hj₂2)
  have np1 := prot_latPt_ne_pole i₁ j₁
  have np2 := prot_latPt_ne_pole i₂ j₂
  obtain ⟨m, rfl⟩ := polarFaces_mem.1 hT
  have heq : latPt i₁ j₁ = latPt i₂ j₂ := by
    fin_cases m <;>
      simp only [polarFace, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2 <;>
      rcases hp1 with h1 | h1 | h1 <;> rcases hp2 with h2 | h2 | h2 <;>
      first
        | exact h1.trans h2.symm
        | exact absurd h1 np1 | exact absurd h2 np2
        | exact absurd h1 ha1.1 | exact absurd h1 ha1.2.1 | exact absurd h1 ha1.2.2.1 | exact absurd h1 ha1.2.2.2
        | exact absurd h2 ha2.1 | exact absurd h2 ha2.2.1 | exact absurd h2 ha2.2.2.1 | exact absurd h2 ha2.2.2.2
  have := prot_latPt_inj heq
  exact hne (Prod.ext this.1 this.2)

private theorem filter_card_le_two_boundary {P' Q : E3} (hPQ : P' ≠ Q)
    (hcP : prot_Coarse P') (hcQ : prot_Coarse Q)
    (hpolar : ∀ T ∈ polarFaces, ¬ (({P', Q} : Finset E3) ⊆ T))
    (y₁ : CellIdx)
    (hcell1 : ∀ z ∈ cellIdx, ∀ r r', r < 3 → r' < 3 →
      cellPoint z r = P' → cellPoint z r' = Q → z = y₁)
    (Tap : Finset E3)
    (hapex1 : ∀ T ∈ apexFaces, ({P', Q} : Finset E3) ⊆ T → T = Tap) :
    (axFaces.filter fun T => ({P', Q} : Finset E3) ⊆ T).card ≤ 2 := by
  classical
  have hsub_u : (axFaces.filter fun T => ({P', Q} : Finset E3) ⊆ T) ⊆
      (cellFacesAll.filter fun T => ({P', Q} : Finset E3) ⊆ T) ∪
      (apexFaces.filter fun T => ({P', Q} : Finset E3) ⊆ T) := by
    intro T hT
    rw [Finset.mem_filter] at hT
    obtain ⟨hTF, heT⟩ := hT
    unfold axFaces at hTF
    rcases Finset.mem_union.1 hTF with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h, heT⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h, heT⟩)
    · exact absurd heT (hpolar T h)
  have hc_cell : (cellFacesAll.filter fun T => ({P', Q} : Finset E3) ⊆ T).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro T₁ h₁ T₂ h₂
    rw [Finset.mem_filter] at h₁ h₂
    obtain ⟨z₁, hz₁, f₁, hf₁, rfl⟩ := prot_mem_cellFacesAll.1 h₁.1
    obtain ⟨z₂, hz₂, f₂, hf₂, rfl⟩ := prot_mem_cellFacesAll.1 h₂.1
    obtain ⟨r₁, hr₁, hrf₁, hP₁⟩ := prot_row_of_coarse hz₁ hf₁ (h₁.2 (by simp)) hcP
    obtain ⟨r₁', hr₁', hrf₁', hQ₁⟩ := prot_row_of_coarse hz₁ hf₁ (h₁.2 (by simp)) hcQ
    obtain ⟨r₂, hr₂, hrf₂, hP₂⟩ := prot_row_of_coarse hz₂ hf₂ (h₂.2 (by simp)) hcP
    obtain ⟨r₂', hr₂', hrf₂', hQ₂⟩ := prot_row_of_coarse hz₂ hf₂ (h₂.2 (by simp)) hcQ
    have ez₁ : z₁ = y₁ := hcell1 z₁ hz₁ r₁ r₁' hr₁ hr₁' hP₁ hQ₁
    have ez₂ : z₂ = y₁ := hcell1 z₂ hz₂ r₂ r₂' hr₂ hr₂' hP₂ hQ₂
    subst ez₁ ez₂
    have er1 : r₁ = r₂ := prot_corner_rows_eq hr₁ hr₂ (hP₁.trans hP₂.symm)
    have er2 : r₁' = r₂' := prot_corner_rows_eq hr₁' hr₂' (hQ₁.trans hQ₂.symm)
    subst er1 er2
    have hne : r₁ ≠ r₁' := fun h => hPQ (by rw [← hP₁, ← hQ₁, h])
    rw [prot_templateFaces_corner_pair hr₁ hr₁' hne hf₁ hf₂ hrf₁ hrf₁' hrf₂ hrf₂']
  have hc_apex : (apexFaces.filter fun T => ({P', Q} : Finset E3) ⊆ T).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro T₁ h₁ T₂ h₂
    rw [Finset.mem_filter] at h₁ h₂
    exact (hapex1 T₁ h₁.1 h₁.2).trans (hapex1 T₂ h₂.1 h₂.2).symm
  calc (axFaces.filter fun T => ({P', Q} : Finset E3) ⊆ T).card
      ≤ ((cellFacesAll.filter fun T => ({P', Q} : Finset E3) ⊆ T) ∪
          (apexFaces.filter fun T => ({P', Q} : Finset E3) ⊆ T)).card := Finset.card_le_card hsub_u
    _ ≤ (cellFacesAll.filter fun T => ({P', Q} : Finset E3) ⊆ T).card +
          (apexFaces.filter fun T => ({P', Q} : Finset E3) ⊆ T).card := Finset.card_union_le _ _
    _ ≤ 2 := by omega

private theorem mem_fan_latPt {a : E3} {i₁ j₁ i₂ j₂ c₁ d₁ c₂ d₂ : ℤ}
    (ha1 : latPt i₁ j₁ ≠ a) (ha2 : latPt i₂ j₂ ≠ a)
    (h1 : latPt i₁ j₁ ∈ ({a, latPt c₁ d₁, latPt c₂ d₂} : Finset E3))
    (h2 : latPt i₂ j₂ ∈ ({a, latPt c₁ d₁, latPt c₂ d₂} : Finset E3)) :
    ((i₁ = c₁ ∧ j₁ = d₁) ∨ (i₁ = c₂ ∧ j₁ = d₂)) ∧
    ((i₂ = c₁ ∧ j₂ = d₁) ∨ (i₂ = c₂ ∧ j₂ = d₂)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  constructor
  · rcases h1 with h | h | h
    · exact absurd h ha1
    · exact Or.inl (prot_latPt_inj h)
    · exact Or.inr (prot_latPt_inj h)
  · rcases h2 with h | h | h
    · exact absurd h ha2
    · exact Or.inl (prot_latPt_inj h)
    · exact Or.inr (prot_latPt_inj h)

theorem param_macroEdges_card_le_two :
    ∀ e ∈ paramMacroEdges, (axFaces.filter fun T => e ⊆ T).card ≤ 2 := by
  classical
  have hNN_ge : (2 : ℤ) ^ 91 ≤ NN := NN_ge_pow91
  have hcl := prot_coarse_lat privFacts
  have ne_cl : ∀ a b c d, cenPt a b ≠ latPt c d := fun a b c d h => prot_latPt_ne_cenPt c d a b h.symm
  have ne_ll : ∀ a b c d : ℤ, (a ≠ c ∨ b ≠ d) → latPt a b ≠ latPt c d := by
    intro a b c d h e; have := prot_latPt_inj e; rcases h with h | h; exact h this.1; exact h this.2
  intro e he
  unfold paramMacroEdges at he
  rcases Finset.mem_union.1 he with he | he
  · rcases Finset.mem_union.1 he with he | he
    · obtain ⟨⟨⟨a, b⟩, m⟩, hm, rfl⟩ := Finset.mem_image.1 he
      rw [Finset.mem_product, Finset.mem_range] at hm
      have hm4 : m < 4 := hm.2
      have hab0 : ((a, b), 0) ∈ cellIdx := by
        unfold cellIdx; exact Finset.mem_product.2 ⟨hm.1, Finset.mem_range.2 (by omega)⟩
      have hcc := prot_coarse_cen privFacts hab0
      interval_cases m <;> simp only [sqCorner]
      · exact prot_filter_card_le_two (ne_cl _ _ _ _) hcc (hcl _ _) (param_not_apex_cen _ _) _ _
          (param_cells_cen_lat (m₁ := 0) (m₂ := 3) (by intro k hk h; interval_cases k <;> simp [sqCorner] at h ⊢))
      · exact prot_filter_card_le_two (ne_cl _ _ _ _) hcc (hcl _ _) (param_not_apex_cen _ _) _ _
          (param_cells_cen_lat (m₁ := 1) (m₂ := 0) (by intro k hk h; interval_cases k <;> simp [sqCorner] at h ⊢))
      · exact prot_filter_card_le_two (ne_cl _ _ _ _) hcc (hcl _ _) (param_not_apex_cen _ _) _ _
          (param_cells_cen_lat (m₁ := 2) (m₂ := 1) (by intro k hk h; interval_cases k <;> simp [sqCorner] at h ⊢))
      · exact prot_filter_card_le_two (ne_cl _ _ _ _) hcc (hcl _ _) (param_not_apex_cen _ _) _ _
          (param_cells_cen_lat (m₁ := 3) (m₂ := 2) (by intro k hk h; interval_cases k <;> simp [sqCorner] at h ⊢))
    · obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 he
      rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hij
      obtain ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩ := hij
      have hcell_h : ∀ z ∈ cellIdx, ∀ r r', r < 3 → r' < 3 →
          cellPoint z r = latPt i j → cellPoint z r' = latPt (i + 1) j →
          z = ((i, j), 0) ∨ z = ((i, j - 1), 2) :=
        param_cells_lat_lat (by intro a b k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega)
          (by simp only [ne_eq, Prod.mk.injEq]; omega)
      by_cases hjN : j = NN
      · subst hjN
        have ha1 := prot_latPt_ne_apexes (i := i) (j := NN)
          (abs_hh_le_two hi1 (by omega)) (abs_hh_le_two (by omega) le_rfl)
        have ha2 := prot_latPt_ne_apexes (i := i + 1) (j := NN)
          (abs_hh_le_two (by omega) (by omega)) (abs_hh_le_two (by omega) le_rfl)
        refine filter_card_le_two_boundary (ne_ll _ _ _ _ (Or.inl (by omega))) (hcl _ _) (hcl _ _)
          (polar_not_two_latPt hi1 (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) le_rfl
            (by simp))
          ((i, NN - 1), 2) ?_ ({apexN, latPt i NN, latPt (i + 1) NN} : Finset E3) ?_
        · intro z hz r r' hr hr' hP hQ
          rcases hcell_h z hz r r' hr hr' hP hQ with rfl | rfl
          · have := (param_mem_cellIdx.1 hz).2.1.2; dsimp only at this; omega
          · rfl
        · intro T hT hsub
          have hp1 : latPt i NN ∈ T := hsub (by simp)
          have hp2 : latPt (i + 1) NN ∈ T := hsub (by simp)
          unfold apexFaces at hT
          simp only [Finset.mem_union, Finset.mem_image] at hT
          rcases hT with ((⟨m, _, rfl⟩ | ⟨m, _, rfl⟩) | ⟨m, _, rfl⟩) | ⟨m, _, rfl⟩
          · have := mem_fan_latPt ha1.1 ha2.1 hp1 hp2; omega
          · have := mem_fan_latPt ha1.2.1 ha2.2.1 hp1 hp2
            have hm : m = i := by omega
            subst hm; rfl
          · have := mem_fan_latPt ha1.2.2.1 ha2.2.2.1 hp1 hp2; omega
          · have := mem_fan_latPt ha1.2.2.2 ha2.2.2.2 hp1 hp2; omega
      · by_cases hjmN : j = -NN
        · subst hjmN
          have ha1 := prot_latPt_ne_apexes (i := i) (j := -NN)
            (abs_hh_le_two hi1 (by omega)) (abs_hh_le_two le_rfl (by omega))
          have ha2 := prot_latPt_ne_apexes (i := i + 1) (j := -NN)
            (abs_hh_le_two (by omega) (by omega)) (abs_hh_le_two le_rfl (by omega))
          refine filter_card_le_two_boundary (ne_ll _ _ _ _ (Or.inl (by omega))) (hcl _ _) (hcl _ _)
            (polar_not_two_latPt hi1 (by omega) le_rfl (by omega) (by omega) (by omega) le_rfl (by omega)
              (by simp))
            ((i, -NN), 0) ?_ ({apexS, latPt i (-NN), latPt (i + 1) (-NN)} : Finset E3) ?_
          · intro z hz r r' hr hr' hP hQ
            rcases hcell_h z hz r r' hr hr' hP hQ with rfl | rfl
            · rfl
            · have := (param_mem_cellIdx.1 hz).2.1.1; dsimp only at this; omega
          · intro T hT hsub
            have hp1 : latPt i (-NN) ∈ T := hsub (by simp)
            have hp2 : latPt (i + 1) (-NN) ∈ T := hsub (by simp)
            unfold apexFaces at hT
            simp only [Finset.mem_union, Finset.mem_image] at hT
            rcases hT with ((⟨m, _, rfl⟩ | ⟨m, _, rfl⟩) | ⟨m, _, rfl⟩) | ⟨m, _, rfl⟩
            · have := mem_fan_latPt ha1.1 ha2.1 hp1 hp2; omega
            · have := mem_fan_latPt ha1.2.1 ha2.2.1 hp1 hp2; omega
            · have := mem_fan_latPt ha1.2.2.1 ha2.2.2.1 hp1 hp2; omega
            · have := mem_fan_latPt ha1.2.2.2 ha2.2.2.2 hp1 hp2
              have hm : m = i := by omega
              subst hm; rfl
        · have hj_lt : -NN < j ∧ j < NN := ⟨by omega, by omega⟩
          by_cases himN : i = -NN
          · have hi1_int : -NN < i + 1 ∧ i + 1 < NN := by omega
            rw [Finset.pair_comm]
            refine prot_filter_card_le_two (ne_ll _ _ _ _ (Or.inl (by omega))) (hcl _ _) (hcl _ _)
              (not_apex_lat_interior hi1_int.1 hi1_int.2 hj_lt.1 hj_lt.2) ((i, j), 0) ((i, j - 1), 2) ?_
            intro z hz r r' hr hr' hP hQ
            exact hcell_h z hz r' r hr' hr hQ hP
          · have hi_int : -NN < i ∧ i < NN := ⟨by omega, hi2⟩
            exact prot_filter_card_le_two (ne_ll _ _ _ _ (Or.inl (by omega))) (hcl _ _) (hcl _ _)
              (not_apex_lat_interior hi_int.1 hi_int.2 hj_lt.1 hj_lt.2) ((i, j), 0) ((i, j - 1), 2) hcell_h
  · obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 he
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico] at hij
    obtain ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩ := hij
    have hcell_v : ∀ z ∈ cellIdx, ∀ r r', r < 3 → r' < 3 →
        cellPoint z r = latPt i j → cellPoint z r' = latPt i (j + 1) →
        z = ((i - 1, j), 1) ∨ z = ((i, j), 3) :=
      param_cells_lat_lat (by intro a b k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega)
        (by simp only [ne_eq, Prod.mk.injEq]; omega)
    by_cases hiN : i = NN
    · subst hiN
      have ha1 := prot_latPt_ne_apexes (i := NN) (j := j)
        (abs_hh_le_two (by omega) le_rfl) (abs_hh_le_two hj1 (by omega))
      have ha2 := prot_latPt_ne_apexes (i := NN) (j := j + 1)
        (abs_hh_le_two (by omega) le_rfl) (abs_hh_le_two (by omega) (by omega))
      refine filter_card_le_two_boundary (ne_ll _ _ _ _ (Or.inr (by omega))) (hcl _ _) (hcl _ _)
        (polar_not_two_latPt (by omega) le_rfl hj1 (by omega) (by omega) le_rfl (by omega) (by omega)
          (by simp))
        ((NN - 1, j), 1) ?_ ({apexE, latPt NN j, latPt NN (j + 1)} : Finset E3) ?_
      · intro z hz r r' hr hr' hP hQ
        rcases hcell_v z hz r r' hr hr' hP hQ with rfl | rfl
        · rfl
        · have := (param_mem_cellIdx.1 hz).1.2; dsimp only at this; omega
      · intro T hT hsub
        have hp1 : latPt NN j ∈ T := hsub (by simp)
        have hp2 : latPt NN (j + 1) ∈ T := hsub (by simp)
        unfold apexFaces at hT
        simp only [Finset.mem_union, Finset.mem_image] at hT
        rcases hT with ((⟨m, _, rfl⟩ | ⟨m, _, rfl⟩) | ⟨m, _, rfl⟩) | ⟨m, _, rfl⟩
        · have := mem_fan_latPt ha1.1 ha2.1 hp1 hp2
          have hm : m = j := by omega
          subst hm; rfl
        · have := mem_fan_latPt ha1.2.1 ha2.2.1 hp1 hp2; omega
        · have := mem_fan_latPt ha1.2.2.1 ha2.2.2.1 hp1 hp2; omega
        · have := mem_fan_latPt ha1.2.2.2 ha2.2.2.2 hp1 hp2; omega
    · by_cases himN : i = -NN
      · subst himN
        have ha1 := prot_latPt_ne_apexes (i := -NN) (j := j)
          (abs_hh_le_two le_rfl (by omega)) (abs_hh_le_two hj1 (by omega))
        have ha2 := prot_latPt_ne_apexes (i := -NN) (j := j + 1)
          (abs_hh_le_two le_rfl (by omega)) (abs_hh_le_two (by omega) (by omega))
        refine filter_card_le_two_boundary (ne_ll _ _ _ _ (Or.inr (by omega))) (hcl _ _) (hcl _ _)
          (polar_not_two_latPt le_rfl (by omega) hj1 (by omega) le_rfl (by omega) (by omega) (by omega)
            (by simp))
          ((-NN, j), 3) ?_ ({apexW, latPt (-NN) j, latPt (-NN) (j + 1)} : Finset E3) ?_
        · intro z hz r r' hr hr' hP hQ
          rcases hcell_v z hz r r' hr hr' hP hQ with rfl | rfl
          · have := (param_mem_cellIdx.1 hz).1.1; dsimp only at this; omega
          · rfl
        · intro T hT hsub
          have hp1 : latPt (-NN) j ∈ T := hsub (by simp)
          have hp2 : latPt (-NN) (j + 1) ∈ T := hsub (by simp)
          unfold apexFaces at hT
          simp only [Finset.mem_union, Finset.mem_image] at hT
          rcases hT with ((⟨m, _, rfl⟩ | ⟨m, _, rfl⟩) | ⟨m, _, rfl⟩) | ⟨m, _, rfl⟩
          · have := mem_fan_latPt ha1.1 ha2.1 hp1 hp2; omega
          · have := mem_fan_latPt ha1.2.1 ha2.2.1 hp1 hp2; omega
          · have := mem_fan_latPt ha1.2.2.1 ha2.2.2.1 hp1 hp2
            have hm : m = j := by omega
            subst hm; rfl
          · have := mem_fan_latPt ha1.2.2.2 ha2.2.2.2 hp1 hp2; omega
      · have hi_lt : -NN < i ∧ i < NN := ⟨by omega, by omega⟩
        by_cases hjmN : j = -NN
        · have hj1_int : -NN < j + 1 ∧ j + 1 < NN := by omega
          rw [Finset.pair_comm]
          refine prot_filter_card_le_two (ne_ll _ _ _ _ (Or.inr (by omega))) (hcl _ _) (hcl _ _)
            (not_apex_lat_interior hi_lt.1 hi_lt.2 hj1_int.1 hj1_int.2) ((i - 1, j), 1) ((i, j), 3) ?_
          intro z hz r r' hr hr' hP hQ
          exact hcell_v z hz r' r hr' hr hQ hP
        · have hj_int : -NN < j ∧ j < NN := ⟨by omega, hj2⟩
          exact prot_filter_card_le_two (ne_ll _ _ _ _ (Or.inr (by omega))) (hcl _ _) (hcl _ _)
            (not_apex_lat_interior hi_lt.1 hi_lt.2 hj_int.1 hj_int.2) ((i - 1, j), 1) ((i, j), 3) hcell_v

/-! ## Parametric lower bounds for `P_N` -/

theorem parametric_fewest_nets_add {p : ℕ} (h : HasMultiNet (faces axSolid) p) :
    2 * (2 * P.N) ^ 2 + 1 ≤ p + 2 * (2 * P.N) := by
  classical
  obtain ⟨piece, φ, hmn⟩ := h
  rw [faces_axSolid] at hmn
  have hcard : Fintype.card {x // x ∈ cellIdx} = 4 * (2 * P.N) ^ 2 := by
    rw [Fintype.card_coe, FaceCount.card_cellIdx]
  let e : Fin (4 * (2 * P.N) ^ 2) ≃ {x // x ∈ cellIdx} := (Fintype.equivFinOfCardEq hcard).symm
  let cell : Fin (4 * (2 * P.N) ^ 2) → Finset (Finset E3) := fun k => genCellFaces (cellPoint (e k).1)
  have hsub : ∀ k, cell k ⊆ axFaces := fun k => cellFaces_sub (e k).1 (e k).2
  have hnonempty : ∀ k, (cell k).Nonempty := by
    intro k
    rw [← Finset.card_pos, FaceCount.genCellFaces_card (e k).2]
    norm_num
  have hdisj : ∀ k l, k ≠ l → Disjoint (cell k) (cell l) := by
    intro k l hkl
    exact FaceCount.genCellFaces_disjoint (e k).2 (e l).2
      (fun h => hkl (e.injective (Subtype.ext h)))
  have hout : ∃ T ∈ axFaces, ∀ k, T ∉ cell k := by
    refine ⟨polarFace 0, ?_, fun k hk => param_pole_not_cell (e k).2 _ hk ?_⟩
    · unfold axFaces; exact Finset.mem_union_right _ (polarFaces_mem.2 ⟨0, rfl⟩)
    · simp [polarFace]
  have hnoNet : ∀ k, ∀ ψ, ¬ IsNet (cell k) ψ := fun k => param_cell_no_net (e k).1 (e k).2
  have hcross : ∀ k, ∀ A ∈ cell k, ∀ B ∈ axFaces, B ∉ cell k → ∀ u v, u ≠ v → u ∈ A → v ∈ A →
      u ∈ B → v ∈ B → ({u, v} : Finset E3) ∈ paramMacroEdges :=
    fun k _ hA _ hB hBk _ _ huv huA hvA huB hvB =>
      param_cross_mem_macroEdges (e k).1 (e k).2 hA hB hBk huv huA hvA huB hvB
  have hbound := multi_net_lower_bound hmn cell hsub hnonempty hdisj hout hnoNet
    paramMacroEdges hcross param_macroEdges_card_le_two
  have hE := paramMacroEdges_card_le
  omega

theorem parametric_fewest_nets_lower_bound {p : ℕ} (h : HasMultiNet (faces axSolid) p) :
    2 * (2 * P.N) ^ 2 - 2 * (2 * P.N) + 1 ≤ p := by
  have h1 := parametric_fewest_nets_add h
  have hN : 1 ≤ 2 * P.N := by have := P.hN; omega
  have hsq : 2 * (2 * P.N) ≤ 2 * (2 * P.N) ^ 2 := by nlinarith
  omega

theorem parametric_linear_in_faces {p : ℕ} (h : HasMultiNet (faces axSolid) p) :
    (faces axSolid).card ≤ 275 * p := by
  have h1 := parametric_fewest_nets_add h
  rw [faces_axSolid, axFaces_card_eq]
  have hN : 1000 ≤ 2 * P.N := by
    have : 1000 ≤ 2 ^ 91 := by norm_num
    have := P.hN
    omega
  nlinarith

end FixedParam

/-! ## Unconditional infinite-family theorems (Open Problem 22.1) -/

/-- **Explicit infinite rational convex polyhedron family `P_N` (`∀ N ≥ 2⁹¹`).** -/
theorem parametric_family_theorem (N : ℕ) (hN : 2 ^ 91 ≤ N) :
    ∃ S : Finset E3,
      S.card = 274 * (2 * N) ^ 2 + 2 * (2 * N) + 6 ∧
      (∀ v ∈ S, ∀ i, ∃ q : ℚ, v i = (q : ℝ)) ∧
      IsTriangulatedPolytope S ∧
      (faces S).card = 548 * (2 * N) ^ 2 + 4 * (2 * N) + 8 ∧
      ∀ p : ℕ, HasMultiNet (faces S) p →
        2 * (2 * N) ^ 2 - 2 * (2 * N) + 1 ≤ p ∧ (faces S).card ≤ 275 * p := by
  let _ : AllAxesParams := ⟨N, hN⟩
  refine ⟨axSolid, axSolid_card, axSolid_rational, axSolid_isTriangulatedPolytope, ?_,
    fun _ hp => ⟨parametric_fewest_nets_lower_bound hp, parametric_linear_in_faces hp⟩⟩
  rw [faces_axSolid, axFaces_card_eq]
  rfl

/-- **Asymptotic resolution of GFALOP Open Problem 22.1 (*Fewest Nets*) to `Θ(F)`.**
For arbitrarily large face thresholds `F₀`, there exists a rational strictly convex triangulated
3-polytope `S` with `F(S) ≥ F₀` whose every `p`-piece edge unfolding requires at least `F(S) / 275`
pieces (`(faces S).card ≤ 275 · p`). -/
theorem open_problem_22_1_asymptotic_linear :
    ∀ F₀ : ℕ, ∃ S : Finset E3,
      IsTriangulatedPolytope S ∧
      (∀ v ∈ S, ∀ i, ∃ q : ℚ, v i = (q : ℝ)) ∧
      F₀ ≤ (faces S).card ∧
      ∀ p : ℕ, HasMultiNet (faces S) p → (faces S).card ≤ 275 * p := by
  intro F₀
  let N : ℕ := max (2 ^ 91) F₀
  have hN : 2 ^ 91 ≤ N := le_max_left _ _
  have hF₀ : F₀ ≤ N := le_max_right _ _
  obtain ⟨S, _, hrat, hpoly, hF, hbound⟩ := parametric_family_theorem N hN
  refine ⟨S, hpoly, hrat, ?_, fun p hp => (hbound p hp).2⟩
  rw [hF]
  nlinarith

/-- **Asymptotic lower slope `1 / 274` for GFALOP Open Problem 22.1.**
For every rational ratio `a / b < 1 / 274` (`274 · a < b`) and every face threshold `F₀`,
there exists a rational strictly convex triangulated 3-polytope `S` with `F(S) ≥ F₀` such that
every `p`-piece non-overlapping edge unfolding satisfies `a · F(S) ≤ b · p`. -/
theorem open_problem_22_1_sharp_slope_274 :
    ∀ (a b : ℕ), 274 * a < b → ∀ F₀ : ℕ, ∃ S : Finset E3,
      IsTriangulatedPolytope S ∧
      (∀ v ∈ S, ∀ i, ∃ q : ℚ, v i = (q : ℝ)) ∧
      F₀ ≤ (faces S).card ∧
      ∀ p : ℕ, HasMultiNet (faces S) p → a * (faces S).card ≤ b * p := by
  intro a b hab F₀
  let N : ℕ := max (2 ^ 91) (max F₀ (b + 4 * a + 4))
  have hN : 2 ^ 91 ≤ N := le_max_left _ _
  have hF₀ : F₀ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hba : b + 4 * a + 4 ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  let _ : AllAxesParams := ⟨N, hN⟩
  have hF_eq : (faces axSolid).card = 548 * (2 * N) ^ 2 + 4 * (2 * N) + 8 := by
    rw [faces_axSolid, axFaces_card_eq]; rfl
  refine ⟨axSolid, axSolid_isTriangulatedPolytope, axSolid_rational, ?_, ?_⟩
  · rw [hF_eq]
    nlinarith
  · intro p hp
    have hadd : 2 * (2 * N) ^ 2 + 1 ≤ p + 2 * (2 * N) := parametric_fewest_nets_add hp
    rw [hF_eq]
    set M : ℕ := 2 * N
    have hM1 : 2 * b + 8 * a + 8 ≤ M := by omega
    have hgap : 274 * a + 1 ≤ b := hab
    have hbp : b * (2 * M ^ 2 + 1) ≤ b * (p + 2 * M) := Nat.mul_le_mul_left b hadd
    have hdiff : a * (548 * M ^ 2 + 4 * M + 8) + b * (2 * M) ≤ b * (2 * M ^ 2 + 1) := by
      have h1 : 274 * a * (2 * M ^ 2) + 2 * M ^ 2 ≤ b * (2 * M ^ 2) := by
        have := Nat.mul_le_mul_right (2 * M ^ 2) hgap
        linarith
      have h2 : (2 * b + 4 * a) * M + 8 * a ≤ 2 * M ^ 2 := by nlinarith
      linarith
    linarith

end Infinite
end FewestNets
