/- Modified by Cyril Regner, Goodhao Research (2026).
   Based on Robert D. Barish, Durer-Counterexample-Lean4, revision 02aa6aaba14b1159a0e1bb9f40023bb4fba7ea71.
   Source: FlatDurer/AllAxes/Proof_ax_protected_final.lean, FlatDurer/AllAxes/ProtectedFaces.lean
   Adapted the fixed all-axis construction to count pieces at unit squeeze.
   Apache License 2.0. See upstream/LICENSE.
-/
module

public import FewestNets.MultiNet
public import FlatDurer.AllAxes.Main
public import FlatDurer.AllAxes.Proof_ax_protected_final

public section

/-!
# Fewest-Nets lower bound on Barish's `axSolid`

At `s = 1` (no squeeze), EVERY single one of the `C = 4 · 2¹⁸⁴` template cells of `axSolid`
is simultaneously a `GoodCellMap (cellL x) εA τA`, hence admits no non-overlapping single-piece
edge unfolding (`ax_cell_no_net`).

The coarse edge skeleton `axMacroEdges` covering all inter-cell and cell-to-exterior hinges
contains at most `6 · 2¹⁸⁴ + 2⁹³` edges (spokes + horizontal + vertical lattice edges), and every
edge in `axMacroEdges`—including all `4 · 2⁹²` boundary edges along `i, j = ±NN`—lies in at most
two faces of `axFaces`.

Applying `multi_net_lower_bound` yields:
* `axSolid_fewest_nets_lower_bound`: every `p`-piece multi-net of `faces axSolid` satisfies
  `2 · 2¹⁸⁴ - 2⁹³ + 1 ≤ p` (equivalently `2 · 2¹⁸⁴ + 1 ≤ p + 2⁹³`).
* `axSolid_linear_in_faces`: `(faces axSolid).card ≤ 275 * p`, i.e., `p ≥ (1 / 275) · F`.
-/

namespace FewestNets

open FlatDurer
open FlatDurer.AllAxes

/-! ## Step 1: Every cell of `axSolid` is a `GoodCellMap` and admits no net -/

theorem squeezeLin_one_comp (u : E3) (L : E3 →ₗ[ℝ] E3) :
    (squeezeLin u 1).comp L = L := by
  ext x i
  simp [squeeze_one]

/-- Every cell `x ∈ cellIdx` of `axSolid` satisfies `GoodCellMap (cellL x) εA τA` at `s = 1`. -/
theorem ax_cell_good_all (x : CellIdx) (hx : x ∈ cellIdx) :
    GoodCellMap (cellL x) εA τA := by
  rcases x with ⟨⟨a, b⟩, k⟩
  obtain ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, _⟩ := prot_mem_cellIdx.1 hx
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

/-- No cell `x ∈ cellIdx` of `axSolid` admits a non-overlapping single-piece edge unfolding. -/
theorem ax_cell_no_net (x : CellIdx) (hx : x ∈ cellIdx) (ψ : Finset E3 → E3 → E2) :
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
    (ax_cell_good_all x hx) ψ hdev par hpar hhinge' (template_witness_robust par hpar)
  exact hnov hov

/-! ## Step 2: The full coarse edge skeleton `axMacroEdges` -/

open Classical in
/-- Centre-to-corner spokes of all `2¹⁸⁴` lattice squares (`4 · 2¹⁸⁴` edges). -/
@[expose] noncomputable def axSpokeEdges : Finset (Finset E3) :=
  (squareIdx ×ˢ Finset.range 4).image fun y =>
    ({cenPt y.1.1 y.1.2,
      latPt (sqCorner y.1.1 y.1.2 y.2).1 (sqCorner y.1.1 y.1.2 y.2).2} : Finset E3)

open Classical in
/-- Horizontal lattice edges `{latPt i j, latPt (i + 1) j}` (`2⁹² · (2⁹² + 1)` edges). -/
@[expose] noncomputable def axHorizEdges : Finset (Finset E3) :=
  (Finset.Ico (-NN) NN ×ˢ Finset.Icc (-NN) NN).image fun y =>
    ({latPt y.1 y.2, latPt (y.1 + 1) y.2} : Finset E3)

open Classical in
/-- Vertical lattice edges `{latPt i j, latPt i (j + 1)}` (`(2⁹² + 1) · 2⁹²` edges). -/
@[expose] noncomputable def axVertEdges : Finset (Finset E3) :=
  (Finset.Icc (-NN) NN ×ˢ Finset.Ico (-NN) NN).image fun y =>
    ({latPt y.1 y.2, latPt y.1 (y.2 + 1)} : Finset E3)

open Classical in
/-- Complete set of coarse edges covering all cell boundaries of `axSolid`. -/
@[expose] noncomputable def axMacroEdges : Finset (Finset E3) :=
  axSpokeEdges ∪ axHorizEdges ∪ axVertEdges

theorem card_Icc_NN : (Finset.Icc (-NN) NN).card = 2 ^ 92 + 1 := by
  rw [Int.card_Icc]
  unfold NN
  norm_num

theorem axMacroEdges_card_le : axMacroEdges.card ≤ 6 * 2 ^ 184 + 2 ^ 93 := by
  classical
  have h1 : axSpokeEdges.card ≤ 4 * 2 ^ 184 := by
    calc axSpokeEdges.card ≤ (squareIdx ×ˢ Finset.range 4).card := Finset.card_image_le
      _ = 4 * 2 ^ 184 := by simpa [cellIdx] using FaceCount.card_cellIdx
  have h2 : axHorizEdges.card ≤ 2 ^ 184 + 2 ^ 92 := by
    calc axHorizEdges.card ≤ (Finset.Ico (-NN) NN ×ˢ Finset.Icc (-NN) NN).card := Finset.card_image_le
      _ = 2 ^ 92 * (2 ^ 92 + 1) := by rw [Finset.card_product, FaceCount.card_Ico_NN, card_Icc_NN]
      _ = 2 ^ 184 + 2 ^ 92 := by ring
  have h3 : axVertEdges.card ≤ 2 ^ 184 + 2 ^ 92 := by
    calc axVertEdges.card ≤ (Finset.Icc (-NN) NN ×ˢ Finset.Ico (-NN) NN).card := Finset.card_image_le
      _ = (2 ^ 92 + 1) * 2 ^ 92 := by rw [Finset.card_product, card_Icc_NN, FaceCount.card_Ico_NN]
      _ = 2 ^ 184 + 2 ^ 92 := by ring
  have hu1 : axMacroEdges.card ≤ (axSpokeEdges ∪ axHorizEdges).card + axVertEdges.card :=
    Finset.card_union_le _ _
  have hu2 : (axSpokeEdges ∪ axHorizEdges).card ≤ axSpokeEdges.card + axHorizEdges.card :=
    Finset.card_union_le _ _
  have hpow : 2 ^ 92 + 2 ^ 92 = 2 ^ 93 := by ring
  omega

/-! ## Step 3: Cross-cell shared edges lie in `axMacroEdges` -/

theorem sqCorner_mod4 (a b : ℤ) (k : ℕ) : sqCorner a b (k % 4) = sqCorner a b k := by
  simp [sqCorner]

theorem ax_cross_mem_macroEdges (x : CellIdx) (hx : x ∈ cellIdx)
    {A B : Finset E3} (hA : A ∈ genCellFaces (cellPoint x)) (hB : B ∈ axFaces)
    (hBx : B ∉ genCellFaces (cellPoint x))
    {u v : E3} (huv : u ≠ v) (huA : u ∈ A) (hvA : v ∈ A) (huB : u ∈ B) (hvB : v ∈ B) :
    ({u, v} : Finset E3) ∈ axMacroEdges := by
  classical
  obtain ⟨r, hr, rfl⟩ := prot_cross_corners privFacts hx hA hB hBx huA huB
  obtain ⟨r', hr', rfl⟩ := prot_cross_corners privFacts hx hA hB hBx hvA hvB
  have hrr' : r ≠ r' := fun h => huv (by rw [h])
  rcases x with ⟨⟨a, b⟩, k⟩
  obtain ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, hk⟩ := prot_mem_cellIdx.1 hx
  dsimp only at ha1 ha2 hb1 hb2 hk
  have hsq : (a, b) ∈ squareIdx := by
    unfold squareIdx
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
    exact ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
  have hspoke : ∀ m : ℕ,
      ({cenPt a b, latPt (sqCorner a b m).1 (sqCorner a b m).2} : Finset E3) ∈ axMacroEdges := by
    intro m
    refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    refine Finset.mem_image.2 ⟨((a, b), m % 4), Finset.mem_product.2 ⟨hsq, Finset.mem_range.2 (by omega)⟩, ?_⟩
    simp [sqCorner_mod4]
  have hhoriz : ∀ i j : ℤ, -NN ≤ i → i < NN → -NN ≤ j → j ≤ NN →
      ({latPt i j, latPt (i + 1) j} : Finset E3) ∈ axMacroEdges := by
    intro i j hi1 hi2 hj1 hj2
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    exact Finset.mem_image.2 ⟨(i, j),
      Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨hi1, hi2⟩, Finset.mem_Icc.2 ⟨hj1, hj2⟩⟩, rfl⟩
  have hvert : ∀ i j : ℤ, -NN ≤ i → i ≤ NN → -NN ≤ j → j < NN →
      ({latPt i j, latPt i (j + 1)} : Finset E3) ∈ axMacroEdges := by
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

/-! ## Step 4: Every edge in `axMacroEdges` lies in at most two faces of `axFaces` -/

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

/-- No polar face contains two distinct lattice points inside the index square `[-NN, NN]²`. -/
private theorem polar_not_two_latPt {i₁ j₁ i₂ j₂ : ℤ}
    (hi₁1 : -NN ≤ i₁) (hi₁2 : i₁ ≤ NN) (hj₁1 : -NN ≤ j₁) (hj₁2 : j₁ ≤ NN)
    (hi₂1 : -NN ≤ i₂) (hi₂2 : i₂ ≤ NN) (hj₂1 : -NN ≤ j₂) (hj₂2 : j₂ ≤ NN)
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    ∀ T ∈ polarFaces, ¬ (({latPt i₁ j₁, latPt i₂ j₂} : Finset E3) ⊆ T) := by
  intro T hT hsub
  have hp1 : latPt i₁ j₁ ∈ T := hsub (by simp)
  have hp2 : latPt i₂ j₂ ∈ T := hsub (by simp)
  have ha1 := prot_latPt_ne_apexes (abs_hh_le_two hi₁1 hi₁2) (abs_hh_le_two hj₁1 hj₁2)
  have ha2 := prot_latPt_ne_apexes (abs_hh_le_two hi₂1 hi₂2) (abs_hh_le_two hj₂1 hj₂2)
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

/-- Boundary coarse edge bound: at most 1 cell face + at most 1 apex face + 0 polar faces ≤ 2. -/
private theorem filter_card_le_two_boundary {P Q : E3} (hPQ : P ≠ Q)
    (hcP : prot_Coarse P) (hcQ : prot_Coarse Q)
    (hpolar : ∀ T ∈ polarFaces, ¬ (({P, Q} : Finset E3) ⊆ T))
    (y₁ : CellIdx)
    (hcell1 : ∀ z ∈ cellIdx, ∀ r r', r < 3 → r' < 3 →
      cellPoint z r = P → cellPoint z r' = Q → z = y₁)
    (Tap : Finset E3)
    (hapex1 : ∀ T ∈ apexFaces, ({P, Q} : Finset E3) ⊆ T → T = Tap) :
    (axFaces.filter fun T => ({P, Q} : Finset E3) ⊆ T).card ≤ 2 := by
  classical
  have hsub_u : (axFaces.filter fun T => ({P, Q} : Finset E3) ⊆ T) ⊆
      (cellFacesAll.filter fun T => ({P, Q} : Finset E3) ⊆ T) ∪
      (apexFaces.filter fun T => ({P, Q} : Finset E3) ⊆ T) := by
    intro T hT
    rw [Finset.mem_filter] at hT
    obtain ⟨hTF, heT⟩ := hT
    unfold axFaces at hTF
    rcases Finset.mem_union.1 hTF with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h, heT⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h, heT⟩)
    · exact absurd heT (hpolar T h)
  have hc_cell : (cellFacesAll.filter fun T => ({P, Q} : Finset E3) ⊆ T).card ≤ 1 := by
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
  have hc_apex : (apexFaces.filter fun T => ({P, Q} : Finset E3) ⊆ T).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro T₁ h₁ T₂ h₂
    rw [Finset.mem_filter] at h₁ h₂
    exact (hapex1 T₁ h₁.1 h₁.2).trans (hapex1 T₂ h₂.1 h₂.2).symm
  calc (axFaces.filter fun T => ({P, Q} : Finset E3) ⊆ T).card
      ≤ ((cellFacesAll.filter fun T => ({P, Q} : Finset E3) ⊆ T) ∪
          (apexFaces.filter fun T => ({P, Q} : Finset E3) ⊆ T)).card := Finset.card_le_card hsub_u
    _ ≤ (cellFacesAll.filter fun T => ({P, Q} : Finset E3) ⊆ T).card +
          (apexFaces.filter fun T => ({P, Q} : Finset E3) ⊆ T).card := Finset.card_union_le _ _
    _ ≤ 2 := by omega

/-- Helper to extract lattice-point coordinates from membership in one apex fan. -/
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

/-- Every edge in `axMacroEdges` is contained in at most two faces of `axFaces`. -/
theorem ax_macroEdges_card_le_two :
    ∀ e ∈ axMacroEdges, (axFaces.filter fun T => e ⊆ T).card ≤ 2 := by
  classical
  have hNN_pos : (0 : ℤ) < NN := PtInj.NN_pos
  have hcl := prot_coarse_lat privFacts
  have ne_cl : ∀ a b c d, cenPt a b ≠ latPt c d := fun a b c d h => prot_latPt_ne_cenPt c d a b h.symm
  have ne_ll : ∀ a b c d : ℤ, (a ≠ c ∨ b ≠ d) → latPt a b ≠ latPt c d := by
    intro a b c d h e; have := prot_latPt_inj e; rcases h with h | h; exact h this.1; exact h this.2
  intro e he
  unfold axMacroEdges at he
  rcases Finset.mem_union.1 he with he | he
  · rcases Finset.mem_union.1 he with he | he
    · -- Case 1: spoke edge `{cenPt a b, latPt (sqCorner a b m)}`
      obtain ⟨⟨⟨a, b⟩, m⟩, hm, rfl⟩ := Finset.mem_image.1 he
      rw [Finset.mem_product, Finset.mem_range] at hm
      have hm4 : m < 4 := hm.2
      have hab0 : ((a, b), 0) ∈ cellIdx := by
        unfold cellIdx; exact Finset.mem_product.2 ⟨hm.1, Finset.mem_range.2 (by omega)⟩
      have hcc := prot_coarse_cen privFacts hab0
      interval_cases m <;> simp only [sqCorner]
      · exact prot_filter_card_le_two (ne_cl _ _ _ _) hcc (hcl _ _) (prot_not_apex_cen _ _) _ _
          (prot_cells_cen_lat (m₁ := 0) (m₂ := 3) (by intro k hk h; interval_cases k <;> simp [sqCorner] at h ⊢))
      · exact prot_filter_card_le_two (ne_cl _ _ _ _) hcc (hcl _ _) (prot_not_apex_cen _ _) _ _
          (prot_cells_cen_lat (m₁ := 1) (m₂ := 0) (by intro k hk h; interval_cases k <;> simp [sqCorner] at h ⊢))
      · exact prot_filter_card_le_two (ne_cl _ _ _ _) hcc (hcl _ _) (prot_not_apex_cen _ _) _ _
          (prot_cells_cen_lat (m₁ := 2) (m₂ := 1) (by intro k hk h; interval_cases k <;> simp [sqCorner] at h ⊢))
      · exact prot_filter_card_le_two (ne_cl _ _ _ _) hcc (hcl _ _) (prot_not_apex_cen _ _) _ _
          (prot_cells_cen_lat (m₁ := 3) (m₂ := 2) (by intro k hk h; interval_cases k <;> simp [sqCorner] at h ⊢))
    · -- Case 2: horizontal lattice edge `{latPt i j, latPt (i + 1) j}`
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 he
      rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hij
      obtain ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩ := hij
      have hcell_h : ∀ z ∈ cellIdx, ∀ r r', r < 3 → r' < 3 →
          cellPoint z r = latPt i j → cellPoint z r' = latPt (i + 1) j →
          z = ((i, j), 0) ∨ z = ((i, j - 1), 2) :=
        prot_cells_lat_lat (by intro a b k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega)
          (by simp only [ne_eq, Prod.mk.injEq]; omega)
      by_cases hjN : j = NN
      · -- Top boundary `j = NN`
        subst hjN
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
          · have := (prot_mem_cellIdx.1 hz).2.1.2; dsimp only at this; omega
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
        · -- Bottom boundary `j = -NN`
          subst hjmN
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
            · have := (prot_mem_cellIdx.1 hz).2.1.1; dsimp only at this; omega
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
        · -- Interior horizontal edge `-NN < j < NN`
          have hj_lt : -NN < j ∧ j < NN := ⟨by omega, by omega⟩
          by_cases himN : i = -NN
          · -- Left endpoint on `-NN`, so `i + 1 = -NN + 1` is strictly interior; swap endpoints
            have hi1_int : -NN < i + 1 ∧ i + 1 < NN := by unfold NN at *; omega
            rw [Finset.pair_comm]
            refine prot_filter_card_le_two (ne_ll _ _ _ _ (Or.inl (by omega))) (hcl _ _) (hcl _ _)
              (not_apex_lat_interior hi1_int.1 hi1_int.2 hj_lt.1 hj_lt.2) ((i, j), 0) ((i, j - 1), 2) ?_
            intro z hz r r' hr hr' hP hQ
            exact hcell_h z hz r' r hr' hr hQ hP
          · -- `i` is strictly interior
            have hi_int : -NN < i ∧ i < NN := ⟨by omega, hi2⟩
            exact prot_filter_card_le_two (ne_ll _ _ _ _ (Or.inl (by omega))) (hcl _ _) (hcl _ _)
              (not_apex_lat_interior hi_int.1 hi_int.2 hj_lt.1 hj_lt.2) ((i, j), 0) ((i, j - 1), 2) hcell_h
  · -- Case 3: vertical lattice edge `{latPt i j, latPt i (j + 1)}`
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 he
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico] at hij
    obtain ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩ := hij
    have hcell_v : ∀ z ∈ cellIdx, ∀ r r', r < 3 → r' < 3 →
        cellPoint z r = latPt i j → cellPoint z r' = latPt i (j + 1) →
        z = ((i - 1, j), 1) ∨ z = ((i, j), 3) :=
      prot_cells_lat_lat (by intro a b k hk h; interval_cases k <;> simp [sqCorner] at h ⊢ <;> omega)
        (by simp only [ne_eq, Prod.mk.injEq]; omega)
    by_cases hiN : i = NN
    · -- Right boundary `i = NN`
      subst hiN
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
        · have := (prot_mem_cellIdx.1 hz).1.2; dsimp only at this; omega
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
      · -- Left boundary `i = -NN`
        subst himN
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
          · have := (prot_mem_cellIdx.1 hz).1.1; dsimp only at this; omega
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
      · -- Interior vertical edge `-NN < i < NN`
        have hi_lt : -NN < i ∧ i < NN := ⟨by omega, by omega⟩
        by_cases hjmN : j = -NN
        · have hj1_int : -NN < j + 1 ∧ j + 1 < NN := by unfold NN at *; omega
          rw [Finset.pair_comm]
          refine prot_filter_card_le_two (ne_ll _ _ _ _ (Or.inr (by omega))) (hcl _ _) (hcl _ _)
            (not_apex_lat_interior hi_lt.1 hi_lt.2 hj1_int.1 hj1_int.2) ((i - 1, j), 1) ((i, j), 3) ?_
          intro z hz r r' hr hr' hP hQ
          exact hcell_v z hz r' r hr' hr hQ hP
        · have hj_int : -NN < j ∧ j < NN := ⟨by omega, hj2⟩
          exact prot_filter_card_le_two (ne_ll _ _ _ _ (Or.inr (by omega))) (hcl _ _) (hcl _ _)
            (not_apex_lat_interior hi_lt.1 hi_lt.2 hj_int.1 hj_int.2) ((i - 1, j), 1) ((i, j), 3) hcell_v

/-! ## Step 5: Main theorems on `axSolid` -/

/-- **Main quantitative bound on `axSolid` (additive form, no natural subtraction).**
Every `p`-piece edge unfolding of Barish's `axSolid` satisfies `2 · 2¹⁸⁴ + 1 ≤ p + 2⁹³`. -/
theorem axSolid_fewest_nets_add {p : ℕ} (h : HasMultiNet (faces axSolid) p) :
    2 * 2 ^ 184 + 1 ≤ p + 2 ^ 93 := by
  classical
  obtain ⟨piece, φ, hmn⟩ := h
  rw [faces_axSolid] at hmn
  have hcard : Fintype.card {x // x ∈ cellIdx} = 4 * 2 ^ 184 := by
    rw [Fintype.card_coe, FaceCount.card_cellIdx]
  let e : Fin (4 * 2 ^ 184) ≃ {x // x ∈ cellIdx} := (Fintype.equivFinOfCardEq hcard).symm
  let cell : Fin (4 * 2 ^ 184) → Finset (Finset E3) := fun k => genCellFaces (cellPoint (e k).1)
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
    refine ⟨polarFace 0, ?_, fun k hk => prot_pole_not_cell privFacts (e k).2 _ hk ?_⟩
    · unfold axFaces; exact Finset.mem_union_right _ (polarFaces_mem.2 ⟨0, rfl⟩)
    · simp [polarFace]
  have hnoNet : ∀ k, ∀ ψ, ¬ IsNet (cell k) ψ := fun k => ax_cell_no_net (e k).1 (e k).2
  have hcross : ∀ k, ∀ A ∈ cell k, ∀ B ∈ axFaces, B ∉ cell k → ∀ u v, u ≠ v → u ∈ A → v ∈ A →
      u ∈ B → v ∈ B → ({u, v} : Finset E3) ∈ axMacroEdges :=
    fun k _ hA _ hB hBk _ _ huv huA hvA huB hvB =>
      ax_cross_mem_macroEdges (e k).1 (e k).2 hA hB hBk huv huA hvA huB hvB
  have hbound := multi_net_lower_bound hmn cell hsub hnonempty hdisj hout hnoNet
    axMacroEdges hcross ax_macroEdges_card_le_two
  have hE := axMacroEdges_card_le
  omega

/-- **Main quantitative bound on `axSolid` (explicit lower bound on `p`).**
Every `p`-piece edge unfolding of Barish's `axSolid` requires at least `2 · 2¹⁸⁴ - 2⁹³ + 1`
(over `4.9 × 10⁵⁵`) pieces. -/
theorem axSolid_fewest_nets_lower_bound {p : ℕ} (h : HasMultiNet (faces axSolid) p) :
    2 * 2 ^ 184 - 2 ^ 93 + 1 ≤ p := by
  have h1 := axSolid_fewest_nets_add h
  have h2 : 2 ^ 93 ≤ 2 * 2 ^ 184 := by
    calc 2 ^ 93 ≤ 2 ^ 184 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      _ ≤ 2 * 2 ^ 184 := by omega
  omega

/-- **Linear-in-faces lower bound on `axSolid` (`p ≥ F / 275`).** -/
theorem axSolid_linear_in_faces {p : ℕ} (h : HasMultiNet (faces axSolid) p) :
    (faces axSolid).card ≤ 275 * p := by
  have h1 := axSolid_fewest_nets_add h
  rw [faces_axSolid_card]
  have hpow : 277 * 2 ^ 93 ≤ 2 * 2 ^ 184 := by
    have h91 : 277 ≤ 2 ^ 92 := by norm_num
    calc 277 * 2 ^ 93 ≤ 2 ^ 92 * 2 ^ 93 := Nat.mul_le_mul_right _ h91
      _ = 2 * 2 ^ 184 := by ring
  have h94 : 2 ^ 94 = 2 * 2 ^ 93 := by ring
  omega

/-- **Self-contained existential theorem (GFALOP Open Problem 22.1 witness).**
There exists an explicit rational convex triangulated 3-polytope `S` with
`274 · 2¹⁸⁴ + 2⁹³ + 6` vertices and `548 · 2¹⁸⁴ + 2⁹⁴ + 8` triangular faces such that every
`p`-piece edge unfolding of `S` requires at least `2 · 2¹⁸⁴ - 2⁹³ + 1` pieces and satisfies
`F(S) ≤ 275 · p`. -/
theorem exists_convex_polytope_many_nets :
    ∃ S : Finset E3,
      S.card = 274 * 2 ^ 184 + 2 ^ 93 + 6 ∧
      (∀ v ∈ S, ∀ i, ∃ q : ℚ, v i = (q : ℝ)) ∧
      IsTriangulatedPolytope S ∧
      (faces S).card = 548 * 2 ^ 184 + 2 ^ 94 + 8 ∧
      ∀ p : ℕ, HasMultiNet (faces S) p →
        2 * 2 ^ 184 - 2 ^ 93 + 1 ≤ p ∧ (faces S).card ≤ 275 * p :=
  ⟨axSolid, axSolid_card, axSolid_rational, axSolid_isTriangulatedPolytope, faces_axSolid_card,
    fun _ hp => ⟨axSolid_fewest_nets_lower_bound hp, axSolid_linear_in_faces hp⟩⟩

end FewestNets
