/-
Fewest Nets
Countercheck to the tempting interchange of the two small-parameter choices.
The radial parameter h tends to zero with eta held fixed, already at m=2.
This module is NOT an input to Short.decorate.
-/
import Grid
import Roof

noncomputable section
open Classical FlatDurer FlatDurer.AllAxes FlatDurer.AllAxes.AxC Filter Topology
namespace Short.RoofControl
open Grid

def family (h : ℝ) (i : Idx 2) := vtx (tile i) h
def home : Idx 2 := (0,0,0)
def other : Idx 2 := (0,0,1)
def a (h : ℝ) := edge (tile home) 1 h
def b (h : ℝ) := edge (tile home) 2 h
def dx (h : ℝ) := family h other 0 - family h home 0
def arm (η h : ℝ) := tVec 8 0 • a h + tVec 8 1 • b h +
  tVec 8 2 • (η • crossE (a h) (b h))
def gap (η h : ℝ) (x : E3) := inner ℝ (crossE (a h) (arm η h)) x

lemma face : (0,1,8) ∈ templateFaces := by decide +kernel

lemma row_pos : 0 < tVec 8 2 := by
  rw [tVec2]
  have h : 0 < (templateRow 8).2.2 := by decide +kernel
  have hp : (0 : ℝ) < ((templateRow 8).2.2 : ℝ) := by exact_mod_cast h
  exact div_pos hp (by positivity)

lemma at_zero :
    a 0 = !₂[1,1,-2*t] ∧ b 0 = !₂[1,-1,-2*t] ∧ dx 0 = !₂[0,2,0] := by
  have h0 : corner (tile home) 0 = ⟨0,1,0,1⟩ := by decide +kernel
  have h1 : corner (tile home) 1 = ⟨0,0,1,1⟩ := by decide +kernel
  have h2 : corner (tile home) 2 = ⟨0,0,0,2⟩ := by decide +kernel
  have hx : corner (tile other) 0 = ⟨0,1,1,0⟩ := by decide +kernel
  refine ⟨?_,?_,?_⟩ <;> ext i <;> fin_cases i <;>
    simp [a,b,dx,edge,family,vtx,h0,h1,h2,hx,lifted,den,raw] <;> ring

lemma gaps_at_zero (η : ℝ) :
    gap η 0 (dx 0) = (4+16*t^2)*η*tVec 8 2 ∧
    gap η 0 (b 0) = -((4+16*t^2)*η*tVec 8 2) := by
  obtain ⟨ha,hb,hx⟩ := at_zero
  constructor <;> simp [gap,arm,ha,hb,hx,inner3,crossE] <;> ring

lemma det_cont {u v w : ℝ → E3} (hu : ContinuousAt u 0) (hv : ContinuousAt v 0)
    (hw : ContinuousAt w 0) :
    ContinuousAt (fun h => inner ℝ (crossE (u h) (v h)) (w h)) 0 := by
  have proj {z : ℝ → E3} (hz : ContinuousAt z 0) (i : Fin 3) :
      ContinuousAt (fun h => z h i) 0 := (PiLp.continuous_apply _ _ i).continuousAt.comp hz
  simp only [inner3,cross0,cross1,cross2]
  exact ((((proj hu 1).mul (proj hv 2)).sub ((proj hu 2).mul (proj hv 1))).mul (proj hw 0) |>.add
    ((((proj hu 2).mul (proj hv 0)).sub ((proj hu 0).mul (proj hv 2))).mul (proj hw 1))).add
      ((((proj hu 0).mul (proj hv 1)).sub ((proj hu 1).mul (proj hv 0))).mul (proj hw 2))

lemma gap_cont (η : ℝ) {x : ℝ → E3} (hx : ContinuousAt x 0) :
    ContinuousAt (fun h => gap η h (x h)) 0 := by
  have ha : ContinuousAt a 0 := edge_cont _ _
  have hb : ContinuousAt b 0 := edge_cont _ _
  have ident : (fun h => gap η h (x h)) = (fun h =>
      tVec 8 1 * inner ℝ (crossE (a h) (b h)) (x h) +
      tVec 8 2 * η * (inner ℝ (a h) (b h) * inner ℝ (a h) (x h) -
        inner ℝ (a h) (a h) * inner ℝ (b h) (x h))) := by
    funext h
    simp only [gap,arm,inner3,cross0,cross1,cross2,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [ident]
  exact (continuousAt_const.mul (det_cont ha hb hx)).add (continuousAt_const.mul
    (((ha.inner hb).mul (ha.inner hx)).sub ((ha.inner ha).mul (hb.inner hx))))

lemma both_sides {η : ℝ} (hη : 0 < η) :
    ∀ᶠ h : ℝ in 𝓝 0, 0 < gap η h (dx h) ∧ gap η h (b h) < 0 := by
  have hp : 0 < (4+16*t^2)*η*tVec 8 2 := mul_pos (mul_pos (by positivity) hη) row_pos
  have hx : ContinuousAt dx 0 := (lift_cont _).sub (lift_cont _)
  have hb : ContinuousAt b 0 := edge_cont _ _
  exact (continuousAt_const.eventually_lt (gap_cont η hx) (by
    simpa only [(gaps_at_zero η).1] using hp)).and
      ((gap_cont η hb).eventually_lt continuousAt_const (by
        simp only [(gaps_at_zero η).2,neg_lt_zero]; exact hp))

lemma no_support (η h : ℝ) (hx : 0 < gap η h (dx h)) (hb : gap η h (b h) < 0) :
    ¬Supported (vertices (Roof.place (family h) η))
      (genCellFaceSet (Roof.place (family h) η home) (0,1,8)) := by
  let q := Roof.place (family h) η
  let T := genCellFaceSet (q home) (0,1,8)
  let n := crossE (a h) (arm η h)
  have hO : q home 0 = family h home 0 := Roof.corner _ _ home 0
  have hA : q home 1 - q home 0 = a h := by
    rw [hO, show q home 1 = family h home 1 from Roof.corner _ _ home 1]
    rfl
  have hB : q home 2 - q home 0 = b h := by
    rw [hO, show q home 2 = family h home 2 from Roof.corner _ _ home 2]
    rfl
  have hX : q other 0 - q home 0 = dx h := by
    rw [hO, show q other 0 = family h other 0 from Roof.corner _ _ other 0]
    rfl
  have hW : q home 8 - q home 0 = arm η h := by
    rw [hO]
    change family h home 0 + _ - _ = _
    rw [add_sub_cancel_left]
    rfl
  have var_on (y : E3) (hy : y ∈ T) : inner ℝ n (y - q home 0) = 0 := by
    simp only [T,genCellFaceSet,Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · simp
    · rw [hA]; exact inner_cross_left _ _
    · rw [hW]; exact inner_cross_right _ _
  have mem (i : Idx 2) (k : ℕ) (hk : k < 71) : q i k ∈ vertices q :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk,rfl⟩⟩
  rintro ⟨w,hon,hoff⟩
  have ho : inner ℝ w (q home 0) = 1 := hon _ (by simp [q,genCellFaceSet])
  have ha : inner ℝ w (a h) = 0 := by
    rw [← hA,inner_sub_right,ho,hon _ (by simp [q,genCellFaceSet]),sub_self]
  have hw : inner ℝ w (arm η h) = 0 := by
    rw [← hW,inner_sub_right,ho,hon _ (by simp [q,genCellFaceSet]),sub_self]
  have hneg (y : E3) (hy : y ∈ vertices q) (hne : inner ℝ n (y - q home 0) ≠ 0) :
      inner ℝ w (y - q home 0) < 0 := by
    rw [inner_sub_right, ho, sub_neg]
    exact hoff y hy (fun ht => hne (var_on y ht))
  have hx' : inner ℝ w (dx h) < 0 := by
    rw [← hX]
    exact hneg _ (mem other 0 (by decide)) (by rw [hX]; exact hx.ne')
  have hb' : inner ℝ w (b h) < 0 := by
    rw [← hB]
    exact hneg _ (mem home 2 (by decide)) (by rw [hB]; exact hb.ne)
  have heq := prop_normal w (a h) (arm η h) (dx h) (b h) ha hw
  exact (mul_pos_of_neg_of_neg hx' hb).not_ge (heq.trans_lt (mul_neg_of_neg_of_pos hb' hx)).le


lemma frame_of {r : ℚ} (hr : 0 < (r : ℝ)) (hok : ∀ i : Idx 2, LocalOK (tile i) r) :
    Frame (family r) := by
  have same (i j : Idx 2) (k : Fin 3) :
      family r j k ∈ rim (family r) i ↔ ∃ l, corner (tile j) k = corner (tile i) l := by
    rw [mem_iff]
    constructor
    · rintro ⟨l,hl⟩
      by_contra! hn
      have he := support_lt (by decide : 0 < 2) (valid_tile i) hr (hok i).1
        (weight_corner (valid_tile j) k) hn
      change inner ℝ _ (family r j k) < _ at he
      rw [hl] at he
      exact he.ne (support_eq (valid_tile i) hr l)
    · rintro ⟨l,hl⟩
      exact ⟨l,congrArg (lifted (r : ℝ)) hl⟩
  refine ⟨fun i k => lifted_rat r _,fun i => positive_det (by decide : 0 < 2) (valid_tile i) hr,
    ?_,?_,?_,?_⟩
  · intro i j k hn
    exact plane_strict (by decide : 0 < 2) (valid_tile i) hr (hok i).1
      (weight_corner (valid_tile j) k) (fun l he => hn ((same i j k).mpr ⟨l,he⟩))
  · intro i
    obtain ⟨_,hu,hv,huv⟩ := hok i
    refine ⟨Real.sqrt 2, by positivity, ?_⟩
    dsimp only
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact ⟨hu.le,hv.le,huv.le⟩
  · intro i j hn
    by_contra! hsub
    exact hn (tile_inj (unique_tri (valid_tile i) (valid_tile j)
      (fun k => (same i j k).mp (hsub k))))
  · intro i x hx y hy hne
    obtain ⟨k,rfl⟩ := (mem_iff _ _ _).mp hx
    obtain ⟨l,rfl⟩ := (mem_iff _ _ _).mp hy
    obtain ⟨u,hu,hui,hk,hl⟩ := neighbour (valid_tile i) k l (by rintro rfl; exact hne rfl)
    obtain ⟨j,rfl⟩ := tile_onto hu
    exact ⟨j,fun he => hui (congrArg Grid.tile he.symm),(same j i k).mpr hk,(same j i l).mpr hl⟩

lemma fits {v : Idx 2 → Fin 3 → E3} (hf : Frame v) {η : ℝ} (hη : 0 < η) (hu : η ≤ τA/4)
    (i : Idx 2) (hok : |inner ℝ (v i 1-v i 0) (v i 1-v i 0) - 2| < εA*2 ∧
      |inner ℝ (v i 2-v i 0) (v i 2-v i 0) - 2| < εA*2 ∧
      |inner ℝ (v i 1-v i 0) (v i 2-v i 0)| < εA*2) :
    GoodCellMap (Roof.lin v η i) εA τA := by
  have bound (y : E3) (hy : |inner ℝ y y - 2| < εA * 2) : ‖y‖ ≤ 2 := by
    have he : εA < 1 := by unfold εA; norm_num
    rw [real_inner_self_eq_norm_sq] at hy
    nlinarith [(abs_lt.mp hy).2]
  have hn : ‖baseN v i‖ ≤ 4 := by
    calc
      ‖baseN v i‖ ≤ ‖v i 1-v i 0‖ * ‖v i 2-v i 0‖ := norm_cross_le _ _
      _ ≤ 2 * 2 := mul_le_mul (bound _ hok.1) (bound _ hok.2.1) (norm_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have hroot : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  unfold GoodCellMap Roof.lin
  rw [prot_colMap_ee0,prot_colMap_ee1,prot_colMap_ee2]
  refine ⟨Real.sqrt 2,by positivity,?_⟩
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨hok.1.le,hok.2.1.le,hok.2.2.le,?_,?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη]
    calc
      η * ‖baseN v i‖ ≤ η*4 := mul_le_mul_of_nonneg_left hn hη.le
      _ ≤ τA := by linarith
      _ ≤ τA * Real.sqrt 2 := le_mul_of_one_le_right (by linarith) hroot
  · rw [det3,real_inner_smul_right]
    exact mul_pos hη (Roof.norm_pos hf i)

/-- The order of the two small choices is substantive. Even with every local
    GoodCellMap test met, any preassigned gain in this interval fails on
    some legal frame with an arbitrarily small positive rational radial lift. -/
theorem fixed_gain_fails {η ε : ℝ} (hη : 0 < η) (hu : η ≤ τA/4) (he : 0 < ε) :
    ∃ r : ℚ, 0 < (r : ℝ) ∧ (r : ℝ) < ε ∧ Frame (family r) ∧
      (∀ i, GoodCellMap (Roof.lin (family r) η i) εA τA) ∧
      ¬Supported (vertices (Roof.place (family r) η))
        (genCellFaceSet (Roof.place (family r) η home) (0,1,8)) := by
  have hall : ∀ᶠ h : ℝ in 𝓝 0, ∀ i : Idx 2, LocalOK (tile i) h :=
    eventually_all.mpr fun i => open_ok (valid_tile i)
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp (hall.and (both_sides hη))
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (lt_min hδ he)
  obtain ⟨hok,hx,hb⟩ := hnear (y := (r:ℝ)) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr]; exact (lt_min_iff.mp hr').1)
  have hf := frame_of hr hok
  exact ⟨r,hr,(lt_min_iff.mp hr').2,hf,fun i => fits hf hη hu i (hok i).2,no_support η r hx hb⟩

#print axioms Short.RoofControl.fixed_gain_fails

end Short.RoofControl
