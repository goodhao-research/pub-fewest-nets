/-
Fewest Nets
A rational affine cap and its cofactor identity.  The image under the cofactor
is defined even at zero gain, where the linear map itself is singular.
-/
import Base
import FlatDurer.AllAxes.Proof_ax_isFace_cells_Tmpl
import FlatDurer.AllAxes.Rational
import FlatDurer.AllAxes.Protected

noncomputable section
open Classical FlatDurer FlatDurer.AllAxes FlatDurer.AllAxes.AxC Filter Topology
namespace Short.Roof

variable {I : Type} (v : I → Fin 3 → E3)

def lin (η : ℝ) (i : I) : E3 →ₗ[ℝ] E3 :=
  colMap (v i 1 - v i 0) (v i 2 - v i 0) (η • baseN v i)

def place (η : ℝ) (i : I) : ℕ → E3 := cellPt (v i 0) (lin v η i)

def cof (η : ℝ) (i : I) (w : E3) : E3 :=
  (w 0 * η) • crossE (v i 2 - v i 0) (baseN v i) +
  (w 1 * η) • crossE (baseN v i) (v i 1 - v i 0) +
  w 2 • baseN v i

theorem pullback (η : ℝ) (i : I) (w : E3) (t u : ℕ) :
    inner ℝ (cof v η i w) (place v η i t - place v η i u) =
      (η * inner ℝ (baseN v i) (baseN v i)) * inner ℝ w (tVec t - tVec u) := by
  unfold place cellPt
  rw [add_sub_add_left_eq_sub, ← map_sub, lin, colMap_apply]
  simp only [cof, baseN, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, dual1_a1, dual2_a2,
    inner_cross_left, inner_cross_right]
  rw [inner3 w]
  ring

theorem corner (η : ℝ) (i : I) (k : Fin 3) : place v η i k.val = v i k := by
  obtain ⟨h0, h1, h2⟩ := AxC.tVec_012
  change tVec 1 = ee 0 at h1
  change tVec 2 = ee 1 at h2
  fin_cases k <;> simp [place, cellPt, lin, h0, h1, h2, prot_colMap_ee0, prot_colMap_ee1]

theorem on_face (η : ℝ) (i : I) (f : ℕ × ℕ × ℕ) (y : E3)
    (hy : y ∈ genCellFaceSet (place v η i) f) :
    inner ℝ (cof v η i (tnu f)) y = inner ℝ (cof v η i (tnu f)) (place v η i f.1) := by
  simp only [genCellFaceSet, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · rfl
  · rw [← sub_eq_zero, ← inner_sub_right, pullback, (tnu_on f).2.1, mul_zero]
  · rw [← sub_eq_zero, ← inner_sub_right, pullback, (tnu_on f).2.2, mul_zero]

variable {v} (h : Frame v)

include h

theorem norm_pos (i : I) : 0 < inner ℝ (baseN v i) (baseN v i) := by
  apply real_inner_self_pos.mpr
  intro hz
  have hp := h.orient i
  simp [hz] at hp

theorem rational (η : ℚ) (i : I) (t : ℕ) : RatPt (place v η i t) := by
  have h0 : RVec (v i 0) := h.rat i 0
  have ha : RVec (v i 1 - v i 0) := RVec.sub (h.rat i 1) h0
  have hb : RVec (v i 2 - v i 0) := RVec.sub (h.rat i 2) h0
  exact h0.add (rvec_colMap ha hb (RVec.smul (isRat_rat η) (rvec_crossE ha hb)) (rvec_tVec t))

theorem injective {η : ℝ} (hη : 0 < η) (i : I) (t : ℕ) (ht : t < 71)
    (u : ℕ) (hu : u < 71) (he : place v η i t = place v η i u) : t = u := by
  have hp := pullback v η i (tVec t - tVec u) t u
  rw [he, sub_self, inner_zero_right, eq_comm] at hp
  have hz := inner_self_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left
    (mul_pos hη (norm_pos h i)).ne')
  have htvec := sub_eq_zero.mp hz
  apply PtInj.templateRow_inj ht hu
  apply PtInj.template_eq_of
  · simpa [tVec] using
      congrArg (fun p : E3 => p 0) htvec
  · simpa [tVec] using
      congrArg (fun p : E3 => p 1) htvec
  · simpa [tVec] using
      congrArg (fun p : E3 => p 2) htvec

theorem own_strict {η : ℝ} (hη : 0 < η) (i : I) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces)
    {t : ℕ} (ht : t < 71) (hout : place v η i t ∉ genCellFaceSet (place v η i) f) :
    inner ℝ (cof v η i (tnu f)) (place v η i t) <
      inner ℝ (cof v η i (tnu f)) (place v η i f.1) := by
  rw [← sub_neg, ← inner_sub_right, pullback]
  apply mul_neg_of_pos_of_neg (mul_pos hη (norm_pos h i))
  apply tnu_below hf ht <;> intro he <;> apply hout <;> simp [he, genCellFaceSet]

theorem eventual_good (i : I) :
    ∀ᶠ η : ℝ in 𝓝 0, 0 < η → GoodCellMap (lin v η i) εA τA := by
  obtain ⟨σ, hσ, ha, hb, hc⟩ := h.gram i
  have ht : 0 < τA := by unfold τA; exact pow_pos (by norm_num) _
  have hcont : Continuous (fun η : ℝ => ‖η • baseN v i‖) :=
    (continuous_id.smul continuous_const).norm
  have hlim : ‖(0 : ℝ) • baseN v i‖ < τA * σ := by
    simpa only [zero_smul, norm_zero] using mul_pos ht hσ
  have hev := hcont.continuousAt.tendsto.eventually_lt_const hlim
  refine hev.mono fun η hs hη => ?_
  unfold GoodCellMap lin
  rw [prot_colMap_ee0, prot_colMap_ee1, prot_colMap_ee2]
  refine ⟨σ, hσ, ha, hb, hc, hs.le, ?_⟩
  rw [det3, real_inner_smul_right]
  exact mul_pos hη (norm_pos h i)

end Short.Roof
