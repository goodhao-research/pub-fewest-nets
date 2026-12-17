/-
Fewest Nets
At zero gain, interior rows are strictly below every other coarse plane.
Shared corners are deliberately excluded from this strict test.
-/
import RoofLocal

noncomputable section
open Classical FlatDurer FlatDurer.AllAxes FlatDurer.AllAxes.AxC Filter Topology
namespace Short.Roof

variable {I : Type} (v : I → Fin 3 → E3)

/-- A foreign row is neither in the home cap nor a shared corner of its rim. -/
def foreign (i j : I) (t : ℕ) : Prop :=
  i ≠ j ∧ ∀ k : Fin 3, t = k.val → v j k ∉ rim v i

theorem cont_place (i : I) (t : ℕ) : Continuous (fun η : ℝ => place v η i t) := by
  simp only [place, cellPt, lin, colMap_apply]
  fun_prop

theorem cont_cof (i : I) (w : E3) : Continuous (fun η : ℝ => cof v η i w) := by
  unfold cof
  fun_prop

theorem flat (i : I) (t : ℕ) :
    inner ℝ (baseN v i) (place v 0 i t) = inner ℝ (baseN v i) (v i 0) := by
  simp only [place, cellPt, lin, colMap_apply, zero_smul, smul_zero, add_zero,
    inner_add_right, real_inner_smul_right, baseN, inner_cross_left, inner_cross_right, mul_zero]

theorem on_rim (i : I) (y : E3) (hy : y ∈ rim v i) :
    inner ℝ (baseN v i) y = inner ℝ (baseN v i) (v i 0) := by
  simp only [rim, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · rfl
  · rw [← sub_eq_zero, ← inner_sub_right]
    exact inner_cross_left _ _
  · rw [← sub_eq_zero, ← inner_sub_right]
    exact inner_cross_right _ _

theorem bary (w : E3) (b : ℝ) (j : I) (t : ℕ) :
    inner ℝ w (place v 0 j t) - b =
      (1 - tVec t 0 - tVec t 1) * (inner ℝ w (v j 0) - b) +
      tVec t 0 * (inner ℝ w (v j 1) - b) + tVec t 1 * (inner ℝ w (v j 2) - b) := by
  simp only [place, cellPt, lin, colMap_apply, zero_smul, smul_zero, add_zero,
    inner_add_right, real_inner_smul_right, inner_sub_right]
  ring

theorem cof_zero (i : I) (w : E3) : cof v 0 i w = w 2 • baseN v i := by
  simp [cof]

theorem vertical {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) : 0 < tnu f 2 := by
  rw [tnu2]
  have hn : 0 < (tNz f : ℝ) := by exact_mod_cast (tBelow_spec hf).1
  exact div_pos hn (by positivity)

variable {v} (h : Frame v)
include h

theorem flat_strict {i j : I} {t : ℕ} (ht : t < 71) (ho : foreign v i j t) :
    inner ℝ (baseN v i) (place v 0 j t) < inner ℝ (baseN v i) (v i 0) := by
  by_cases hl : t < 3
  · let k : Fin 3 := ⟨t, hl⟩
    rw [show place v 0 j t = v j k from corner v 0 j k]
    exact h.strict i j k (ho.2 k rfl)
  obtain ⟨ha, hb, hc⟩ := row_interior (not_lt.mp hl) ht
  have hx := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8) ha
  have hy := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8) hb
  have hz := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8) hc
  have hn (k : Fin 3) :
      inner ℝ (baseN v i) (v j k) - inner ℝ (baseN v i) (v i 0) ≤ 0 := by
    apply sub_nonpos.mpr
    by_cases hm : v j k ∈ rim v i
    · exact (on_rim v i _ hm).le
    · exact (h.strict i j k hm).le
  have h0 := mul_nonpos_of_nonneg_of_nonpos hz.le (hn 0)
  have h1 := mul_nonpos_of_nonneg_of_nonpos hx.le (hn 1)
  have h2 := mul_nonpos_of_nonneg_of_nonpos hy.le (hn 2)
  rw [← sub_neg, bary]
  obtain ⟨k, hk⟩ := h.distinct i j ho.1
  have hlt := sub_neg.mpr (h.strict i j k hk)
  fin_cases k
  · exact add_neg_of_neg_of_nonpos
      (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hz hlt) h1) h2
  · exact add_neg_of_neg_of_nonpos
      (add_neg_of_nonpos_of_neg h0 (mul_neg_of_pos_of_neg hx hlt)) h2
  · exact add_neg_of_nonpos_of_neg (add_nonpos h0 h1) (mul_neg_of_pos_of_neg hy hlt)

theorem eventual_offset (i : I) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    ∀ᶠ η : ℝ in 𝓝 0, 0 < inner ℝ (cof v η i (tnu f)) (place v η i f.1) := by
  have hc := (cont_cof v i (tnu f)).inner (𝕜 := ℝ) (cont_place v i f.1)
  apply ContinuousAt.eventually_lt continuousAt_const hc.continuousAt
  simp only [cof_zero, real_inner_smul_left, flat]
  exact mul_pos (vertical hf) (h.orient i)

theorem eventual_foreign (i j : I) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) (t : Fin 71) :
    ∀ᶠ η : ℝ in 𝓝 0, foreign v i j t →
      inner ℝ (cof v η i (tnu f)) (place v η j t) <
        inner ℝ (cof v η i (tnu f)) (place v η i f.1) := by
  by_cases ho : foreign v i j t
  · have hc := cont_cof v i (tnu f)
    have hc1 := hc.inner (𝕜 := ℝ) (cont_place v j t)
    have hc2 := hc.inner (𝕜 := ℝ) (cont_place v i f.1)
    have h0 : inner ℝ (cof v 0 i (tnu f)) (place v 0 j t) <
        inner ℝ (cof v 0 i (tnu f)) (place v 0 i f.1) := by
      rw [cof_zero, real_inner_smul_left, real_inner_smul_left, flat]
      exact mul_lt_mul_of_pos_left (flat_strict h t.isLt ho) (vertical hf)
    exact (hc1.continuousAt.eventually_lt hc2.continuousAt h0).mono fun _ hs _ => hs
  · exact Eventually.of_forall fun _ hh => (ho hh).elim

theorem eventual_private (i j : I) (t u : Fin 71) :
    ∀ᶠ η : ℝ in 𝓝 0, i ≠ j → 3 ≤ t.val → place v η i t ≠ place v η j u := by
  by_cases hn : i ≠ j ∧ 3 ≤ t.val
  · have ho : foreign v j i t := by
      refine ⟨Ne.symm hn.1, fun k hk => ?_⟩
      omega
    have h0 := flat_strict h t.isLt ho
    rw [← flat v j u] at h0
    have hc1 := continuous_const.inner (𝕜 := ℝ) (f := fun _ : ℝ => baseN v j) (cont_place v i t)
    have hc2 := continuous_const.inner (𝕜 := ℝ) (f := fun _ : ℝ => baseN v j) (cont_place v j u)
    refine (hc1.continuousAt.eventually_lt hc2.continuousAt h0).mono fun η hlt _ _ he => ?_
    exact hlt.ne (congrArg (inner ℝ (baseN v j)) he)
  · exact Eventually.of_forall fun _ hi ht => (hn ⟨hi, ht⟩).elim

end Short.Roof
