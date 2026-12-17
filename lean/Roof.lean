/-
Fewest Nets
One common positive rational gain for the full finite family.
No continuity assertion is made about the inverse at zero.
-/
import RoofLimit

noncomputable section
open Classical FlatDurer FlatDurer.AllAxes FlatDurer.AllAxes.AxC Filter Topology
namespace Short

variable {I : Type} [Fintype I] {v : I → Fin 3 → E3} (h : Frame v)

namespace Roof
include h

theorem global_strict {η : ℝ} (hη : 0 < η) (i : I) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces)
    (hs : ∀ j (t : Fin 71), foreign v i j t →
      inner ℝ (cof v η i (tnu f)) (place v η j t) <
        inner ℝ (cof v η i (tnu f)) (place v η i f.1))
    {y : E3} (hy : y ∈ vertices (place v η)) (hout : y ∉ genCellFaceSet (place v η i) f) :
    inner ℝ (cof v η i (tnu f)) y < inner ℝ (cof v η i (tnu f)) (place v η i f.1) := by
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
  have hlt := Finset.mem_range.mp ht
  by_cases he : i = j
  · subst j
    exact own_strict h hη i hf hlt hout
  by_cases hc : ∃ k : Fin 3, t = k.val ∧ v j k ∈ rim v i
  · obtain ⟨k, rfl, hm⟩ := hc
    rw [corner v η j k] at hout ⊢
    simp only [rim, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm | hm
    · rw [hm, ← corner v η i 0] at hout ⊢
      exact own_strict h hη i hf (by decide) hout
    · rw [hm, ← corner v η i 1] at hout ⊢
      exact own_strict h hη i hf (by decide) hout
    · rw [hm, ← corner v η i 2] at hout ⊢
      exact own_strict h hη i hf (by decide) hout
  · exact hs j ⟨t, hlt⟩ ⟨he, fun k hk hm => hc ⟨k, hk, hm⟩⟩

theorem eventual_support (i : I) {f : ℕ × ℕ × ℕ} (hf : f ∈ templateFaces) :
    ∀ᶠ η : ℝ in 𝓝 0, 0 < η →
      Supported (vertices (place v η)) (genCellFaceSet (place v η i) f) := by
  have hex : ∀ᶠ η : ℝ in 𝓝 0, ∀ j (t : Fin 71), foreign v i j t →
      inner ℝ (cof v η i (tnu f)) (place v η j t) <
        inner ℝ (cof v η i (tnu f)) (place v η i f.1) :=
    eventually_all.mpr fun j => eventually_all.mpr (eventual_foreign h i j hf)
  refine ((eventual_offset h i hf).and hex).mono fun η he hη => ?_
  obtain ⟨hoff, hstrict⟩ := he
  refine ⟨(inner ℝ (cof v η i (tnu f)) (place v η i f.1))⁻¹ • cof v η i (tnu f), ?_, ?_⟩
  · intro y hy
    rw [real_inner_smul_left, on_face v η i f y hy, inv_mul_cancel₀ hoff.ne']
  · intro y hy hout
    rw [real_inner_smul_left, inv_mul_lt_iff₀ hoff, mul_one]
    exact global_strict h hη i hf hstrict hy hout

/-- The only nonconstructive size choice is density of rationals inside a
    simultaneous neighbourhood, after fixing the entire finite input frame. -/
theorem gain : ∃ r : ℚ, 0 < (r : ℝ) ∧ Decor v (place v r) := by
  have hgood : ∀ᶠ η : ℝ in 𝓝 0, ∀ i, 0 < η → GoodCellMap (lin v η i) εA τA :=
    eventually_all.mpr (eventual_good h)
  have hprivate : ∀ᶠ η : ℝ in 𝓝 0, ∀ i j (t u : Fin 71),
      i ≠ j → 3 ≤ t.val → place v η i t ≠ place v η j u :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun t => eventually_all.mpr (eventual_private h i j t)
  have hsupport : ∀ᶠ η : ℝ in 𝓝 0, ∀ i f, f ∈ templateFaces → 0 < η →
      Supported (vertices (place v η)) (genCellFaceSet (place v η i) f) := by
    apply eventually_all.mpr
    intro i
    apply (eventually_all_finite templateFaces.finite_toSet).mpr
    exact fun _ hf => eventual_support h i hf
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp (hgood.and (hprivate.and hsupport))
  obtain ⟨r, hr, hrε⟩ := exists_rat_btwn hε
  have hdist : dist (r : ℝ) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr]
    exact hrε
  obtain ⟨hg, hp, hs⟩ := hnear hdist
  refine ⟨r, hr, ?_⟩
  exact {
    rat := fun i t _ => rational h r i t
    corners := corner v r
    inj := injective h hr
    privatePt := fun i j hij t ht ht' u hu => hp i j ⟨t, ht'⟩ ⟨u, hu⟩ hij ht
    good := fun i => ⟨v i 0, lin v r i, rfl, hg i hr⟩
    support := fun i f hf => hs i f hf hr
  }

end Roof

include h in
theorem decorate : ∃ q : I → ℕ → E3, Decor v q := by
  obtain ⟨r, _, hr⟩ := Roof.gain h
  exact ⟨Roof.place v r, hr⟩

end Short
