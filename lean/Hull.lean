/- Fewest Nets
Strict supporting triangles in three dimensions. The local "at least two" incidence
condition implies both equality of the half-space and vertex descriptions, and the
"at most two" bound. No Euler formula or global manifold hypothesis is used.
-/
import Base

noncomputable section
open Classical FlatDurer FlatDurer.AllAxes

namespace Short.Hull

variable {S : Finset E3} {F : Finset (Finset E3)} {n : Finset E3 → E3}
  {T U V : Finset E3}

/-- The other face covers the edge opposite a selected vertex. -/
def Across (T : Finset E3) (z : T) (U : Finset E3) : Prop :=
  ∀ p : T, p ≠ z → (p : E3) ∈ U

theorem neighbor (hcard : ∀ T ∈ F, T.card = 3) (hc : Closed F)
    (hT : T ∈ F) (z : T) : ∃ U ∈ F, U ≠ T ∧ Across T z U := by
  have he : (T.erase (z : E3)).card = 2 := by
    rw [Finset.card_erase_of_mem z.property, hcard T hT]
  obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp he
  have hsub : ({x, y} : Finset E3) ⊆ T := hpair ▸ Finset.erase_subset _ _
  obtain ⟨U, hU, hne, hx, hy⟩ := hc T hT x (hsub (by simp)) y (hsub (by simp)) hxy
  refine ⟨U, hU, hne, ?_⟩
  intro p hp
  have hp' : (p : E3) ∈ T.erase (z : E3) :=
    Finset.mem_erase.mpr ⟨fun heq => hp (Subtype.ext heq), p.property⟩
  rw [hpair] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  exact hp'.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)

/-- Equal cardinality forces the opposite vertex to be missing. -/
theorem missing (hcard : ∀ T ∈ F, T.card = 3) (hT : T ∈ F)
    (hU : U ∈ F) (hne : U ≠ T) {z : T} (hu : Across T z U) : (z : E3) ∉ U := by
  intro hz
  apply hne
  symm
  apply Finset.eq_of_subset_of_card_le _ (by rw [hcard U hU, hcard T hT])
  intro p hp
  by_cases h : (⟨p, hp⟩ : T) = z
  · rw [show p = (z : E3) from congrArg Subtype.val h]
    exact hz
  · exact hu ⟨p, hp⟩ h

/-- Combination of a triangle's vertices, allowing arbitrary real coefficients. -/
def combine (T : Finset E3) : (T → ℝ) →ₗ[ℝ] E3 where
  toFun w := ∑ p : T, w p • (p : E3)
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.smul_sum, smul_smul]

variable (hf : StrictFaces S F n (fun _ => 1)) (hc : Closed F)
include hf

theorem gap_pos (hT : T ∈ F) (hU : U ∈ F) (hne : U ≠ T)
    {z : T} (hu : Across T z U) : 0 < 1 - inner ℝ (n U) (z : E3) :=
  sub_pos.mpr (hf.lt U hU _ (hf.sub T hT z.property) (missing hf.card hT hU hne hu))

/-- Subtracting two supporting forms isolates one coordinate. -/
theorem gap (hT : T ∈ F) (hU : U ∈ F) {z : T} (hu : Across T z U) (w : T → ℝ) :
    inner ℝ (n T) (combine T w) - inner ℝ (n U) (combine T w) =
      w z * (1 - inner ℝ (n U) (z : E3)) := by
  rw [← inner_sub_left]
  change inner ℝ _ (∑ p : T, w p • (p : E3)) = _
  rw [inner_sum, Finset.sum_eq_single z]
  · rw [real_inner_smul_right, inner_sub_left, hf.on T hT _ z.property]
  · intro p _ hp
    rw [real_inner_smul_right, inner_sub_left, hf.on T hT _ p.property, hf.on U hU _ (hu p hp),
      sub_self, mul_zero]
  · simp

include hc

/-- Each face is a vector-space basis even though this was not assumed. -/
theorem basis (hT : T ∈ F) : Function.Bijective (combine T) := by
  have hi : Function.Injective (combine T) := by
    intro w v he
    funext z
    obtain ⟨U, hU, hne, hu⟩ := neighbor hf.card hc hT z
    apply mul_right_cancel₀ (gap_pos hf hT hU hne hu).ne'
    rw [← gap hf hT hU hu w, ← gap hf hT hU hu v, he]
  have hdim : Module.finrank ℝ (T → ℝ) = Module.finrank ℝ E3 := by
    simp [E3, hf.card T hT]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩

/-- For a nonzero direction the maximum supporting form is positive. Dividing
by this maximum yields a convex combination of vertices on a maximizing face. -/
theorem radial (hne : F.Nonempty) (y : E3) (hy : y ≠ 0) :
    ∃ T ∈ F, 0 < inner ℝ (n T) y ∧ (inner ℝ (n T) y)⁻¹ • y ∈ convexHull ℝ (S : Set E3) := by
  obtain ⟨T, hT, hmax⟩ := F.exists_max_image (fun U => inner ℝ (n U) y) hne
  obtain ⟨w, rfl⟩ := (basis hf hc hT).2 y
  have hw : ∀ p ∈ (Finset.univ : Finset T), 0 ≤ w p := by
    intro p _
    obtain ⟨U, hU, hne', hu⟩ := neighbor hf.card hc hT p
    apply nonneg_of_mul_nonneg_left _ (gap_pos hf hT hU hne' hu)
    rw [← gap hf hT hU hu w]
    exact sub_nonneg.mpr (hmax U hU)
  have hm : inner ℝ (n T) (combine T w) = ∑ p, w p := by
    change inner ℝ _ (∑ p : T, w p • (p : E3)) = _
    rw [inner_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [real_inner_smul_right, hf.on T hT _ p.property, mul_one]
  have hp : 0 < ∑ p, w p := by
    refine lt_of_le_of_ne (Finset.sum_nonneg hw) ?_
    intro h
    have h0 : w = 0 := funext fun p =>
      (Finset.sum_eq_zero_iff_of_nonneg hw).mp h.symm p (Finset.mem_univ p)
    exact hy (by rw [h0, map_zero])
  refine ⟨T, hT, hm.symm ▸ hp, ?_⟩
  rw [hm]
  exact (convex_convexHull ℝ (S : Set E3)).centerMass_mem
    (z := fun p : T => (p : E3)) hw hp
    (fun p _ => subset_convexHull ℝ _ (hf.sub T hT p.property))

/-- Normalize the direction opposite a listed vertex and take the segment
back to this vertex. In particular no initial interior-point claim is needed. -/
theorem origin (hne : F.Nonempty) : (0 : E3) ∈ convexHull ℝ (S : Set E3) := by
  obtain ⟨T, hT⟩ := hne
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < T.card by rw [hf.card T hT]; norm_num)
  have hp0 : p ≠ 0 := by
    intro h
    have h1 := hf.on T hT p hp
    rw [h, inner_zero_right] at h1
    exact zero_ne_one h1
  obtain ⟨U, _, hpos, hneg⟩ := radial hf hc ⟨T, hT⟩ (-p) (neg_ne_zero.mpr hp0)
  let c := (inner ℝ (n U) (-p))⁻¹
  have hc' : 0 < c := inv_pos.mpr hpos
  have hs : (1 + c)⁻¹ * c + (1 + c)⁻¹ = 1 := by
    calc
      _ = (1 + c)⁻¹ * (1 + c) := by ring
      _ = _ := inv_mul_cancel₀ (by positivity)
  have hp' : p ∈ convexHull ℝ (S : Set E3) := subset_convexHull ℝ _ (hf.sub T hT hp)
  have h := (convex_convexHull ℝ (S : Set E3)) hp' hneg
    (show 0 ≤ (1 + c)⁻¹ * c by positivity) (by positivity) hs
  change ((1 + c)⁻¹ * c) • p + (1 + c)⁻¹ • c • (-p) ∈ convexHull ℝ (S : Set E3) at h
  rwa [smul_smul, smul_neg, add_neg_cancel] at h

/-- The intersection of the listed closed half-spaces lies in the convex hull. -/
theorem halfspaces (hne : F.Nonempty) (y : E3) (hy : ∀ T ∈ F, inner ℝ (n T) y ≤ 1) :
    y ∈ convexHull ℝ (S : Set E3) := by
  by_cases h : y = 0
  · exact h.symm ▸ origin hf hc hne
  obtain ⟨T, hT, hm, hr⟩ := radial hf hc hne y h
  have hseg := (convex_convexHull ℝ (S : Set E3)) hr (origin hf hc hne)
    hm.le (sub_nonneg.mpr (hy T hT)) (by ring)
  rwa [smul_zero, add_zero, smul_smul, mul_inv_cancel₀ hm.ne', one_smul] at hseg

/-- Summing all supports through p exposes p alone. -/
theorem extreme (hcov : ∀ p ∈ S, ∃ T ∈ F, p ∈ T) (p : E3) (hp : p ∈ S) :
    p ∈ (convexHull ℝ (S : Set E3)).extremePoints ℝ := by
  let A := F.filter fun T => p ∈ T
  refine mem_extremePoints_of_functional hp (∑ U ∈ A, n U) (∑ _U ∈ A, (1 : ℝ)) ?_ ?_
  · rw [sum_inner]
    exact Finset.sum_congr rfl fun U hU =>
      hf.on U (Finset.mem_filter.mp hU).1 _ (Finset.mem_filter.mp hU).2
  intro q hq hqp
  rw [sum_inner]
  apply Finset.sum_lt_sum
  · intro U hU
    have hu := (Finset.mem_filter.mp hU).1
    by_cases h : q ∈ U
    · exact (hf.on U hu q h).le
    · exact (hf.lt U hu q hq h).le
  obtain ⟨T, hT, hpT⟩ := hcov p hp
  by_cases h : q ∈ T
  · obtain ⟨U, hU, hne, hu⟩ := neighbor hf.card hc hT ⟨q, h⟩
    have hpU := hu ⟨p, hpT⟩ (fun e => hqp (congrArg Subtype.val e.symm))
    exact ⟨U, Finset.mem_filter.mpr ⟨hU, hpU⟩, hf.lt U hU q hq (missing hf.card hT hU hne hu)⟩
  · exact ⟨T, Finset.mem_filter.mpr ⟨hT, hpT⟩, hf.lt T hT q hq h⟩

omit hf hc in
/-- Given two distinct vertices there is one remaining vertex. -/
theorem third {x y : E3} (hxy : x ≠ y) (hcard : T.card = 3) (hx : x ∈ T) (hy : y ∈ T) :
    ∃ z : T, ∀ U : Finset E3, x ∈ U → y ∈ U → Across T z U := by
  have hs : ({x, y} : Finset E3) ⊆ T := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hx
    · exact hy
  have h1 : (T \ {x, y}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hs, hcard, Finset.card_pair_eq_two_iff.mpr hxy]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
  have hzT := (Finset.mem_sdiff.mp (show z ∈ T \ {x, y} by rw [hz]; simp)).1
  refine ⟨⟨z, hzT⟩, ?_⟩
  intro U hxU hyU p hp
  have hp' : (p : E3) ∈ ({x, y} : Finset E3) := by
    by_contra habs
    have hd := Finset.mem_sdiff.mpr ⟨p.property, habs⟩
    rw [hz, Finset.mem_singleton] at hd
    exact hp (Subtype.ext hd)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  exact hp'.elim (fun e => e.symm ▸ hxU) (fun e => e.symm ▸ hyU)

/-- If U and V were distinct neighbors opposite z, testing a vertex of U
outside T and V would force U to have a strictly larger gap at z. -/
theorem gap_order (hT : T ∈ F) (hU : U ∈ F) (hV : V ∈ F) (hne : U ≠ T)
    {z : T} (hu : Across T z U) (hv : Across T z V)
    {p : E3} (hp : p ∈ U) (hpT : p ∉ T) (hpV : p ∉ V) :
    inner ℝ (n U) (z : E3) < inner ℝ (n V) (z : E3) := by
  obtain ⟨w, he⟩ := (basis hf hc hT).2 p
  have gu := gap hf hT hU hu w
  have gv := gap hf hT hV hv w
  rw [he, hf.on U hU _ hp] at gu
  rw [he] at gv
  have hpS := hf.sub U hU hp
  have hn : w z < 0 := by
    apply neg_of_mul_neg_left _ (gap_pos hf hT hU hne hu).le
    rw [← gu]
    exact sub_neg.mpr (hf.lt T hT _ hpS hpT)
  by_contra! h
  have hg := mul_le_mul_of_nonpos_left (sub_le_sub_left h 1) hn.le
  have hlt : inner ℝ (n V) p < 1 := hf.lt V hV _ hpS hpV
  linarith only [gu, gv, hg, hlt]

/-- There cannot be three faces through two distinct given points. -/
theorem at_most_two (x y : E3) (hxy : x ≠ y) :
    (F.filter fun T => x ∈ T ∧ y ∈ T).card ≤ 2 := by
  by_contra! h
  obtain ⟨T, ht, U, hu, V, hv, htu, htv, huv⟩ := Finset.two_lt_card.mp h
  obtain ⟨hT, hxT, hyT⟩ := Finset.mem_filter.mp ht
  obtain ⟨hU, hxU, hyU⟩ := Finset.mem_filter.mp hu
  obtain ⟨hV, hxV, hyV⟩ := Finset.mem_filter.mp hv
  obtain ⟨z, hz⟩ := third hxy (hf.card T hT) hxT hyT
  obtain ⟨p, hp⟩ := third hxy (hf.card U hU) hxU hyU
  obtain ⟨q, hq⟩ := third hxy (hf.card V hV) hxV hyV
  have h1 := gap_order hf hc hT hU hV htu.symm (hz U hxU hyU) (hz V hxV hyV)
    p.property (missing hf.card hU hT htu (hp T hxT hyT))
    (missing hf.card hU hV huv.symm (hp V hxV hyV))
  have h2 := gap_order hf hc hT hV hU htv.symm (hz V hxV hyV) (hz U hxU hyU)
    q.property (missing hf.card hV hT htv (hq T hxT hyT))
    (missing hf.card hV hU huv (hq U hxU hyU))
  exact lt_asymm h1 h2

end Short.Hull

/-- A finite nonempty list of strict normalized supporting triangles, covering all
vertices and having a second triangle at each edge, is the complete face list. -/
theorem Short.exhaust {S : Finset E3} {F : Finset (Finset E3)}
    (hne : F.Nonempty) (hsub : ∀ T ∈ F, T ⊆ S) (hcov : ∀ x ∈ S, ∃ T ∈ F, x ∈ T)
    (hcard : ∀ T ∈ F, T.card = 3) (hs : ∀ T ∈ F, Short.Supported S T) (hc : Short.Closed F) :
    IsTriangulatedPolytope S ∧ faces S = F ∧
    (∀ x y : E3, x ≠ y → (F.filter fun T => x ∈ T ∧ y ∈ T).card ≤ 2) := by
  let n := fun T => if h : T ∈ F then (hs T h).choose else (0 : E3)
  have hf : StrictFaces S F n (fun _ => 1) := by
    refine ⟨hsub, hcard, ?_, ?_⟩
    · intro T hT
      simp only [n, dite_eq_left hT]
      exact (hs T hT).choose_spec.1
    · intro T hT
      simp only [n, dite_eq_left hT]
      exact (hs T hT).choose_spec.2
  have hHV := Short.Hull.halfspaces hf hc hne
  refine ⟨isTriangulatedPolytope_of_strict hf hHV (Short.Hull.extreme hf hc hcov)
      (y₀ := 0) ?_, faces_eq_of_strict hf hHV hne, Short.Hull.at_most_two hf hc⟩
  intro T _
  rw [inner_zero_right]
  exact zero_lt_one

#print axioms Short.exhaust
