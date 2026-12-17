/-
Fewest Nets
The 4 m² distinct triangles with rational vertices, strict supporting planes,
positive determinants, shared edges and Barish footprint bounds.
-/
import GridGram

noncomputable section
open Classical FlatDurer FlatDurer.AllAxes FlatDurer.AllAxes.AxC
namespace Short
namespace Grid

variable {m : ℕ} {a : Tri} {p : Node} {h : ℝ}

lemma plane_strict (hm : 0 < m) (ha : Valid m a) (hh : 0 < h)
    (hd : 0 < intercept a h) (hp : Weight m p) (hne : ∀ k, p ≠ corner a k) :
    inner ℝ (crossE (edge a 1 h) (edge a 2 h)) (lifted h p) <
      inner ℝ (crossE (edge a 1 h) (edge a 2 h)) (vtx a h 0) := by
  have hhyp (k : Fin 3) : inner ℝ (supportVec m a h) (edge a k h) = 0 := by
    unfold edge vtx
    rw [inner_sub_right,support_eq ha hh,support_eq ha hh,sub_self]
  have en := prop_normal _ _ _ (lifted h p) (vtx a h 0) (hhyp 1) (hhyp 2)
  have eq0 : inner ℝ (supportVec m a h) (vtx a h 0) = m := support_eq ha hh 0
  rw [eq0] at en
  have he := mul_lt_mul_of_pos_right (support_lt hm ha hh hd hp hne) (positive_det hm ha hh)
  rw [en] at he
  exact lt_of_mul_lt_mul_left he (by positivity)

lemma mem_iff {I : Type} (v : I → Fin 3 → E3) (i : I) (q : E3) :
    q ∈ rim v i ↔ ∃ k, q = v i k := by
  simp [rim, Fin.exists_fin_succ]

end Grid
open Grid

theorem grid (m : ℕ) (hm : 0 < m) : ∃ v : Fin (4*m^2) → Fin 3 → E3, Frame v := by
  obtain ⟨r,hr,hgood⟩ := rational_choice m
  let e := (Fintype.equivFinOfCardEq (idx_card m)).symm
  let face := fun i => tile (e i)
  let v := fun i => vtx (face i) r
  have ha : ∀ i, Valid m (face i) := fun i => valid_tile _
  have hidx : Function.Injective face := tile_inj.comp e.injective
  have honto : ∀ b, Valid m b → ∃ i, face i = b := by
    intro b hb
    obtain ⟨j,hj⟩ := tile_onto hb
    exact ⟨e.symm j, by simp [face,hj]⟩
  have hmem : ∀ i j k, v j k ∈ rim v i ↔ ∃ l, corner (face j) k = corner (face i) l := by
    intro i j k
    rw [mem_iff]
    constructor
    · rintro ⟨l,hl⟩
      by_contra! hne
      have hlt := support_lt hm (ha i) hr (hgood (e i)).1 (weight_corner (ha j) k) hne
      change inner ℝ _ (v j k) < _ at hlt
      rw [hl] at hlt
      exact hlt.ne (support_eq (ha i) hr l)
    · rintro ⟨l,hl⟩
      exact ⟨l, congrArg (lifted (r : ℝ)) hl⟩
  refine ⟨v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    exact lifted_rat r _
  · intro i
    exact positive_det hm (ha i) hr
  · intro i j k hne
    apply plane_strict hm (ha i) hr (hgood (e i)).1 (weight_corner (ha j) k)
    exact fun l hl => hne ((hmem i j k).mpr ⟨l,hl⟩)
  · intro i
    refine ⟨Real.sqrt 2, by positivity, ?_⟩
    dsimp only
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    obtain ⟨_,h11,h22,h12⟩ := hgood (e i)
    exact ⟨h11.le,h22.le,h12.le⟩
  · intro i j hij
    by_contra! hsub
    exact hij (hidx (unique_tri (ha i) (ha j) (fun k => (hmem i j k).mp (hsub k))))
  · intro i x hx y hy hxy
    obtain ⟨k,rfl⟩ := (mem_iff v i x).mp hx
    obtain ⟨l,rfl⟩ := (mem_iff v i y).mp hy
    have hkl : k ≠ l := fun h => hxy (congrArg (v i) h)
    obtain ⟨b,hb,hneq,hk,hl⟩ := neighbour (ha i) k l hkl
    obtain ⟨j,hj⟩ := honto b hb
    refine ⟨j,fun h => hneq ((congrArg face h.symm).trans hj), ?_, ?_⟩
    · rw [hmem,hj]
      exact hk
    · rw [hmem,hj]
      exact hl

end Short

