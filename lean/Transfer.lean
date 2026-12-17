/- Fewest Nets. Double-counting, without any Euler characteristic hypothesis.
This module and its imports use neither the stereographic construction nor its conclusion. -/
import Surface
import NoExterior
import Grid
import Roof

noncomputable section
open Classical FlatDurer FlatDurer.AllAxes FewestNets
namespace Short

variable {I : Type} [Fintype I] {v : I → Fin 3 → E3}

def seams (v : I → Fin 3 → E3) := Finset.univ.biUnion fun i => (rim v i).powersetCard 2

theorem seam_count (h : Frame v) : 2 * (seams v).card ≤ Fintype.card I * 3 := by
  let R := fun (i : I) => (rim v i).powersetCard 2
  let E := seams v
  have hm : ∀ i, R i ⊆ E := fun i _ he => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,he⟩
  have hdeg : ∀ e ∈ E, 2 ≤ (Finset.univ.filter fun i => e ∈ R i).card := by
    intro e he
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
    obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hi
    obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp card
    obtain ⟨j,hji,hx,hy⟩ := h.adj i x (sub (by simp)) y (sub (by simp)) hxy
    have hsub : ({i,j} : Finset I) ⊆ (Finset.univ.filter fun k => ({x,y} : Finset E3) ∈ R k) := by
      intro k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rcases Finset.mem_insert.mp hk with rfl|he
      · exact hi
      · rw [Finset.mem_singleton.mp he]
        exact Finset.mem_powersetCard.mpr ⟨by simp [Finset.insert_subset_iff,hx,hy],card⟩
    simpa [Ne.symm hji] using Finset.card_le_card hsub
  have hsize (i : I) : (R i).card ≤ 3 := by
    rw [show R i = _ from rfl, Finset.card_powersetCard]
    have hc : (rim v i).card ≤ 3 := by
      unfold rim
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (by simp)) _)
    exact Nat.choose_le_choose 2 hc
  calc
    _ = ∑ _e ∈ E, (2:ℕ) := by simp [E,mul_comm]
    _ ≤ ∑ e ∈ E, (Finset.univ.filter fun i => e ∈ R i).card :=
      Finset.sum_le_sum hdeg
    _ = ∑ e ∈ E, ∑ i : I, if e ∈ R i then 1 else 0 := by simp
    _ = ∑ i : I, ∑ e ∈ E, if e ∈ R i then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _i : I, (3:ℕ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have ht : E.filter (fun e => e ∈ R i) = R i := by
        ext e
        exact Finset.mem_filter.trans ⟨fun r => r.2, fun r => ⟨hm i r,r⟩⟩
      rw [← Finset.sum_filter,ht]
      simpa using hsize i
    _ = _ := by simp

/-- Transfer of the obstruction from every cap to the entire convex surface. -/
theorem transfer {C : ℕ} [Nonempty (Fin C)] {v : Fin C → Fin 3 → E3}
    (h : Frame v) {q : Fin C → ℕ → E3} (d : Decor v q)
    {p : ℕ} (layout : HasMultiNet (faces (vertices q)) p) : C ≤ 2*p := by
  obtain ⟨_,heq,two⟩ := actual_faces d h
  rw [heq] at layout
  obtain ⟨piece,φ,hl⟩ := layout
  have b : 2*C ≤ (seams v).card + p := by
    obtain ⟨T,hT⟩ := has_triangle d (Classical.arbitrary (Fin C))
    refine without_exterior hl (fun i => genCellFaces (q i)) (fun _ _ hi => on_surface hi)
      (has_triangle d) (cap_disjoint d) ⟨T,on_surface hT⟩ (no_cap_net d) (seams v) ?_ ?_
    · intro i A ha B hb hn x y hxy hx hy hx' hy'
      obtain ⟨j,hj⟩ := where_cell hb
      have hij : i ≠ j := fun e => hn (e.symm ▸ hj)
      have u := common_on_rim d hij ha hj hx hx'
      have w := common_on_rim d hij ha hj hy hy'
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
        Finset.mem_powersetCard.mpr ⟨by simp [Finset.insert_subset_iff,u,w],by simp [hxy]⟩⟩
    · intro e he
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
      obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hi).2
      simpa [Finset.insert_subset_iff] using two x y hxy
  have hs := seam_count h
  rw [Fintype.card_fin] at hs
  omega

/-- No hidden hypotheses on the input triangulation or on a solver. -/
theorem tetrahedral_family (m : ℕ) (hm : 0 < m) :
    ∃ S : Finset E3, IsTriangulatedPolytope S ∧
      (∀ x ∈ S, ∀ j, ∃ a : ℚ, x j = (a : ℝ)) ∧
      (faces S).card = 548 * m^2 ∧
      ∀ p : ℕ, HasMultiNet (faces S) p → 2 * m^2 ≤ p ∧ (faces S).card ≤ 274*p := by
  obtain ⟨v,h⟩ := grid m hm
  obtain ⟨q,d⟩ := decorate h
  let _ : Nonempty (Fin (4*m^2)) := ⟨⟨0,by positivity⟩⟩
  obtain ⟨hp,heq,_⟩ := actual_faces d h
  have hc : (faces (vertices q)).card = 548 * m^2 := by
    rw [heq,surface_card d,Fintype.card_fin]
    ring
  refine ⟨vertices q,hp,?_,hc,?_⟩
  · intro x hx
    obtain ⟨i,t,ht,rfl⟩ := vertex_iff.mp hx
    exact d.rat i t ht
  · intro p hl
    have hh := transfer h d hl
    omega
end Short
