/- Fewest Nets
   The finite tests in this file are only about the incidence table of the
   pre-existing Barish template. The quantification over placements below is general. -/
import Base
import FlatDurer.AllAxes.Interfaces
import FlatDurer.AllAxes.FaceCount
import FlatDurer.Forest.Main

open FlatDurer FlatDurer.AllAxes FlatDurer.AllAxes.FaceCount
namespace Short
abbrev Triple := ℕ × ℕ × ℕ
def corners (f : Triple) := [f.1, f.2.1, f.2.2]

private theorem distinctRows :
    templateFaces.all (fun f => decide (f.1 ≠ f.2.1 ∧ f.1 ≠ f.2.2 ∧ f.2.1 ≠ f.2.2)) = true := by
  decide +kernel

private theorem rowsUsed :
    (List.range 71).all (fun t => templateFaces.any (fun f => (corners f).contains t)) = true := by
  decide +kernel

private theorem rimPairs :
    (List.range 3).all (fun x => (List.range 3).all (fun y =>
      templateFaces.any fun f => (corners f).contains x && (corners f).contains y)) = true := by
  decide +kernel

def partnerCheck (f : Triple) : Bool :=
  (corners f).all fun x => (corners f).all fun y =>
    (x == y || (decide (x < 3) && decide (y < 3))) ||
      templateFaces.any fun g => g != f && (corners g).contains x && (corners g).contains y

set_option maxHeartbeats 3200000 in
private theorem partners : templateFaces.all partnerCheck = true := by
  decide +kernel

theorem rowUsed {t : ℕ} (ht : t < 71) : ∃ f ∈ templateFaces, t ∈ corners f := by
  have h := List.all_eq_true.mp rowsUsed t (List.mem_range.mpr ht)
  simpa only [List.any_eq_true, List.contains_iff_mem] using h

theorem rimPair {x y : ℕ} (hx : x < 3) (hy : y < 3) :
    ∃ f ∈ templateFaces, x ∈ corners f ∧ y ∈ corners f := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp rimPairs x (List.mem_range.mpr hx))
    y (List.mem_range.mpr hy)
  simpa only [List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem] using h

theorem partner {f : Triple} (hf : f ∈ templateFaces) {x y : ℕ}
    (hx : x ∈ corners f) (hy : y ∈ corners f) (hne : x ≠ y) :
    (x < 3 ∧ y < 3) ∨ ∃ g ∈ templateFaces, g ≠ f ∧ x ∈ corners g ∧ y ∈ corners g := by
  have h := List.all_eq_true.mp partners f hf
  unfold partnerCheck at h
  have e := List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy
  simpa [hne, List.any_eq_true, List.contains_iff_mem, and_assoc] using e

theorem corner_lt {t : ℕ} {f : Triple} (hf : f ∈ templateFaces) (ht : t ∈ corners f) :
    t < 71 := by
  obtain ⟨ha,hb,hc⟩ := templateFaces_rows f hf
  simp [corners] at ht
  rcases ht with rfl|rfl|rfl <;> assumption

noncomputable section
open Classical

theorem point_mem {q : ℕ → E3} {t : ℕ} {f : Triple} (h : t ∈ corners f) :
    q t ∈ genCellFaceSet q f := by
  simp [corners] at h
  rcases h with rfl|rfl|rfl <;> simp [genCellFaceSet]

theorem get_point {q : ℕ → E3} {x : E3} {f : Triple} (h : x ∈ genCellFaceSet q f) :
    ∃ t ∈ corners f, q t = x := by
  rcases FaceCount.mem_genCellFaceSet.mp h with rfl|rfl|rfl
  · exact ⟨f.1, by simp [corners], rfl⟩
  · exact ⟨f.2.1, by simp [corners], rfl⟩
  · exact ⟨f.2.2, by simp [corners], rfl⟩

variable {I : Type} [Fintype I] {v : I → Fin 3 → E3} {q : I → ℕ → E3}
variable (d : Decor v q)
include d

theorem triangle_card (i : I) {f : Triple} (hf : f ∈ templateFaces) :
    (genCellFaceSet (q i) f).card = 3 := by
  have hd := of_decide_eq_true (List.all_eq_true.mp distinctRows f hf)
  obtain ⟨a,b,c⟩ := templateFaces_rows f hf
  have h1 : q i f.1 ≠ q i f.2.1 := fun e => hd.1 (d.inj i _ a _ b e)
  have h2 : q i f.1 ≠ q i f.2.2 := fun e => hd.2.1 (d.inj i _ a _ c e)
  have h3 : q i f.2.1 ≠ q i f.2.2 := fun e => hd.2.2 (d.inj i _ b _ c e)
  unfold genCellFaceSet
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h3]
  · simp [h1,h2]

theorem tri_inj (i : I) {f g : Triple} (hf : f ∈ templateFaces) (hg : g ∈ templateFaces)
    (he : genCellFaceSet (q i) f = genCellFaceSet (q i) g) : f = g := by
  have sub : ∀ x ∈ corners f, x = g.1 ∨ x = g.2.1 ∨ x = g.2.2 := by
    intro x hx
    have h : q i x ∈ genCellFaceSet (q i) g := he ▸ (point_mem hx : q i x ∈ genCellFaceSet (q i) f)
    obtain ⟨u,hu,heq⟩ := get_point h
    have ee := d.inj i u (corner_lt hg hu) x (corner_lt hf hx) heq
    subst u
    simpa [corners] using hu
  exact template_eq_of_sub hf hg (sub _ (by simp [corners])) (sub _ (by simp [corners]))
    (sub _ (by simp [corners]))

theorem cap_card (i : I) : (genCellFaces (q i)).card = 137 := by
  unfold genCellFaces
  rw [List.toFinset_card_of_nodup, List.length_map, templateFaces_length]
  exact templateFaces_nodup.map_on fun _ hf _ hg e => tri_inj d i hf hg e

theorem cap_disjoint (i j : I) (hij : i ≠ j) :
    Disjoint (genCellFaces (q i)) (genCellFaces (q j)) := by
  refine Finset.disjoint_left.mpr ?_
  intro T hi hj
  obtain ⟨f,hf,rfl⟩ := mem_genCellFaces.mp hi
  obtain ⟨g,hg,eg⟩ := mem_genCellFaces.mp hj
  obtain ⟨t,h,h3,h71⟩ := template_interior hf
  have ht : q i t ∈ genCellFaceSet (q j) g := by
    rw [eg]
    exact point_mem (by simpa [corners] using h)
  obtain ⟨u,hu,eu⟩ := get_point ht
  exact d.privatePt i j hij t h3 h71 u (corner_lt hg hu) eu.symm

theorem no_cap_net (i : I) (ψ : Finset E3 → E3 → E2) : ¬ IsNet (genCellFaces (q i)) ψ := by
  rintro ⟨dev,con,avoid⟩
  have conn := facesConnected_of_isConnected_gen _ (d.inj i) ψ con
  obtain ⟨par,hpar,hinges⟩ := forest_rimForest_of_connected _ conn
  have hs : ∀ a b, tIntEdgeB a b = true → ¬ IsParentEdge par a b → HingedGen (q i) ψ a b := by
    intro a b hab h
    rcases hinges a b hab h with ok|ok
    · exact ok
    · intro f hf g hg hfg haf hbf hag hbg
      exact ok f hf g hg hfg hbf haf hbg hag
  obtain ⟨o,L,he,hg⟩ := d.good i
  rw [he] at dev hs avoid
  exact avoid (cell_overlap_of_forest_linear L o hg ψ dev par hpar hs (template_witness_robust par hpar))

end
end Short
