/- Fewest Nets. Gluing: no additional contacts and no missing hull faces. -/
import CapFaces
import Hull

noncomputable section
open Classical FlatDurer FlatDurer.AllAxes FlatDurer.AllAxes.FaceCount
namespace Short
variable {I : Type} [Fintype I] {v : I → Fin 3 → E3} {q : I → ℕ → E3}

def surface (q : I → ℕ → E3) := Finset.univ.biUnion fun i => genCellFaces (q i)

theorem on_surface {i : I} {T : Finset E3} (h : T ∈ genCellFaces (q i)) : T ∈ surface q :=
  Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩

theorem where_cell {T : Finset E3} (hT : T ∈ surface q) : ∃ i, T ∈ genCellFaces (q i) := by
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hT
  exact ⟨i,hi⟩

omit [Fintype I] in
theorem where_point {i : I} {T : Finset E3} (h : T ∈ genCellFaces (q i))
    {x : E3} (hx : x ∈ T) : ∃ t, t < 71 ∧ q i t = x := by
  obtain ⟨f,hf,rfl⟩ := mem_genCellFaces.mp h
  obtain ⟨t,ht,he⟩ := get_point hx
  exact ⟨t,corner_lt hf ht,he⟩

theorem vertex_iff {x : E3} : x ∈ vertices q ↔ ∃ i t, t < 71 ∧ q i t = x := by
  simp [vertices]

theorem point_cover (x : E3) (hx : x ∈ vertices q) : ∃ T ∈ surface q, x ∈ T := by
  obtain ⟨i,t,ht,rfl⟩ := vertex_iff.mp hx
  obtain ⟨f,hf,htf⟩ := rowUsed ht
  exact ⟨_, on_surface (i:=i) (mem_genCellFaces.mpr ⟨f,hf,rfl⟩), point_mem htf⟩

omit [Fintype I] in
theorem as_index (v : I → Fin 3 → E3) (i : I) (x : E3) (hx : x ∈ rim v i) :
    ∃ k, v i k = x := by
  simp only [rim, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

variable (d : Decor v q)
include d

theorem surface_card : (surface q).card = Fintype.card I * 137 := by
  unfold surface
  rw [Finset.card_biUnion]
  · simp [cap_card d]
  · intro i _ j _ hij
    exact cap_disjoint d i j hij

theorem low_rim (i : I) {x : ℕ} (hx : x < 3) : q i x ∈ rim v i := by
  let k : Fin 3 := ⟨x,hx⟩
  change q i k.val ∈ rim v i
  rw [d.corners]
  clear_value k
  fin_cases k <;> simp [rim]

theorem common_on_rim {i j : I} (hij : i ≠ j) {A T : Finset E3}
    (ha : A ∈ genCellFaces (q i)) (hb : T ∈ genCellFaces (q j))
    {x : E3} (hx : x ∈ A) (hx' : x ∈ T) : x ∈ rim v i := by
  obtain ⟨t,ht,rfl⟩ := where_point ha hx
  obtain ⟨u,hu,e⟩ := where_point hb hx'
  exact low_rim d i (lt_of_not_ge fun h => d.privatePt i j hij t h ht u hu e.symm)

theorem holds_rim (i : I) {x y : E3} (hx : x ∈ rim v i) (hy : y ∈ rim v i) :
    ∃ T ∈ genCellFaces (q i), x ∈ T ∧ y ∈ T := by
  obtain ⟨a,rfl⟩ := as_index v i x hx
  obtain ⟨b,rfl⟩ := as_index v i y hy
  obtain ⟨f,hf,ha,hb⟩ := rimPair a.isLt b.isLt
  refine ⟨_,mem_genCellFaces.mpr ⟨f,hf,rfl⟩,?_,?_⟩
  · rw [← d.corners]; exact point_mem ha
  · rw [← d.corners]; exact point_mem hb

theorem closed_surface (h : Frame v) : Closed (surface q) := by
  intro T hT x hx y hy hxy
  obtain ⟨i,hi⟩ := where_cell hT
  obtain ⟨f,hf,rfl⟩ := mem_genCellFaces.mp hi
  obtain ⟨a,ha,rfl⟩ := get_point hx
  obtain ⟨b,hb,rfl⟩ := get_point hy
  rcases partner hf ha hb (fun e => hxy (congrArg (q i) e)) with ⟨ha',hb'⟩|⟨g,hg,ne,hag,hbg⟩
  · obtain ⟨j,hji,hj,hj'⟩ := h.adj i _ (low_rim d i ha') _ (low_rim d i hb') hxy
    obtain ⟨U,hu,hx',hy'⟩ := holds_rim d j hj hj'
    exact ⟨U,on_surface hu,fun e => Finset.disjoint_left.mp (cap_disjoint d j i hji) hu
      (e.symm ▸ hi),hx',hy'⟩
  · exact ⟨_,on_surface (i:=i) (mem_genCellFaces.mpr ⟨g,hg,rfl⟩),
      fun e => ne (tri_inj d i hg hf e),point_mem hag,point_mem hbg⟩

theorem has_triangle (i : I) : (genCellFaces (q i)).Nonempty :=
  Finset.card_pos.mp (by rw [cap_card d]; decide)

theorem actual_faces (h : Frame v) [Nonempty I] :
    IsTriangulatedPolytope (vertices q) ∧ faces (vertices q) = surface q ∧
    ∀ x y : E3, x ≠ y → ((surface q).filter fun T => x ∈ T ∧ y ∈ T).card ≤ 2 := by
  refine exhaust ?_ ?_ point_cover ?_ ?_ (closed_surface d h)
  · obtain ⟨T,hT⟩ := has_triangle d (Classical.arbitrary I)
    exact ⟨T,on_surface hT⟩
  · intro T ht x hx
    obtain ⟨i,hi⟩ := where_cell ht
    exact vertex_iff.mpr ⟨i,where_point hi hx⟩
  · intro T ht
    obtain ⟨i,hi⟩ := where_cell ht
    obtain ⟨f,hf,rfl⟩ := mem_genCellFaces.mp hi
    exact triangle_card d i hf
  · intro T ht
    obtain ⟨i,hi⟩ := where_cell ht
    obtain ⟨f,hf,rfl⟩ := mem_genCellFaces.mp hi
    exact d.support i f hf

end Short
