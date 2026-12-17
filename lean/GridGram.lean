/-
Fewest Nets
Orientation and footprint estimates for one simultaneous rational perturbation.
-/
import GridSupport

noncomputable section
open Classical FlatDurer FlatDurer.AllAxes FlatDurer.AllAxes.AxC Filter
open scoped Topology
namespace Short.Grid

variable {m : ℕ} {a : Tri} {h : ℝ}

def vtx (a : Tri) (h : ℝ) (k : Fin 3) : E3 := lifted h (corner a k)
def edge (a : Tri) (k : Fin 3) (h : ℝ) : E3 := vtx a h k - vtx a h 0

lemma rot_sub (f : Fin 4) (u v : E3) : rot f u - rot f v = rot f (u - v) := by
  ext k
  fin_cases f <;> fin_cases k <;> simp [rot] <;> ring

lemma det_rot (f : Fin 4) (u v w : E3) :
    inner ℝ (crossE (rot f u) (rot f v)) (rot f w) = inner ℝ (crossE u v) w := by
  fin_cases f <;> simp [inner3,crossE,rot] <;> ring

lemma det_scale (u v w : E3) (x y z : ℝ) :
    inner ℝ (crossE (x • u) (y • v)) (z • w) = x*y*z*inner ℝ (crossE u v) w := by
  simp [inner3,crossE]
  ring

lemma raw_det (ha : Valid m a) :
    inner ℝ (crossE (raw (loc a 1)) (raw (loc a 2))) (raw (loc a 0)) = 2*t*m := by
  have hm : (a.x : ℝ)+a.y+a.z+a.s = m := by exact_mod_cast ha.1
  have hs : a.s = 1 ∨ a.s = -1 := by unfold Valid at ha; omega
  rw [← hm]
  rcases hs with hs | hs <;> simp [loc,raw,inner3,crossE,hs] <;> ring

lemma positive_det (hm : 0 < m) (ha : Valid m a) (hh : 0 < h) :
    0 < inner ℝ (crossE (edge a 1 h) (edge a 2 h)) (vtx a h 0) := by
  unfold edge
  rw [det_shift]
  unfold vtx lifted
  rw [det_scale]
  simp only [corner,raw_turn,det_rot,raw_det ha]
  have ht : 0 < t := by unfold t; positivity
  exact mul_pos (mul_pos (mul_pos (inv_pos.mpr (den_pos hh _))
    (inv_pos.mpr (den_pos hh _))) (inv_pos.mpr (den_pos hh _))) (by positivity)

lemma zero_edge (a : Tri) (k : Fin 3) :
    edge a k 0 = rot a.f (raw (loc a k) - raw (loc a 0)) := by
  simp [edge,vtx,lifted,den,corner,raw_turn,rot_sub]

lemma gram_initial (ha : Valid m a) :
    inner ℝ (edge a 1 0) (edge a 1 0) = 2 + 4*t^2 ∧
    inner ℝ (edge a 2 0) (edge a 2 0) = 2 + 4*t^2 ∧
    inner ℝ (edge a 1 0) (edge a 2 0) = 4*t^2 := by
  have hs : a.s = 1 ∨ a.s = -1 := by unfold Valid at ha; omega
  simp only [zero_edge,inner_rot]
  simp only [inner3]
  rcases hs with hs | hs <;> simp [loc,raw,hs] <;> constructor
  all_goals first | ring1 | (constructor <;> ring)

lemma lift_cont (p : Node) : ContinuousAt (fun h => lifted h p) 0 := by
  unfold lifted
  have hd : ContinuousAt (fun h => den h p) 0 := by unfold den; fun_prop
  exact (hd.inv₀ (by simp [den])).smul continuousAt_const

lemma edge_cont (a : Tri) (k : Fin 3) : ContinuousAt (edge a k) 0 :=
  (lift_cont _).sub (lift_cont _)

def LocalOK (a : Tri) (h : ℝ) : Prop :=
  0 < intercept a h ∧
  |inner ℝ (edge a 1 h) (edge a 1 h) - 2| < εA * 2 ∧
  |inner ℝ (edge a 2 h) (edge a 2 h) - 2| < εA * 2 ∧
  |inner ℝ (edge a 1 h) (edge a 2 h)| < εA * 2

lemma open_ok (ha : Valid m a) : ∀ᶠ h in 𝓝 (0 : ℝ), LocalOK a h := by
  obtain ⟨h11,h22,h12⟩ := gram_initial ha
  have hbound : |4*t^2| < εA * 2 := by
    unfold t εA
    norm_num
  have h1 := edge_cont a 1
  have h2 := edge_cont a 2
  have hd : ContinuousAt (intercept a) 0 := by unfold intercept; fun_prop
  unfold LocalOK
  rw [eventually_and, eventually_and, eventually_and]
  refine ⟨continuousAt_const.eventually_lt hd (by simp [intercept]), ?_, ?_, ?_⟩
  · apply (((h1.inner h1).sub continuousAt_const).abs).eventually_lt continuousAt_const
    simpa only [Pi.sub_apply,h11,add_sub_cancel_left] using hbound
  · apply (((h2.inner h2).sub continuousAt_const).abs).eventually_lt continuousAt_const
    simpa only [Pi.sub_apply,h22,add_sub_cancel_left] using hbound
  · apply (h1.inner h2).abs.eventually_lt continuousAt_const
    simpa [h12] using hbound

theorem rational_choice (m : ℕ) : ∃ r : ℚ, 0 < (r : ℝ) ∧
    ∀ i : Idx m, LocalOK (tile i) r := by
  have he : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ i : Idx m, LocalOK (tile i) h :=
    eventually_all.mpr (fun i => open_ok (valid_tile i))
  obtain ⟨l,u,⟨hl,hu⟩,hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hu
  exact ⟨r,hr,hlu (show (r : ℝ) ∈ Set.Ioo l u from ⟨hl.trans hr,hr'⟩)⟩

end Short.Grid
