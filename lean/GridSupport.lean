/-
Fewest Nets
Rational radial lift. Support is strict algebraically, even between different
old faces. Only the footprint estimate needs a limiting argument.
-/
import GridIndex
import FlatDurer.AllAxes.Proof_ax_isFace_cells_Lin

noncomputable section
open Classical FlatDurer FlatDurer.AllAxes FlatDurer.AllAxes.AxC
namespace Short.Grid

variable {m : ℕ} {a : Tri} {p : Node} {h : ℝ}

def energy (p : Node) : ℤ := p.w^2 + p.x^2 + p.y^2 + p.z^2

def gap (a : Tri) (p : Node) : ℤ :=
  p.w^2 + (p.x-a.x)^2 + (p.y-a.y)^2 + (p.z-a.z)^2 - 1 + 2*p.w*(a.x+a.y+a.z)

lemma gap_loc (ha : Valid m a) (k : Fin 3) : gap a (loc a k) = 0 := by
  have hs : a.s = 1 ∨ a.s = -1 := by unfold Valid at ha; omega
  rcases hs with hs | hs <;> fin_cases k <;> norm_num [loc,gap,hs,sub_eq_add_neg,add_assoc]

lemma int_bound (x : ℤ) : -x^2 ≤ x ∧ x ≤ x^2 := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · have : x ≤ -1 := by omega
    constructor <;> nlinarith
  · subst x; norm_num
  · have : 1 ≤ x := by omega
    constructor <;> nlinarith

lemma gap_strict (ha : Valid m a) (hp : Weight m p) (hw : p.w = 0)
    (ne : ∀ k, p ≠ loc a k) : 0 < gap a p := by
  by_contra! h
  have hx := int_bound (p.x-a.x)
  have hy := int_bound (p.y-a.y)
  have hz := int_bound (p.z-a.z)
  have n0 := ne 0
  have n1 := ne 1
  have n2 := ne 2
  clear ne
  rcases p with ⟨w,x,y,z⟩
  dsimp only at hw
  subst w
  simp [gap, Valid, Weight, loc] at ha hp h n0 n1 n2
  dsimp only at hx hy hz
  omega

lemma gap_other (ha : Valid m a) (hw : 0 < p.w) : 0 ≤ gap a p := by
  have h1 : 1 ≤ p.w := by omega
  have h2 : 0 ≤ a.x+a.y+a.z := by unfold Valid at ha; omega
  unfold gap
  nlinarith [sq_nonneg (p.x-a.x),sq_nonneg (p.y-a.y),sq_nonneg (p.z-a.z)]

/-- The flattened tetrahedron with corners (±1,0,t) and (0,±1,−t). -/
def t : ℝ := (1/2 : ℝ)^50

def raw (p : Node) : E3 :=
  !₂[(p.w : ℝ)-p.x, (p.y : ℝ)-p.z, t*((p.w : ℝ)+p.x-p.y-p.z)]

def rot (f : Fin 4) (q : E3) : E3 :=
  ![q,!₂[-q 0,-q 1,q 2],!₂[q 1,q 0,-q 2],!₂[-q 1,-q 0,-q 2]] f

lemma raw_turn (f : Fin 4) (p : Node) : raw (turn f p) = rot f (raw p) := by
  ext i
  fin_cases f <;> fin_cases i <;> simp [turn,raw,rot] <;> ring_nf
  simp

lemma inner_rot (f : Fin 4) (u v : E3) :
    inner ℝ (rot f u) (rot f v) = inner ℝ u v := by
  fin_cases f <;> simp [inner3, rot] <;> ring

lemma energy_turn (f : Fin 4) (p : Node) : energy (turn f p) = energy p := by
  fin_cases f <;> simp [energy,turn] <;> ring

def den (h : ℝ) (p : Node) : ℝ := 1 + h*(energy p : ℝ)

def lifted (h : ℝ) (p : Node) : E3 := (den h p)⁻¹ • raw p

lemma den_pos (hh : 0 < h) (p : Node) : 0 < den h p := by
  simp only [den,energy,Int.cast_add,Int.cast_pow]
  positivity

lemma lifted_rat (r : ℚ) (p : Node) : RatPt (lifted r p) := by
  let d : ℚ := 1 + r*energy p
  intro j
  fin_cases j
  · refine ⟨d⁻¹ * (p.w-p.x : ℚ), ?_⟩
    simp [d,lifted,den,raw]
  · refine ⟨d⁻¹ * (p.y-p.z : ℚ), ?_⟩
    simp [d,lifted,den,raw]
  · refine ⟨d⁻¹ * ((1/2 : ℚ)^50*(p.w+p.x-p.y-p.z : ℚ)), ?_⟩
    simp [d,lifted,den,raw,t]

/-- The value of this covector at a raw point is
    X (x−w) + Y (y−w) + Z (z−w). -/
def dual (X Y Z : ℝ) : E3 := !₂[-X-(Y+Z)/2, (Y-Z)/2, -(Y+Z)/(2*t)]

lemma dual_raw (X Y Z : ℝ) (p : Node) :
    inner ℝ (dual X Y Z) (raw p) =
      X * ((p.x : ℝ)-p.w) + Y * ((p.y : ℝ)-p.w) + Z * ((p.z : ℝ)-p.w) := by
  have ht : t ≠ 0 := by unfold t; norm_num
  simp [inner3, dual, raw]
  field_simp
  ring

def intercept (a : Tri) (h : ℝ) : ℝ :=
  1 + h*(1-((a.x : ℝ)^2+(a.y : ℝ)^2+(a.z : ℝ)^2))

def supportVec (m : ℕ) (a : Tri) (h : ℝ) : E3 :=
  let coeff := fun u : ℤ => intercept a h + 2*h*m*u
  rot a.f (dual (coeff a.x) (coeff a.y) (coeff a.z))

lemma gap_identity (a : Tri) (hp : Weight m p) (h : ℝ) :
    m * den h (turn a.f p) - inner ℝ (supportVec m a h) (raw (turn a.f p)) =
      4*p.w*intercept a h + h*m*gap a p := by
  have hs : (p.w : ℝ)+p.x+p.y+p.z = m := by exact_mod_cast hp.1
  simp only [den,energy_turn,raw_turn,supportVec,inner_rot,dual_raw]
  unfold intercept energy gap
  push_cast
  rw [← hs]
  ring

lemma support_eq (ha : Valid m a) (hh : 0 < h) (k : Fin 3) :
    inner ℝ (supportVec m a h) (lifted h (corner a k)) = m := by
  have hp : Weight m (loc a k) := by
    simpa [corner] using (weight_corner ha k).turns a.f
  have he := gap_identity a hp h
  have hw : (loc a k).w = 0 := by fin_cases k <;> rfl
  rw [hw,gap_loc ha k] at he
  simp only [Int.cast_zero,mul_zero,zero_mul,add_zero,sub_eq_zero] at he
  unfold lifted corner
  rw [real_inner_smul_right, ← he, inv_mul_eq_div, mul_div_cancel_right₀]
  exact (den_pos hh _).ne'

lemma support_lt (hm : 0 < m) (ha : Valid m a) (hh : 0 < h)
    (hd : 0 < intercept a h) (hp : Weight m p) (hne : ∀ k, p ≠ corner a k) :
    inner ℝ (supportVec m a h) (lifted h p) < m := by
  have hp' := hp.turns a.f
  have ep := gap_identity a hp' h
  rw [turn_turn] at ep
  unfold lifted
  rw [real_inner_smul_right, inv_mul_eq_div, div_lt_iff₀ (den_pos hh _), ← sub_pos, ep]
  rcases eq_or_lt_of_le hp'.2.1 with hw | hw
  · have hne' : ∀ k, turn a.f p ≠ loc a k := by
      intro k he
      apply hne k
      rw [corner, ← he,turn_turn]
    have hg := gap_strict ha hp' hw.symm hne'
    rw [← hw]
    simpa only [Int.cast_zero,mul_zero,zero_mul,zero_add] using
      (show 0 < h*m*(gap a (turn a.f p) : ℝ) by positivity)
  · have hg := gap_other (p := turn a.f p) ha hw
    exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
end Short.Grid
