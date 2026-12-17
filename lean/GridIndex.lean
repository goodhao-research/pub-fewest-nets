/-
Fewest Nets
An oriented triangular subdivision of all four faces, including the seam edges.
Integer barycentric coordinates are shared between charts, even at the corners.
-/
import Base
noncomputable section
open Classical
namespace Short.Grid

structure Node where
  w : ℤ
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

def turn (f : Fin 4) (p : Node) : Node :=
  ![p, ⟨p.x,p.w,p.z,p.y⟩, ⟨p.y,p.z,p.w,p.x⟩, ⟨p.z,p.y,p.x,p.w⟩] f

@[simp] theorem turn_turn (f : Fin 4) (p : Node) : turn f (turn f p) = p := by
  fin_cases f <;> rfl

def Weight (m : ℕ) (p : Node) : Prop :=
  p.w + p.x + p.y + p.z = m ∧ 0 ≤ p.w ∧ 0 ≤ p.x ∧ 0 ≤ p.y ∧ 0 ≤ p.z

lemma Weight.turns {m : ℕ} {p : Node} (h : Weight m p) (f : Fin 4) :
    Weight m (turn f p) := by
  fin_cases f <;> simp [Weight, turn] at * <;> omega

structure Tri where
  f : Fin 4
  x : ℤ
  y : ℤ
  z : ℤ
  s : ℤ
  deriving DecidableEq

def Valid (m : ℕ) (a : Tri) : Prop :=
  a.x + a.y + a.z + a.s = m ∧
    ((a.s = 1 ∧ 0 ≤ a.x ∧ 0 ≤ a.y ∧ 0 ≤ a.z) ∨
     (a.s = -1 ∧ 1 ≤ a.x ∧ 1 ≤ a.y ∧ 1 ≤ a.z))

def loc (a : Tri) (k : Fin 3) : Node :=
  ![⟨0,a.x+a.s,a.y,a.z⟩, ⟨0,a.x,a.y+a.s,a.z⟩, ⟨0,a.x,a.y,a.z+a.s⟩] k

def corner (a : Tri) (k : Fin 3) : Node := turn a.f (loc a k)

variable {m : ℕ} {a b : Tri}

lemma weight_corner (ha : Valid m a) (k : Fin 3) : Weight m (corner a k) := by
  apply Weight.turns
  fin_cases k <;> simp [Weight, loc, Valid] at * <;> omega

abbrev Idx (m : ℕ) := Fin 4 × Fin m × Fin m

/-- Reflect the other half of the square to encode inverted triangles. -/
def tile (i : Idx m) : Tri :=
  let u : ℤ := i.2.1.val
  let v : ℤ := i.2.2.val
  if u+v < m then ⟨i.1,u,v,m-1-u-v,1⟩
  else ⟨i.1,m-u,m-v,1+u+v-m,-1⟩

lemma valid_tile (i : Idx m) : Valid m (tile i) := by
  unfold tile
  dsimp only
  split <;> simp [Valid] <;> omega

lemma tile_inj : Function.Injective (tile (m := m)) := by
  rintro ⟨f, i, j⟩ ⟨g, k, l⟩ h
  simp only [tile] at h
  split at h <;> split at h <;> simp at h
  all_goals
    rcases h with ⟨rfl, h, h', _⟩
    have hi : i = k := by omega
    have hj : j = l := by omega
    simp [hi, hj]

lemma tile_onto (ha : Valid m a) : ∃ i : Idx m, tile i = a := by
  rcases a with ⟨f,x,y,z,s⟩
  simp only [Valid] at ha
  rcases ha.2 with (⟨hs,_,_,_⟩ | ⟨hs,_,_,_⟩)
  · refine ⟨(f, ⟨x.toNat, by omega⟩, ⟨y.toNat, by omega⟩), ?_⟩
    simp only [tile]
    split <;> simp [Tri.mk.injEq] <;> omega
  · refine ⟨(f, ⟨((m : ℤ)-x).toNat, by omega⟩, ⟨((m : ℤ)-y).toNat, by omega⟩), ?_⟩
    simp only [tile]
    split <;> simp [Tri.mk.injEq] <;> omega

lemma idx_card (m : ℕ) : Fintype.card (Idx m) = 4 * m^2 := by
  simp [Idx, pow_two]


/-- No other triangle has all three of its corners in this triangle. -/
lemma unique_tri (ha : Valid m a) (hb : Valid m b)
    (h : ∀ k, ∃ l, corner b k = corner a l) : a = b := by
  have e : ∀ k, (turn a.f (turn b.f (loc b k))).w = 0 := by
    intro k
    obtain ⟨l,hl⟩ := h k
    unfold corner at hl
    rw [hl,turn_turn]
    fin_cases l <;> rfl
  have ef : a.f = b.f := by
    have eu := e 0
    have ev := e 1
    have ew := e 2
    generalize a.f = f at eu ev ew ⊢
    generalize b.f = g at eu ev ew ⊢
    simp only [Valid] at hb
    fin_cases f <;> fin_cases g <;> first | rfl | (simp [turn, loc] at eu ev ew; omega)
  have h' : ∀ k, ∃ l, loc b k = loc a l := by
    intro k
    obtain ⟨l,hl⟩ := h k
    unfold corner at hl
    rw [ef] at hl
    exact ⟨l, by simpa only [turn_turn] using congrArg (turn b.f) hl⟩
  obtain ⟨i, hi⟩ := h' 0
  obtain ⟨j, hj⟩ := h' 1
  obtain ⟨k, hk⟩ := h' 2
  clear h h' e
  rcases a with ⟨af,ax,ay,az,as'⟩
  rcases b with ⟨bf,bx,byy,bz,bs⟩
  simp only [Valid, Tri.mk.injEq] at ha hb ef ⊢
  refine ⟨ef, ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [loc] at hi hj hk <;> omega

def Other (m : ℕ) (a : Tri) (i j : Fin 3) : Prop :=
  ∃ b, Valid m b ∧ a ≠ b ∧ (∃ l, corner a i = corner b l) ∧ (∃ l, corner a j = corner b l)

lemma Other.flip {i j : Fin 3} (h : Other m a i j) : Other m a j i := by
  obtain ⟨c,hc,hne,hi,hj⟩ := h
  exact ⟨c,hc,hne,hj,hi⟩

lemma acrossX (ha : Valid m a) : Other m a 1 2 := by
  rcases a with ⟨f,x,y,z,s⟩
  simp only [Valid] at ha
  by_cases hx : x = 0
  · subst x
    refine ⟨⟨![1,0,3,2] f,0,z,y,s⟩, ?_, ?_, ⟨2, ?_⟩, ⟨1, ?_⟩⟩
    · simp only [Valid]; omega
    · fin_cases f <;> simp
    · fin_cases f <;> rfl
    · fin_cases f <;> rfl
  · refine ⟨⟨f,x,y+s,z+s,-s⟩, ?_, ?_, ⟨2, ?_⟩, ⟨1, ?_⟩⟩
    · simp only [Valid]; omega
    · simp only [ne_eq, Tri.mk.injEq]; omega
    · simp [corner, loc]
    · simp [corner, loc]

lemma acrossY (ha : Valid m a) : Other m a 0 2 := by
  rcases a with ⟨f,x,y,z,s⟩
  simp only [Valid] at ha
  by_cases hy : y = 0
  · subst y
    refine ⟨⟨![2,3,0,1] f,z,0,x,s⟩, ?_, ?_, ⟨2, ?_⟩, ⟨0, ?_⟩⟩
    · simp only [Valid]; omega
    · fin_cases f <;> simp
    · fin_cases f <;> rfl
    · fin_cases f <;> rfl
  · refine ⟨⟨f,x+s,y,z+s,-s⟩, ?_, ?_, ⟨2, ?_⟩, ⟨0, ?_⟩⟩
    · simp only [Valid]; omega
    · simp only [ne_eq, Tri.mk.injEq]; omega
    · simp [corner, loc]
    · simp [corner, loc]

lemma acrossZ (ha : Valid m a) : Other m a 0 1 := by
  rcases a with ⟨f,x,y,z,s⟩
  simp only [Valid] at ha
  by_cases hz : z = 0
  · subst z
    refine ⟨⟨![3,2,1,0] f,y,x,0,s⟩, ?_, ?_, ⟨1, ?_⟩, ⟨0, ?_⟩⟩
    · simp only [Valid]; omega
    · fin_cases f <;> simp
    · fin_cases f <;> rfl
    · fin_cases f <;> rfl
  · refine ⟨⟨f,x+s,y+s,z,-s⟩, ?_, ?_, ⟨1, ?_⟩, ⟨0, ?_⟩⟩
    · simp only [Valid]; omega
    · simp only [ne_eq, Tri.mk.injEq]; omega
    · simp [corner, loc]
    · simp [corner, loc]

theorem neighbour (ha : Valid m a) (i j : Fin 3) (hne : i ≠ j) : Other m a i j := by
  fin_cases i <;> fin_cases j <;> first
  | exact (hne rfl).elim
  | exact acrossX ha
  | exact acrossY ha
  | exact acrossZ ha
  | exact (acrossX ha).flip
  | exact (acrossY ha).flip
  | exact (acrossZ ha).flip

end Short.Grid
