/-
Fewest Nets
Interfaces between the proofs. No geometric existence is assumed by the final result.
-/
import FlatDurer.AllAxes.Robust
import FlatDurer.AllAxes.FaceList

noncomputable section
open Classical FlatDurer FlatDurer.AllAxes
namespace Short

def RatPt (x : E3) : Prop := ∀ j, ∃ q : ℚ, x j = (q : ℝ)
def rim {I : Type} (v : I → Fin 3 → E3) (i : I) : Finset E3 :=
  {v i 0, v i 1, v i 2}

def baseN {I : Type} (v : I → Fin 3 → E3) (i : I) : E3 :=
  crossE (v i 1 - v i 0) (v i 2 - v i 0)

structure Frame {I : Type} (v : I → Fin 3 → E3) : Prop where
  rat : ∀ i j, RatPt (v i j)
  orient : ∀ i, 0 < inner ℝ (baseN v i) (v i 0)
  strict : ∀ i j k, v j k ∉ rim v i →
    inner ℝ (baseN v i) (v j k) < inner ℝ (baseN v i) (v i 0)
  gram : ∀ i, ∃ σ : ℝ, 0 < σ ∧
    let a := v i 1 - v i 0
    let b := v i 2 - v i 0
    |inner ℝ a a - σ ^ 2| ≤ εA * σ ^ 2 ∧
    |inner ℝ b b - σ ^ 2| ≤ εA * σ ^ 2 ∧
    |inner ℝ a b| ≤ εA * σ ^ 2
  distinct : ∀ i j, i ≠ j → ∃ k, v j k ∉ rim v i
  adj : ∀ i, ∀ x ∈ rim v i, ∀ y ∈ rim v i, x ≠ y →
    ∃ j, j ≠ i ∧ x ∈ rim v j ∧ y ∈ rim v j

def Supported (S T : Finset E3) : Prop :=
  ∃ n : E3, (∀ y ∈ T, inner ℝ n y = 1) ∧ (∀ y ∈ S, y ∉ T → inner ℝ n y < 1)

def Closed (F : Finset (Finset E3)) : Prop :=
  ∀ T ∈ F, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ U ∈ F, U ≠ T ∧ x ∈ U ∧ y ∈ U

def vertices {I : Type} [Fintype I] (q : I → ℕ → E3) : Finset E3 :=
  Finset.univ.biUnion fun i => (Finset.range 71).image (q i)

structure Decor {I : Type} [Fintype I] (v : I → Fin 3 → E3) (q : I → ℕ → E3) : Prop where
  rat : ∀ i t, t < 71 → RatPt (q i t)
  corners : ∀ i (k : Fin 3), q i k.val = v i k
  inj : ∀ i, ∀ t, t < 71 → ∀ u, u < 71 → q i t = q i u → t = u
  privatePt : ∀ i j, i ≠ j → ∀ t, 3 ≤ t → t < 71 → ∀ u, u < 71 → q i t ≠ q j u
  good : ∀ i, ∃ o L, q i = cellPt o L ∧ GoodCellMap L εA τA
  support : ∀ i f, f ∈ templateFaces → Supported (vertices q) (genCellFaceSet (q i) f)
end Short
