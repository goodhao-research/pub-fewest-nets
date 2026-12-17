/- Fewest Nets. Quantifiers matter: the budget n is arbitrary, not a square. -/
import Transfer
import Mathlib.Data.Nat.Sqrt

open Classical FlatDurer FlatDurer.AllAxes FewestNets
noncomputable section
namespace Short

/-- The elementary upper bound also shows that the lower bounds are not vacuous. -/
theorem one_per_face (S : Finset E3) : HasMultiNet (faces S) (faces S).card := by
  let F := faces S
  let e : Fin F.card ≃ {T // T ∈ F} := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let P (i : Fin F.card) : Finset (Finset E3) := {(e i).val}
  have ht (i : Fin F.card) : ∃ φ, IsNet (P i) φ := by
    have unique (A : Finset E3) (ha : A ∈ P i) : A = (e i).val := Finset.mem_singleton.mp ha
    have hc (T : Finset E3) (hT : T ∈ P i) : T.card = 3 := by
      rw [unique T hT]
      exact (show IsFace S (e i).val from (Finset.mem_filter.mp (e i).property).2).2.1
    obtain ⟨φ,hd,hn⟩ := exists_connected_development_of_adjacent (P i) hc (by
      intro A ha B hb
      rw [unique A ha,unique B hb])
    refine ⟨φ,hd,hn,?_⟩
    rintro ⟨A,ha,B,hb,hne,_⟩
    exact hne ((unique A ha).trans (unique B hb).symm)
  choose φ hφ using ht
  refine ⟨P,φ,?_,?_,?_,hφ⟩
  · intro i T ht'
    exact Finset.mem_singleton.mp ht' ▸ (e i).property
  · intro i j ne
    exact Finset.disjoint_left.mpr fun _ hi hj =>
      ne (e.injective (Subtype.ext ((Finset.mem_singleton.mp hi).symm.trans (Finset.mem_singleton.mp hj))))
  · intro T hT
    obtain ⟨i,hi⟩ := e.surjective ⟨T,hT⟩
    exact ⟨i,Finset.mem_singleton.mpr (congrArg Subtype.val hi).symm⟩

/-- A uniform budget for all triangulated convex polytopes with at most n faces. -/
def Budget (n r : ℕ) : Prop :=
  ∀ S : Finset E3, IsTriangulatedPolytope S → (faces S).card ≤ n →
    ∃ p ≤ r, HasMultiNet (faces S) p

theorem budget_exists (n : ℕ) : ∃ r, Budget n r :=
  ⟨n, fun S _ h => ⟨_,h,one_per_face S⟩⟩

def K (n : ℕ) : ℕ := Nat.find (budget_exists n)

theorem K_upper (n : ℕ) : K n ≤ n :=
  Nat.find_min' (budget_exists n) (fun S _ h => ⟨_,h,one_per_face S⟩)

theorem K_lower (n m : ℕ) (hm : 0 < m) (h : 548 * m^2 ≤ n) : 2 * m^2 ≤ K n := by
  obtain ⟨S,tri,_,hc,hurts⟩ := tetrahedral_family m hm
  obtain ⟨p,hp,net⟩ := Nat.find_spec (budget_exists n) S tri (hc.trans_le h)
  exact (hurts p net).1.trans hp

theorem gap (n m : ℕ) (hn : 548 * m^2 ≤ n) :
    ∃ k : ℕ, m ≤ k ∧ 548*k^2 ≤ n ∧ n < 548*(k+1)^2 := by
  have pos : 0 < (548 : ℕ) := by decide
  refine ⟨Nat.sqrt (n / 548), Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le pos).mpr ?_), ?_, ?_⟩
  · simpa [Nat.mul_comm] using hn
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le pos).mp (Nat.sqrt_le' _)
  · rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_sqrt' _)

/-- An explicit pair of linear bounds at every integer budget from 548 onwards. -/
theorem linear (n : ℕ) (hn : 548 ≤ n) : n < 1096*K n ∧ K n ≤ n := by
  obtain ⟨k,hk,lo,hi⟩ := gap n 1 (by simpa using hn)
  have hl := K_lower n k hk lo
  have inc : (k+1)^2 ≤ (2*k)^2 := Nat.pow_le_pow_left (by omega) _
  rw [mul_pow] at inc
  exact ⟨by omega, K_upper n⟩

/-- Every rational slope below 1/274 works eventually, for every sufficiently
    large budget. This is not a claim that the optimal constant is 1/274. -/
theorem eventual_slope (a b : ℕ) (hab : 274*a < b) (n : ℕ)
    (hn : 548 * (3*(274*a)+1)^2 ≤ n) : a*n ≤ b*K n := by
  obtain ⟨k,hk,lo,hi⟩ := gap n _ hn
  have hpos : 0 < k := by omega
  have bridge : 274*a * (2*k+1) ≤ k^2 := by
    calc
      _ ≤ 274*a * (3*k) := Nat.mul_le_mul_left _ (by omega)
      _ = 3*(274*a)*k := by ring
      _ ≤ k*k := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  calc
    _ ≤ a * (548*(k+1)^2) := Nat.mul_le_mul_left _ hi.le
    _ = 2 * (274*a*k^2 + 274*a*(2*k+1)) := by ring
    _ ≤ 2 * (274*a*k^2 + k^2) := by gcongr
    _ = (274*a+1)*(2*k^2) := by ring
    _ ≤ _ := Nat.mul_le_mul hab (K_lower n k hpos lo)

end Short
