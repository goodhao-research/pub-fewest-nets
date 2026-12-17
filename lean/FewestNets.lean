module

public import FewestNets.MultiNet
public import FewestNets.AxSolidBound
public import FewestNets.InfiniteFamily

public section

/-!
# FewestNets — Master Entry Point (GFALOP Open Problem 22.1)

Bundles:
1. `FewestNets.MultiNet`: `p`-piece edge unfolding definitions (`IsMultiNet`, `HasMultiNet`),
   compatibility `HasMultiNet F 1 ↔ ∃ φ, IsNet F φ`, finite-graph bound `|V| ≤ |E| + |π₀|`,
   and the general quotient-graph multi-net lower bound `2 * C + 1 ≤ |E| + p`.
2. `FewestNets.AxSolidBound`: unconditional lower bound on Barish's exact `axSolid`:
   `2 · 2¹⁸⁴ - 2⁹³ + 1 ≤ p` and `(faces axSolid).card ≤ 275 * p`.
3. `FewestNets.InfiniteFamily`: full parametric convex family `P_N` (`∀ N ≥ 2⁹¹`),
   resolving GFALOP Open Problem 22.1 asymptotically to `Θ(F)` (`open_problem_22_1_asymptotic_linear`,
   `open_problem_22_1_sharp_slope_274`).
-/

namespace FewestNets

/-- Master summary theorem combining Barish's exact `axSolid` lower bound and the infinite
rational convex polyhedron family resolving Open Problem 22.1 to `Θ(F)` with limiting lower slope `1/274`. -/
theorem fewest_nets_master_bundle :
    (∀ p : ℕ, HasMultiNet (FlatDurer.faces FlatDurer.AllAxes.axSolid) p →
      2 * 2 ^ 184 - 2 ^ 93 + 1 ≤ p ∧
      (FlatDurer.faces FlatDurer.AllAxes.axSolid).card ≤ 275 * p) ∧
    (∀ F₀ : ℕ, ∃ S : Finset FlatDurer.E3,
      FlatDurer.IsTriangulatedPolytope S ∧
      (∀ v ∈ S, ∀ i, ∃ q : ℚ, v i = (q : ℝ)) ∧
      F₀ ≤ (FlatDurer.faces S).card ∧
      ∀ p : ℕ, HasMultiNet (FlatDurer.faces S) p → (FlatDurer.faces S).card ≤ 275 * p) ∧
    (∀ a b : ℕ, 274 * a < b → ∀ F₀ : ℕ, ∃ S : Finset FlatDurer.E3,
      FlatDurer.IsTriangulatedPolytope S ∧
      (∀ v ∈ S, ∀ i, ∃ q : ℚ, v i = (q : ℝ)) ∧
      F₀ ≤ (FlatDurer.faces S).card ∧
      ∀ p : ℕ, HasMultiNet (FlatDurer.faces S) p → a * (FlatDurer.faces S).card ≤ b * p) :=
  ⟨fun _ hp => ⟨axSolid_fewest_nets_lower_bound hp, axSolid_linear_in_faces hp⟩,
   Infinite.open_problem_22_1_asymptotic_linear,
   Infinite.open_problem_22_1_sharp_slope_274⟩

end FewestNets
