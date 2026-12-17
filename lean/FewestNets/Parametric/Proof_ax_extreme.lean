/- Modified by Cyril Regner, Goodhao Research (2026).
   Based on Robert D. Barish, Durer-Counterexample-Lean4, revision 02aa6aaba14b1159a0e1bb9f40023bb4fba7ea71.
   Source: FlatDurer/AllAxes/Proof_ax_extreme.lean
   Adapted this module for a parameterized stereographic construction.
   Apache License 2.0. See upstream/LICENSE.
-/
module

public import FewestNets.Parametric.ExtremeOf
public import FewestNets.Parametric.Proof_ax_isFace_cells
public import FewestNets.Parametric.Proof_ax_cell_inj

public section

/-! # `ax_extreme` from the face and injectivity facts -/

set_option linter.unusedSectionVars false

namespace FewestNets
namespace Parametric

open FlatDurer
open FlatDurer.AllAxes
variable [P : AllAxesParams]

theorem ax_extreme_proof : ∀ p ∈ axSolid, p ∈ (convexHull ℝ (axSolid : Set E3)).extremePoints ℝ :=
  ax_extreme_of ax_isFace_cells_proof ax_cell_inj_proof

end Parametric
end FewestNets
