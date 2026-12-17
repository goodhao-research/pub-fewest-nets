/- Modified by Cyril Regner, Goodhao Research (2026).
   Based on Robert D. Barish, Durer-Counterexample-Lean4, revision 02aa6aaba14b1159a0e1bb9f40023bb4fba7ea71.
   Source: FlatDurer/AllAxes/Proof_ax_cell_z.lean
   Adapted this module for a parameterized stereographic construction.
   Apache License 2.0. See upstream/LICENSE.
-/
module

public import FewestNets.Parametric.PointInj

public section

/-!
# AllAxes: every cell point lies strictly above the tangent plane at the south pole

Corner rows are lattice points (on the unit sphere, `z > -1`) or centre points (`z ≥ -(1 - dd)`);
interior rows are barycentric combinations up to `64 gg` (`PtInj.cellPoint_z`).
-/

set_option linter.unusedSectionVars false

namespace FewestNets
namespace Parametric

open FlatDurer
open FlatDurer.AllAxes
variable [P : AllAxesParams]

/-- Every cell point lies strictly above the tangent plane at the south pole. -/
theorem ax_cell_z_proof : ∀ x ∈ cellIdx, ∀ t, t < 71 → -1 < cellPoint x t 2 :=
  fun _ hx _ ht => PtInj.cellPoint_z hx ht

end Parametric
end FewestNets
