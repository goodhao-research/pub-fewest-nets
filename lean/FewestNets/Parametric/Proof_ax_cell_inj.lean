/- Modified by Cyril Regner, Goodhao Research (2026).
   Based on Robert D. Barish, Durer-Counterexample-Lean4, revision 02aa6aaba14b1159a0e1bb9f40023bb4fba7ea71.
   Source: FlatDurer/AllAxes/Proof_ax_cell_inj.lean
   Adapted this module for a parameterized stereographic construction.
   Apache License 2.0. See upstream/LICENSE.
-/
module

public import FewestNets.Parametric.PointInj

public section

/-!
# AllAxes: injectivity of the template placement in each cell

The legs `cellA1 x`, `cellA2 x` of a cell are independent (Lagrange identity with the two diagonal
functionals of the square), so the placement `y ↦ cenPt + cellL x y` is injective, and the template
rows are distinct (`PtInj.cellPoint_injOn`).
-/

set_option linter.unusedSectionVars false

namespace FewestNets
namespace Parametric

open FlatDurer
open FlatDurer.AllAxes
variable [P : AllAxesParams]

/-- Injectivity of the template placement in each cell. -/
theorem ax_cell_inj_proof (x : CellIdx) (hx : x ∈ cellIdx) :
    ∀ i, i < 71 → ∀ j, j < 71 → cellPoint x i = cellPoint x j → i = j :=
  fun _ hi _ hj h => PtInj.cellPoint_injOn hx hi hj h

end Parametric
end FewestNets
