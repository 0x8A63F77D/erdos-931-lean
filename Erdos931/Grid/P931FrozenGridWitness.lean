module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderNumericWeights
public import Erdos931.Grid.FrozenGridCoverageData

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Polynomial Finset Conjectures.Erdos.P931
open Conjectures.Erdos.P931.GeneralFirstOrder

/-- The exact remaining task for each frozen arithmetic row: bind its
parameters and cell to one verified weight certificate and rational
Taylor witness. No map hypothesis is hidden in the row interface. -/
def FrozenGridWitness (c : FrozenGridCell) : Prop :=
  ∃ (N : ℕ) (cols : Fin N→Col c.n) (top : Col c.n),
      WeightCertificate c.k c.l c.A c.B c.left c.right cols top ∧
      ∃ w : Fin N→ℚ, TaylorOK (centeredLabels c.k) (centeredLabels c.l) c.A c.B
        (withTop univ) (plus 1 w) (plus top cols)

end P931.UpstreamCurve
