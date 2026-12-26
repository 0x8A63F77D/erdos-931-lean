module
public import Erdos931.Grid.Cells.C071To080.GFO072R000To010
public import Erdos931.Grid.Cells.C071To080.GFO072R011To021
public import Erdos931.Grid.Cells.C071To080.GFO072R022To032
public import Erdos931.Grid.Cells.C071To080.GFO072R033To038

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO072
open Finset
noncomputable section

theorem full : (rays 12 4 3).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ packed000To010 packed011To021) (all_append _ _ _ packed022To032 packed033To038))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 12) (lead : Col 12),
    WeightCertificate 12 3 4 3 (11/3) (5) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 12) (centeredLabels 3) 4 3
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 12 3 4 3 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO072

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO072.certified
