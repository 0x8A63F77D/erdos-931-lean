module
public import Erdos931.Grid.Cells.C011To020.GFO017R000To010
public import Erdos931.Grid.Cells.C011To020.GFO017R011To021
public import Erdos931.Grid.Cells.C011To020.GFO017R022To032
public import Erdos931.Grid.Cells.C011To020.GFO017R033To043
public import Erdos931.Grid.Cells.C011To020.GFO017R044To054
public import Erdos931.Grid.Cells.C011To020.GFO017R055To065
public import Erdos931.Grid.Cells.C011To020.GFO017R066To076
public import Erdos931.Grid.Cells.C011To020.GFO017R077To087
public import Erdos931.Grid.Cells.C011To020.GFO017R088To098
public import Erdos931.Grid.Cells.C011To020.GFO017R099To100

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017
open Finset
noncomputable section

theorem full : (rays 15 5 3).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ packed000To010 packed011To021) (all_append _ _ _ packed022To032 (all_append _ _ _ packed033To043 packed044To054))) (all_append _ _ _ (all_append _ _ _ packed055To065 packed066To076) (all_append _ _ _ packed077To087 (all_append _ _ _ packed088To098 packed099To100))))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 15) (lead : Col 15),
    WeightCertificate 6 3 5 3 (7/3) (5/2) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 6) (centeredLabels 3) 5 3
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 6 3 5 3 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017.certified
