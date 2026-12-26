module
public import Erdos931.Grid.Cells.C051To060.GFO055R000To010
public import Erdos931.Grid.Cells.C051To060.GFO055R011To021
public import Erdos931.Grid.Cells.C051To060.GFO055R022To032
public import Erdos931.Grid.Cells.C051To060.GFO055R033To037

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO055
open Finset
noncomputable section

theorem full : (rays 13 5 3).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ packed000To010 packed011To021) (all_append _ _ _ packed022To032 packed033To037))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 13) (lead : Col 13),
    WeightCertificate 10 4 5 3 (9/4) (10/3) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 10) (centeredLabels 4) 5 3
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 10 4 5 3 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO055

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO055.certified
