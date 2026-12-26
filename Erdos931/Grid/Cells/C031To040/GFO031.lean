module
public import Erdos931.Grid.Cells.C031To040.GFO031R000To021
public import Erdos931.Grid.Cells.C031To040.GFO031R022To023

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO031
open Finset
noncomputable section

theorem full : (rays 9 3 2).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To021 packed022To023)
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 9) (lead : Col 9),
    WeightCertificate 7 5 3 2 (6/5) (7/4) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 7) (centeredLabels 5) 3 2
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 7 5 3 2 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO031

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO031.certified
