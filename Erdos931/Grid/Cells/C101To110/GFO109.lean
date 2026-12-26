module
public import Erdos931.Grid.Cells.C101To110.GFO109R000To017
public import Erdos931.Grid.Cells.C101To110.GFO109R018To031

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO109
open Finset
noncomputable section

theorem full : (rays 8 3 1).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To017 packed018To031)
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 8) (lead : Col 8),
    WeightCertificate 15 3 3 1 (6) (15/2) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 15) (centeredLabels 3) 3 1
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 15 3 3 1 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO109

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO109.certified
