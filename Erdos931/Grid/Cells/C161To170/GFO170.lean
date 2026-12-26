module
public import Erdos931.Grid.Cells.C161To170.GFO170R000To016
public import Erdos931.Grid.Cells.C161To170.GFO170R017To022

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO170
open Finset
noncomputable section

theorem full : (rays 10 4 2).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To016 packed017To022)
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 10) (lead : Col 10),
    WeightCertificate 19 3 4 2 (6) (8) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 19) (centeredLabels 3) 4 2
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 19 3 4 2 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO170

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO170.certified
