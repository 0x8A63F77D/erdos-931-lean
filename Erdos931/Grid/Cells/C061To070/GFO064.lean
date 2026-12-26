module
public import Erdos931.Grid.Cells.C061To070.GFO064R000To017
public import Erdos931.Grid.Cells.C061To070.GFO064R018To022

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO064
open Finset
noncomputable section

theorem full : (rays 10 4 2).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To017 packed018To022)
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 10) (lead : Col 10),
    WeightCertificate 11 4 4 2 (5/2) (11/3) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 11) (centeredLabels 4) 4 2
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 11 4 4 2 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO064

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO064.certified
