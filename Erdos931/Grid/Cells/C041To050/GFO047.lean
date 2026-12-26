module
public import Erdos931.Grid.Cells.C041To050.GFO047R000To020
public import Erdos931.Grid.Cells.C041To050.GFO047R021To023

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO047
open Finset
noncomputable section

theorem full : (rays 9 3 2).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To020 packed021To023)
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 9) (lead : Col 9),
    WeightCertificate 9 4 3 2 (2) (3) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 9) (centeredLabels 4) 3 2
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 9 4 3 2 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO047

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO047.certified
