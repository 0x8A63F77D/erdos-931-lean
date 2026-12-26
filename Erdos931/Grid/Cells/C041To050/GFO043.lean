module
public import Erdos931.Grid.Cells.C041To050.GFO043R000To015
public import Erdos931.Grid.Cells.C041To050.GFO043R016To031
public import Erdos931.Grid.Cells.C041To050.GFO043R032To045

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO043
open Finset
noncomputable section

theorem full : (rays 10 3 2).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To015 (all_append _ _ _ packed016To031 packed032To045))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 10) (lead : Col 10),
    WeightCertificate 9 3 3 2 (3) (7/2) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 9) (centeredLabels 3) 3 2
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 9 3 3 2 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO043

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO043.certified
