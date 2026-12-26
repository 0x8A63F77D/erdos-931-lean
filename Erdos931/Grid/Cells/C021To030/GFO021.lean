module
public import Erdos931.Grid.Cells.C021To030.GFO021R000To015
public import Erdos931.Grid.Cells.C021To030.GFO021R016To031
public import Erdos931.Grid.Cells.C021To030.GFO021R032To045

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO021
open Finset
noncomputable section

theorem full : (rays 10 2 3).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To015 (all_append _ _ _ packed016To031 packed032To045))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 10) (lead : Col 10),
    WeightCertificate 6 4 2 3 (3/2) (3/2) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 6) (centeredLabels 4) 2 3
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 6 4 2 3 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO021

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO021.certified
