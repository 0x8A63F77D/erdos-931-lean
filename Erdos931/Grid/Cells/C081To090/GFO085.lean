module
public import Erdos931.Grid.Cells.C081To090.GFO085R000To015
public import Erdos931.Grid.Cells.C081To090.GFO085R016To021

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO085
open Finset
noncomputable section

theorem full : (rays 10 3 3).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To015 packed016To021)
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 10) (lead : Col 10),
    WeightCertificate 13 4 3 3 (3) (13/3) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 13) (centeredLabels 4) 3 3
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 13 4 3 3 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO085

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO085.certified
