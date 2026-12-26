module
public import Erdos931.Grid.Cells.C101To110.GFO108R000To021
public import Erdos931.Grid.Cells.C101To110.GFO108R022To023

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO108
open Finset
noncomputable section

theorem full : (rays 9 3 2).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To021 packed022To023)
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 9) (lead : Col 9),
    WeightCertificate 15 3 3 2 (14/3) (6) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 15) (centeredLabels 3) 3 2
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 15 3 3 2 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO108

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO108.certified
