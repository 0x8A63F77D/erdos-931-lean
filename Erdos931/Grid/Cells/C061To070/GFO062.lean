module
public import Erdos931.Grid.Cells.C061To070.GFO062R000To023
public import Erdos931.Grid.Cells.C061To070.GFO062R024To025

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO062
open Finset
noncomputable section

theorem full : (rays 8 2 2).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To023 packed024To025)
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 8) (lead : Col 8),
    WeightCertificate 11 3 2 2 (10/3) (4) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 11) (centeredLabels 3) 2 2
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 11 3 2 2 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO062

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO062.certified
