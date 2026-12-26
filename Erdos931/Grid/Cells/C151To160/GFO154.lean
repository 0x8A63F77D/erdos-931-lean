module
public import Erdos931.Grid.Cells.C151To160.GFO154R000To014
public import Erdos931.Grid.Cells.C151To160.GFO154R015To029
public import Erdos931.Grid.Cells.C151To160.GFO154R030To031

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO154
open Finset
noncomputable section

theorem full : (rays 8 3 1).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To014 (all_append _ _ _ packed015To029 packed030To031))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 8) (lead : Col 8),
    WeightCertificate 18 3 3 1 (7) (9) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 18) (centeredLabels 3) 3 1
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 18 3 3 1 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO154

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO154.certified
