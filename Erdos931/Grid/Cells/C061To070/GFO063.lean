module
public import Erdos931.Grid.Cells.C061To070.GFO063R000To009
public import Erdos931.Grid.Cells.C061To070.GFO063R010To019
public import Erdos931.Grid.Cells.C061To070.GFO063R020To029
public import Erdos931.Grid.Cells.C061To070.GFO063R030To039
public import Erdos931.Grid.Cells.C061To070.GFO063R040To049
public import Erdos931.Grid.Cells.C061To070.GFO063R050To059
public import Erdos931.Grid.Cells.C061To070.GFO063R060To063

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO063
open Finset
noncomputable section

theorem full : (rays 14 5 3).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ packed000To009 (all_append _ _ _ packed010To019 packed020To029)) (all_append _ _ _ (all_append _ _ _ packed030To039 packed040To049) (all_append _ _ _ packed050To059 packed060To063)))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 14) (lead : Col 14),
    WeightCertificate 11 3 5 3 (4) (11/2) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 11) (centeredLabels 3) 5 3
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 11 3 5 3 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO063

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO063.certified
