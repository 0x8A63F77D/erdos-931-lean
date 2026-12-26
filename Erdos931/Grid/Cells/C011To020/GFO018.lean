module
public import Erdos931.Grid.Cells.C011To020.GFO018R000To009
public import Erdos931.Grid.Cells.C011To020.GFO018R010To019
public import Erdos931.Grid.Cells.C011To020.GFO018R020To029
public import Erdos931.Grid.Cells.C011To020.GFO018R030To039
public import Erdos931.Grid.Cells.C011To020.GFO018R040To049
public import Erdos931.Grid.Cells.C011To020.GFO018R050To059
public import Erdos931.Grid.Cells.C011To020.GFO018R060To069
public import Erdos931.Grid.Cells.C011To020.GFO018R070To079
public import Erdos931.Grid.Cells.C011To020.GFO018R080To089
public import Erdos931.Grid.Cells.C011To020.GFO018R090To097

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO018
open Finset
noncomputable section

theorem full : (rays 17 7 3).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ packed000To009 packed010To019) (all_append _ _ _ packed020To029 (all_append _ _ _ packed030To039 packed040To049))) (all_append _ _ _ (all_append _ _ _ packed050To059 packed060To069) (all_append _ _ _ packed070To079 (all_append _ _ _ packed080To089 packed090To097))))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 17) (lead : Col 17),
    WeightCertificate 6 3 7 3 (5/2) (5/2) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 6) (centeredLabels 3) 7 3
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 6 3 7 3 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO018

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO018.certified
