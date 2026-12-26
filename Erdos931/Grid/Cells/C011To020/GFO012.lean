module
public import Erdos931.Grid.Cells.C011To020.GFO012R000To009
public import Erdos931.Grid.Cells.C011To020.GFO012R010To019
public import Erdos931.Grid.Cells.C011To020.GFO012R020To029
public import Erdos931.Grid.Cells.C011To020.GFO012R030To039
public import Erdos931.Grid.Cells.C011To020.GFO012R040To049
public import Erdos931.Grid.Cells.C011To020.GFO012R050To059
public import Erdos931.Grid.Cells.C011To020.GFO012R060To069
public import Erdos931.Grid.Cells.C011To020.GFO012R070To079
public import Erdos931.Grid.Cells.C011To020.GFO012R080To089
public import Erdos931.Grid.Cells.C011To020.GFO012R090To099
public import Erdos931.Grid.Cells.C011To020.GFO012R100To104

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012
open Finset
noncomputable section

theorem full : (rays 14 3 4).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ packed000To009 packed010To019) (all_append _ _ _ packed020To029 (all_append _ _ _ packed030To039 packed040To049))) (all_append _ _ _ (all_append _ _ _ packed050To059 (all_append _ _ _ packed060To069 packed070To079)) (all_append _ _ _ packed080To089 (all_append _ _ _ packed090To099 packed100To104))))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 14) (lead : Col 14),
    WeightCertificate 6 3 3 4 (5/3) (2) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 6) (centeredLabels 3) 3 4
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 6 3 3 4 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012.certified
