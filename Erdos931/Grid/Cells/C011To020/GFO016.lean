module
public import Erdos931.Grid.Cells.C011To020.GFO016R000To008
public import Erdos931.Grid.Cells.C011To020.GFO016R009To017
public import Erdos931.Grid.Cells.C011To020.GFO016R018To026
public import Erdos931.Grid.Cells.C011To020.GFO016R027To035
public import Erdos931.Grid.Cells.C011To020.GFO016R036To044
public import Erdos931.Grid.Cells.C011To020.GFO016R045To053
public import Erdos931.Grid.Cells.C011To020.GFO016R054To062
public import Erdos931.Grid.Cells.C011To020.GFO016R063To071
public import Erdos931.Grid.Cells.C011To020.GFO016R072To080
public import Erdos931.Grid.Cells.C011To020.GFO016R081To089
public import Erdos931.Grid.Cells.C011To020.GFO016R090To098
public import Erdos931.Grid.Cells.C011To020.GFO016R099To104

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO016
open Finset
noncomputable section

theorem full : (rays 14 4 3).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ packed000To008 (all_append _ _ _ packed009To017 packed018To026)) (all_append _ _ _ packed027To035 (all_append _ _ _ packed036To044 packed045To053))) (all_append _ _ _ (all_append _ _ _ packed054To062 (all_append _ _ _ packed063To071 packed072To080)) (all_append _ _ _ packed081To089 (all_append _ _ _ packed090To098 packed099To104))))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 14) (lead : Col 14),
    WeightCertificate 6 3 4 3 (7/3) (7/3) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 6) (centeredLabels 3) 4 3
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 6 3 4 3 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO016

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO016.certified
