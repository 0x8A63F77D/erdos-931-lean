module
public import Erdos931.Grid.Cells.C011To020.GFO014R000To008
public import Erdos931.Grid.Cells.C011To020.GFO014R009To017
public import Erdos931.Grid.Cells.C011To020.GFO014R018To026
public import Erdos931.Grid.Cells.C011To020.GFO014R027To035
public import Erdos931.Grid.Cells.C011To020.GFO014R036To044
public import Erdos931.Grid.Cells.C011To020.GFO014R045To053
public import Erdos931.Grid.Cells.C011To020.GFO014R054To062
public import Erdos931.Grid.Cells.C011To020.GFO014R063To071
public import Erdos931.Grid.Cells.C011To020.GFO014R072To080
public import Erdos931.Grid.Cells.C011To020.GFO014R081To089
public import Erdos931.Grid.Cells.C011To020.GFO014R090To098
public import Erdos931.Grid.Cells.C011To020.GFO014R099To100

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO014
open Finset
noncomputable section

theorem full : (rays 15 5 3).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ packed000To008 (all_append _ _ _ packed009To017 packed018To026)) (all_append _ _ _ packed027To035 (all_append _ _ _ packed036To044 packed045To053))) (all_append _ _ _ (all_append _ _ _ packed054To062 (all_append _ _ _ packed063To071 packed072To080)) (all_append _ _ _ packed081To089 (all_append _ _ _ packed090To098 packed099To100))))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 15) (lead : Col 15),
    WeightCertificate 6 3 5 3 (9/4) (9/4) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 6) (centeredLabels 3) 5 3
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 6 3 5 3 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO014

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO014.certified
