module
public import Erdos931.Grid.Cells.C001To010.GFO006R000To008
public import Erdos931.Grid.Cells.C001To010.GFO006R009To017
public import Erdos931.Grid.Cells.C001To010.GFO006R018To026
public import Erdos931.Grid.Cells.C001To010.GFO006R027To035
public import Erdos931.Grid.Cells.C001To010.GFO006R036To044
public import Erdos931.Grid.Cells.C001To010.GFO006R045To053
public import Erdos931.Grid.Cells.C001To010.GFO006R054To062
public import Erdos931.Grid.Cells.C001To010.GFO006R063To071
public import Erdos931.Grid.Cells.C001To010.GFO006R072To080
public import Erdos931.Grid.Cells.C001To010.GFO006R081To089
public import Erdos931.Grid.Cells.C001To010.GFO006R090To098
public import Erdos931.Grid.Cells.C001To010.GFO006R099To104

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006
open Finset
noncomputable section

theorem full : (rays 14 3 4).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ packed000To008 (all_append _ _ _ packed009To017 packed018To026)) (all_append _ _ _ packed027To035 (all_append _ _ _ packed036To044 packed045To053))) (all_append _ _ _ (all_append _ _ _ packed054To062 (all_append _ _ _ packed063To071 packed072To080)) (all_append _ _ _ packed081To089 (all_append _ _ _ packed090To098 packed099To104))))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 14) (lead : Col 14),
    WeightCertificate 5 4 3 4 (1) (4/3) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 5) (centeredLabels 4) 3 4
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 5 4 3 4 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006.certified
