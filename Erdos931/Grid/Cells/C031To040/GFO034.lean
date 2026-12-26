module
public import Erdos931.Grid.Cells.C031To040.GFO034R000To008
public import Erdos931.Grid.Cells.C031To040.GFO034R009To017
public import Erdos931.Grid.Cells.C031To040.GFO034R018To026
public import Erdos931.Grid.Cells.C031To040.GFO034R027To035
public import Erdos931.Grid.Cells.C031To040.GFO034R036To044
public import Erdos931.Grid.Cells.C031To040.GFO034R045To053
public import Erdos931.Grid.Cells.C031To040.GFO034R054To062
public import Erdos931.Grid.Cells.C031To040.GFO034R063To069

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO034
open Finset
noncomputable section

theorem full : (rays 12 3 3).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ packed000To008 packed009To017) (all_append _ _ _ packed018To026 packed027To035)) (all_append _ _ _ (all_append _ _ _ packed036To044 packed045To053) (all_append _ _ _ packed054To062 packed063To069)))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 12) (lead : Col 12),
    WeightCertificate 8 3 3 3 (7/3) (3) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 8) (centeredLabels 3) 3 3
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 8 3 3 3 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO034

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO034.certified
