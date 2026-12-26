module
public import Erdos931.Grid.Cells.C001To010.GFO003R000To017
public import Erdos931.Grid.Cells.C001To010.GFO003R018To035
public import Erdos931.Grid.Cells.C001To010.GFO003R036To053
public import Erdos931.Grid.Cells.C001To010.GFO003R054To062

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO003
open Finset
noncomputable section

theorem full : (rays 15 6 3).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ packed000To017 packed018To035) (all_append _ _ _ packed036To053 packed054To062))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 15) (lead : Col 15),
    WeightCertificate 4 4 6 3 (7/6) (5/4) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 4) (centeredLabels 4) 6 3
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 4 4 6 3 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO003

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO003.certified
