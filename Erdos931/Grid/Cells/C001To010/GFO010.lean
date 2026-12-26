module
public import Erdos931.Grid.Cells.C001To010.GFO010R000To030
public import Erdos931.Grid.Cells.C001To010.GFO010R031To031

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO010
open Finset
noncomputable section

theorem full : (rays 8 3 1).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To030 packed031To031)
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 8) (lead : Col 8),
    WeightCertificate 5 4 3 1 (3/2) (5/3) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 5) (centeredLabels 4) 3 1
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 5 4 3 1 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO010

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO010.certified
