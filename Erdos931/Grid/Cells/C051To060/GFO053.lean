module
public import Erdos931.Grid.Cells.C051To060.GFO053R000To013
public import Erdos931.Grid.Cells.C051To060.GFO053R014To027
public import Erdos931.Grid.Cells.C051To060.GFO053R028To038

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO053
open Finset
noncomputable section

theorem full : (rays 12 4 3).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To013 (all_append _ _ _ packed014To027 packed028To038))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 12) (lead : Col 12),
    WeightCertificate 10 3 4 3 (3) (4) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 10) (centeredLabels 3) 4 3
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 10 3 4 3 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO053

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO053.certified
