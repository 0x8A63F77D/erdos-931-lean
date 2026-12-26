module
public import Erdos931.Grid.Cells.C091To100.GFO097R000To013
public import Erdos931.Grid.Cells.C091To100.GFO097R014To021

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO097
open Finset
noncomputable section

theorem full : (rays 10 3 3).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To013 packed014To021)
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 10) (lead : Col 10),
    WeightCertificate 14 4 3 3 (13/4) (14/3) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 14) (centeredLabels 4) 3 3
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 14 4 3 3 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO097

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO097.certified
