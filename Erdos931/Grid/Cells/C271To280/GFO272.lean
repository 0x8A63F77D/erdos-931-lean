module
public import Erdos931.Grid.Cells.C271To280.GFO272R000To004
public import Erdos931.Grid.Cells.C271To280.GFO272R005To010

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO272
open Finset
noncomputable section

theorem full : (rays 8 3 2).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To004 packed005To010)
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 8) (lead : Col 8),
    WeightCertificate 24 4 3 2 (23/4) (8) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 24) (centeredLabels 4) 3 2
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 24 4 3 2 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO272

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO272.certified
