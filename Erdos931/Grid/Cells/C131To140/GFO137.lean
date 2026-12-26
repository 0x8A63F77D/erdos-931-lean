module
public import Erdos931.Grid.Cells.C131To140.GFO137R000To019
public import Erdos931.Grid.Cells.C131To140.GFO137R020To022

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO137
open Finset
noncomputable section

theorem full : (rays 10 4 2).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To019 packed020To022)
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 10) (lead : Col 10),
    WeightCertificate 17 3 4 2 (16/3) (7) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 17) (centeredLabels 3) 4 2
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 17 3 4 2 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO137

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO137.certified
