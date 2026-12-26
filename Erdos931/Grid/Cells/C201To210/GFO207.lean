module
public import Erdos931.Grid.Cells.C201To210.GFO207R000To015
public import Erdos931.Grid.Cells.C201To210.GFO207R016To022

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO207
open Finset
noncomputable section

theorem full : (rays 10 4 2).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To015 packed016To022)
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 10) (lead : Col 10),
    WeightCertificate 21 3 4 2 (20/3) (9) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 21) (centeredLabels 3) 4 2
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 21 3 4 2 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO207

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO207.certified
