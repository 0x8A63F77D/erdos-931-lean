module
public import Erdos931.Grid.Cells.C001To010.GFO009R000To021
public import Erdos931.Grid.Cells.C001To010.GFO009R022To042

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO009
open Finset
noncomputable section

theorem full : (rays 12 5 2).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To021 packed022To042)
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 12) (lead : Col 12),
    WeightCertificate 5 4 5 2 (3/2) (3/2) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 5) (centeredLabels 4) 5 2
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 5 4 5 2 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO009

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO009.certified
