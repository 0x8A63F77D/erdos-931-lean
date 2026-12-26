module
public import Erdos931.Grid.Cells.C001To010.GFO007R000To019
public import Erdos931.Grid.Cells.C001To010.GFO007R020To039
public import Erdos931.Grid.Cells.C001To010.GFO007R040To040

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO007
open Finset
noncomputable section

theorem full : (rays 11 3 3).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To019 (all_append _ _ _ packed020To039 packed040To040))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 11) (lead : Col 11),
    WeightCertificate 5 4 3 3 (4/3) (4/3) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 5) (centeredLabels 4) 3 3
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 5 4 3 3 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO007

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO007.certified
