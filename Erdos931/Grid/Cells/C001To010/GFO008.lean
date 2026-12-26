module
public import Erdos931.Grid.Cells.C001To010.GFO008R000To019
public import Erdos931.Grid.Cells.C001To010.GFO008R020To039
public import Erdos931.Grid.Cells.C001To010.GFO008R040To045

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO008
open Finset
noncomputable section

theorem full : (rays 10 3 2).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To019 (all_append _ _ _ packed020To039 packed040To045))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 10) (lead : Col 10),
    WeightCertificate 5 4 3 2 (4/3) (3/2) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 5) (centeredLabels 4) 3 2
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 5 4 3 2 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO008

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO008.certified
