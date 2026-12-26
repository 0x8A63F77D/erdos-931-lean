module
public import Erdos931.Grid.Cells.C021To030.GFO028R000To018
public import Erdos931.Grid.Cells.C021To030.GFO028R019To037
public import Erdos931.Grid.Cells.C021To030.GFO028R038To045

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO028
open Finset
noncomputable section

theorem full : (rays 10 3 2).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To018 (all_append _ _ _ packed019To037 packed038To045))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 10) (lead : Col 10),
    WeightCertificate 7 3 3 2 (3) (7/2) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 7) (centeredLabels 3) 3 2
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 7 3 3 2 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO028

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO028.certified
