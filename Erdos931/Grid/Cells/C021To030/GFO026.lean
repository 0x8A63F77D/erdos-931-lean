module
public import Erdos931.Grid.Cells.C021To030.GFO026R000To011
public import Erdos931.Grid.Cells.C021To030.GFO026R012To023
public import Erdos931.Grid.Cells.C021To030.GFO026R024To035
public import Erdos931.Grid.Cells.C021To030.GFO026R036To047
public import Erdos931.Grid.Cells.C021To030.GFO026R048To059
public import Erdos931.Grid.Cells.C021To030.GFO026R060To065

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO026
open Finset
noncomputable section

theorem full : (rays 13 4 3).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ packed000To011 (all_append _ _ _ packed012To023 packed024To035)) (all_append _ _ _ packed036To047 (all_append _ _ _ packed048To059 packed060To065)))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 13) (lead : Col 13),
    WeightCertificate 7 3 4 3 (5/2) (5/2) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 7) (centeredLabels 3) 4 3
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 7 3 4 3 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO026

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO026.certified
