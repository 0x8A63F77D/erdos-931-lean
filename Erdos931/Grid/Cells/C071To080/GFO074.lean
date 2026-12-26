module
public import Erdos931.Grid.Cells.C071To080.GFO074R000To013
public import Erdos931.Grid.Cells.C071To080.GFO074R014To025

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO074
open Finset
noncomputable section

theorem full : (rays 8 2 2).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To013 packed014To025)
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 8) (lead : Col 8),
    WeightCertificate 12 4 2 2 (11/4) (4) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 12) (centeredLabels 4) 2 2
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 12 4 2 2 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO074

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO074.certified
