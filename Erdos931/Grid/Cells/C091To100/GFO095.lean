module
public import Erdos931.Grid.Cells.C091To100.GFO095R000To012
public import Erdos931.Grid.Cells.C091To100.GFO095R013To025
public import Erdos931.Grid.Cells.C091To100.GFO095R026To038

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO095
open Finset
noncomputable section

theorem full : (rays 12 4 3).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To012 (all_append _ _ _ packed013To025 packed026To038))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 12) (lead : Col 12),
    WeightCertificate 14 3 4 3 (13/3) (6) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 14) (centeredLabels 3) 4 3
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 14 3 4 3 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO095

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO095.certified
