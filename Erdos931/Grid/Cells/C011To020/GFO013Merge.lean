module
public import Erdos931.Grid.Cells.C011To020.GFO013R000To007
public import Erdos931.Grid.Cells.C011To020.GFO013R008To015
public import Erdos931.Grid.Cells.C011To020.GFO013R016To023
public import Erdos931.Grid.Cells.C011To020.GFO013R024To031
public import Erdos931.Grid.Cells.C011To020.GFO013R032To039
public import Erdos931.Grid.Cells.C011To020.GFO013R040To047
public import Erdos931.Grid.Cells.C011To020.GFO013R048To055
public import Erdos931.Grid.Cells.C011To020.GFO013R056To063
public import Erdos931.Grid.Cells.C011To020.GFO013R064To071
public import Erdos931.Grid.Cells.C011To020.GFO013R072To079
public import Erdos931.Grid.Cells.C011To020.GFO013R080To087
public import Erdos931.Grid.Cells.C011To020.GFO013R088To095
public import Erdos931.Grid.Cells.C011To020.GFO013R096To103
public import Erdos931.Grid.Cells.C011To020.GFO013R104To111
public import Erdos931.Grid.Cells.C011To020.GFO013R112To119
public import Erdos931.Grid.Cells.C011To020.GFO013R120To127
public import Erdos931.Grid.Cells.C011To020.GFO013R128To135
public import Erdos931.Grid.Cells.C011To020.GFO013R136To143
public import Erdos931.Grid.Cells.C011To020.GFO013R144To145

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013
open Finset
noncomputable section

theorem full : (rays 16 4 4).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ packed000To007 (all_append _ _ _ packed008To015 (all_append _ _ _ packed016To023 (all_append _ _ _ packed024To031 (all_append _ _ _ packed032To039 (all_append _ _ _ packed040To047 (all_append _ _ _ packed048To055 (all_append _ _ _ packed056To063 (all_append _ _ _ packed064To071 (all_append _ _ _ packed072To079 (all_append _ _ _ packed080To087 (all_append _ _ _ packed088To095 (all_append _ _ _ packed096To103 (all_append _ _ _ packed104To111 (all_append _ _ _ packed112To119 (all_append _ _ _ packed120To127 (all_append _ _ _ packed128To135 (all_append _ _ _ packed136To143 packed144To145))))))))))))))))))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 16) (lead : Col 16),
    WeightCertificate 6 3 4 4 (2) (9/4) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 6) (centeredLabels 3) 4 4
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 6 3 4 4 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.certified
