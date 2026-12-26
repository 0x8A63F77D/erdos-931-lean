module
public import Erdos931.Grid.Cells.C021To030.GFO027R000To007
public import Erdos931.Grid.Cells.C021To030.GFO027R008To015
public import Erdos931.Grid.Cells.C021To030.GFO027R016To023
public import Erdos931.Grid.Cells.C021To030.GFO027R024To031
public import Erdos931.Grid.Cells.C021To030.GFO027R032To039
public import Erdos931.Grid.Cells.C021To030.GFO027R040To047
public import Erdos931.Grid.Cells.C021To030.GFO027R048To055
public import Erdos931.Grid.Cells.C021To030.GFO027R056To063
public import Erdos931.Grid.Cells.C021To030.GFO027R064To071
public import Erdos931.Grid.Cells.C021To030.GFO027R072To079
public import Erdos931.Grid.Cells.C021To030.GFO027R080To087
public import Erdos931.Grid.Cells.C021To030.GFO027R088To095
public import Erdos931.Grid.Cells.C021To030.GFO027R096To103
public import Erdos931.Grid.Cells.C021To030.GFO027R104To111
public import Erdos931.Grid.Cells.C021To030.GFO027R112To119

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO027
open Finset
noncomputable section

theorem full : (rays 13 4 2).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ packed000To007 (all_append _ _ _ packed008To015 packed016To023)) (all_append _ _ _ (all_append _ _ _ packed024To031 packed032To039) (all_append _ _ _ packed040To047 packed048To055))) (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ packed056To063 packed064To071) (all_append _ _ _ packed072To079 packed080To087)) (all_append _ _ _ (all_append _ _ _ packed088To095 packed096To103) (all_append _ _ _ packed104To111 packed112To119))))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 13) (lead : Col 13),
    WeightCertificate 7 3 4 2 (5/2) (3) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 7) (centeredLabels 3) 4 2
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 7 3 4 2 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO027

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO027.certified
