module
public import GFO001R000To008
public import GFO001R009To017
public import GFO001R018To026
public import GFO001R027To035
public import GFO001R036To044
public import GFO001R045To053
public import GFO001R054To062
public import GFO001R063To071
public import GFO001R072To080
public import GFO001R081To089
public import GFO001R090To098
public import GFO001R099To107
public import GFO001R108To116
public import GFO001R117To125
public import GFO001R126To126

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001
open Finset
noncomputable section

theorem full : (rays 12 3 2).all (check I J base (top :: terms)) = true := by
  have joined := (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ packed000To008 (all_append _ _ _ packed009To017 packed018To026)) (all_append _ _ _ (all_append _ _ _ packed027To035 packed036To044) (all_append _ _ _ packed045To053 packed054To062))) (all_append _ _ _ (all_append _ _ _ (all_append _ _ _ packed063To071 packed072To080) (all_append _ _ _ packed081To089 packed090To098)) (all_append _ _ _ (all_append _ _ _ packed099To107 packed108To116) (all_append _ _ _ packed117To125 packed126To126))))
  exact joined

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 12) (lead : Col 12),
    WeightCertificate 4 4 3 2 (1) (7/6) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 4) (centeredLabels 4) 3 2
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 4 4 3 2 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001.certified
