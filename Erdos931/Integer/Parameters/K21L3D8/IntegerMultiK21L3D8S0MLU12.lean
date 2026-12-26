module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU12SplitGroup0
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU12SplitGroup1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

open SplitLU12Helpers

theorem lOk_12 (i : Fin 195) (_hlo : 177 ≤ i.val) (_hhi : i.val < 183) :
    checkLRow i.val (lRows_12.getD (i.val - 177) []) = true := by
  change checkLRowAt_12 i.val = true
  by_cases h_0_1 : i.val - 177 < 4
  ·
    have h := List.all_eq_true.mp lChk_12_0 (i.val - 177) (List.mem_range.mpr (by omega))
    rw [show 177 + (i.val - 177) = i.val by omega] at h
    exact h
  ·
    have h := List.all_eq_true.mp lChk_12_1 (i.val - 181) (List.mem_range.mpr (by omega))
    rw [show 181 + (i.val - 181) = i.val by omega] at h
    exact h

theorem luOk_12 (i : Fin 195) (_hlo : 177 ≤ i.val) (_hhi : i.val < 183) (j : Fin 195) :
    dotSparse (lRows_12.getD (i.val - 177) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 21 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 21 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_12 i.val = true := by
    by_cases h_0_1 : i.val - 177 < 4
    ·
      have h := List.all_eq_true.mp luChk_12_0 (i.val - 177) (List.mem_range.mpr (by omega))
      rw [show 177 + (i.val - 177) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp luChk_12_1 (i.val - 181) (List.mem_range.mpr (by omega))
      rw [show 181 + (i.val - 181) = i.val by omega] at h
      exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 21 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 21 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_12.getD (i.val - 177) []) pivL uCols = true := by
    unfold checkLURowAt_12 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 195) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_12.getD (i.val - 177) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 200 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.lOk_12
#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.luOk_12
