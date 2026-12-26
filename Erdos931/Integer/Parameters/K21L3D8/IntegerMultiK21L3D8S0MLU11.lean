module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU11SplitGroup0
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU11SplitGroup1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

open SplitLU11Helpers

theorem lOk_11 (i : Fin 195) (_hlo : 170 ≤ i.val) (_hhi : i.val < 177) :
    checkLRow i.val (lRows_11.getD (i.val - 170) []) = true := by
  change checkLRowAt_11 i.val = true
  by_cases h_0_1 : i.val - 170 < 4
  ·
    have h := List.all_eq_true.mp lChk_11_0 (i.val - 170) (List.mem_range.mpr (by omega))
    rw [show 170 + (i.val - 170) = i.val by omega] at h
    exact h
  ·
    have h := List.all_eq_true.mp lChk_11_1 (i.val - 174) (List.mem_range.mpr (by omega))
    rw [show 174 + (i.val - 174) = i.val by omega] at h
    exact h

theorem luOk_11 (i : Fin 195) (_hlo : 170 ≤ i.val) (_hhi : i.val < 177) (j : Fin 195) :
    dotSparse (lRows_11.getD (i.val - 170) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 21 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 21 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_11 i.val = true := by
    by_cases h_0_1 : i.val - 170 < 4
    ·
      have h := List.all_eq_true.mp luChk_11_0 (i.val - 170) (List.mem_range.mpr (by omega))
      rw [show 170 + (i.val - 170) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp luChk_11_1 (i.val - 174) (List.mem_range.mpr (by omega))
      rw [show 174 + (i.val - 174) = i.val by omega] at h
      exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 21 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 21 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_11.getD (i.val - 170) []) pivL uCols = true := by
    unfold checkLURowAt_11 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 195) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_11.getD (i.val - 170) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 200 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.lOk_11
#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.luOk_11
