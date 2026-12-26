module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU8SplitGroup0
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU8SplitGroup1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

open SplitLU8Helpers

theorem lOk_8 (i : Fin 195) (_hlo : 151 ≤ i.val) (_hhi : i.val < 157) :
    checkLRow i.val (lRows_8.getD (i.val - 151) []) = true := by
  change checkLRowAt_8 i.val = true
  by_cases h_0_1 : i.val - 151 < 4
  ·
    have h := List.all_eq_true.mp lChk_8_0 (i.val - 151) (List.mem_range.mpr (by omega))
    rw [show 151 + (i.val - 151) = i.val by omega] at h
    exact h
  ·
    have h := List.all_eq_true.mp lChk_8_1 (i.val - 155) (List.mem_range.mpr (by omega))
    rw [show 155 + (i.val - 155) = i.val by omega] at h
    exact h

theorem luOk_8 (i : Fin 195) (_hlo : 151 ≤ i.val) (_hhi : i.val < 157) (j : Fin 195) :
    dotSparse (lRows_8.getD (i.val - 151) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 21 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 21 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_8 i.val = true := by
    by_cases h_0_1 : i.val - 151 < 4
    ·
      have h := List.all_eq_true.mp luChk_8_0 (i.val - 151) (List.mem_range.mpr (by omega))
      rw [show 151 + (i.val - 151) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp luChk_8_1 (i.val - 155) (List.mem_range.mpr (by omega))
      rw [show 155 + (i.val - 155) = i.val by omega] at h
      exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 21 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 21 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_8.getD (i.val - 151) []) pivL uCols = true := by
    unfold checkLURowAt_8 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 195) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_8.getD (i.val - 151) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 200 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.lOk_8
#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.luOk_8
