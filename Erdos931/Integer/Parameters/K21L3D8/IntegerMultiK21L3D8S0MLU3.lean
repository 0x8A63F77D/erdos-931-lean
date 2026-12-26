module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU3SplitGroup0
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU3SplitGroup1
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU3SplitGroup2
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU3SplitGroup3

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

open SplitLU3Helpers

theorem lOk_3 (i : Fin 195) (_hlo : 85 ≤ i.val) (_hhi : i.val < 103) :
    checkLRow i.val (lRows_3.getD (i.val - 85) []) = true := by
  change checkLRowAt_3 i.val = true
  by_cases h_0_3 : i.val - 85 < 10
  ·
    by_cases h_0_1 : i.val - 85 < 5
    ·
      have h := List.all_eq_true.mp lChk_3_0 (i.val - 85) (List.mem_range.mpr (by omega))
      rw [show 85 + (i.val - 85) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_3_1 (i.val - 90) (List.mem_range.mpr (by omega))
      rw [show 90 + (i.val - 90) = i.val by omega] at h
      exact h
  ·
    by_cases h_2_3 : i.val - 85 < 15
    ·
      have h := List.all_eq_true.mp lChk_3_2 (i.val - 95) (List.mem_range.mpr (by omega))
      rw [show 95 + (i.val - 95) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_3_3 (i.val - 100) (List.mem_range.mpr (by omega))
      rw [show 100 + (i.val - 100) = i.val by omega] at h
      exact h

theorem luOk_3 (i : Fin 195) (_hlo : 85 ≤ i.val) (_hhi : i.val < 103) (j : Fin 195) :
    dotSparse (lRows_3.getD (i.val - 85) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 21 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 21 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_3 i.val = true := by
    by_cases h_0_3 : i.val - 85 < 10
    ·
      by_cases h_0_1 : i.val - 85 < 5
      ·
        have h := List.all_eq_true.mp luChk_3_0 (i.val - 85) (List.mem_range.mpr (by omega))
        rw [show 85 + (i.val - 85) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_3_1 (i.val - 90) (List.mem_range.mpr (by omega))
        rw [show 90 + (i.val - 90) = i.val by omega] at h
        exact h
    ·
      by_cases h_2_3 : i.val - 85 < 15
      ·
        have h := List.all_eq_true.mp luChk_3_2 (i.val - 95) (List.mem_range.mpr (by omega))
        rw [show 95 + (i.val - 95) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_3_3 (i.val - 100) (List.mem_range.mpr (by omega))
        rw [show 100 + (i.val - 100) = i.val by omega] at h
        exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 21 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 21 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_3.getD (i.val - 85) []) pivL uCols = true := by
    unfold checkLURowAt_3 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 195) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_3.getD (i.val - 85) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 200 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.lOk_3
#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.luOk_3
