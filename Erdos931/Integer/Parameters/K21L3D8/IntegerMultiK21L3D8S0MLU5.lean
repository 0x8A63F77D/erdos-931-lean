module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU5SplitGroup0
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU5SplitGroup1
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU5SplitGroup2
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU5SplitGroup3

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

open SplitLU5Helpers

theorem lOk_5 (i : Fin 195) (_hlo : 116 ≤ i.val) (_hhi : i.val < 129) :
    checkLRow i.val (lRows_5.getD (i.val - 116) []) = true := by
  change checkLRowAt_5 i.val = true
  by_cases h_0_3 : i.val - 116 < 8
  ·
    by_cases h_0_1 : i.val - 116 < 4
    ·
      have h := List.all_eq_true.mp lChk_5_0 (i.val - 116) (List.mem_range.mpr (by omega))
      rw [show 116 + (i.val - 116) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_5_1 (i.val - 120) (List.mem_range.mpr (by omega))
      rw [show 120 + (i.val - 120) = i.val by omega] at h
      exact h
  ·
    by_cases h_2_3 : i.val - 116 < 12
    ·
      have h := List.all_eq_true.mp lChk_5_2 (i.val - 124) (List.mem_range.mpr (by omega))
      rw [show 124 + (i.val - 124) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_5_3 (i.val - 128) (List.mem_range.mpr (by omega))
      rw [show 128 + (i.val - 128) = i.val by omega] at h
      exact h

theorem luOk_5 (i : Fin 195) (_hlo : 116 ≤ i.val) (_hhi : i.val < 129) (j : Fin 195) :
    dotSparse (lRows_5.getD (i.val - 116) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 21 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 21 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_5 i.val = true := by
    by_cases h_0_3 : i.val - 116 < 8
    ·
      by_cases h_0_1 : i.val - 116 < 4
      ·
        have h := List.all_eq_true.mp luChk_5_0 (i.val - 116) (List.mem_range.mpr (by omega))
        rw [show 116 + (i.val - 116) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_5_1 (i.val - 120) (List.mem_range.mpr (by omega))
        rw [show 120 + (i.val - 120) = i.val by omega] at h
        exact h
    ·
      by_cases h_2_3 : i.val - 116 < 12
      ·
        have h := List.all_eq_true.mp luChk_5_2 (i.val - 124) (List.mem_range.mpr (by omega))
        rw [show 124 + (i.val - 124) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_5_3 (i.val - 128) (List.mem_range.mpr (by omega))
        rw [show 128 + (i.val - 128) = i.val by omega] at h
        exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 21 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 21 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_5.getD (i.val - 116) []) pivL uCols = true := by
    unfold checkLURowAt_5 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 195) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_5.getD (i.val - 116) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 200 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.lOk_5
#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.luOk_5
