module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU6SplitGroup0
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU6SplitGroup1
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU6SplitGroup2
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU6SplitGroup3

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

open SplitLU6Helpers

theorem lOk_6 (i : Fin 195) (_hlo : 129 ≤ i.val) (_hhi : i.val < 142) :
    checkLRow i.val (lRows_6.getD (i.val - 129) []) = true := by
  change checkLRowAt_6 i.val = true
  by_cases h_0_3 : i.val - 129 < 8
  ·
    by_cases h_0_1 : i.val - 129 < 4
    ·
      have h := List.all_eq_true.mp lChk_6_0 (i.val - 129) (List.mem_range.mpr (by omega))
      rw [show 129 + (i.val - 129) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_6_1 (i.val - 133) (List.mem_range.mpr (by omega))
      rw [show 133 + (i.val - 133) = i.val by omega] at h
      exact h
  ·
    by_cases h_2_3 : i.val - 129 < 12
    ·
      have h := List.all_eq_true.mp lChk_6_2 (i.val - 137) (List.mem_range.mpr (by omega))
      rw [show 137 + (i.val - 137) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_6_3 (i.val - 141) (List.mem_range.mpr (by omega))
      rw [show 141 + (i.val - 141) = i.val by omega] at h
      exact h

theorem luOk_6 (i : Fin 195) (_hlo : 129 ≤ i.val) (_hhi : i.val < 142) (j : Fin 195) :
    dotSparse (lRows_6.getD (i.val - 129) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 21 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 21 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_6 i.val = true := by
    by_cases h_0_3 : i.val - 129 < 8
    ·
      by_cases h_0_1 : i.val - 129 < 4
      ·
        have h := List.all_eq_true.mp luChk_6_0 (i.val - 129) (List.mem_range.mpr (by omega))
        rw [show 129 + (i.val - 129) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_6_1 (i.val - 133) (List.mem_range.mpr (by omega))
        rw [show 133 + (i.val - 133) = i.val by omega] at h
        exact h
    ·
      by_cases h_2_3 : i.val - 129 < 12
      ·
        have h := List.all_eq_true.mp luChk_6_2 (i.val - 137) (List.mem_range.mpr (by omega))
        rw [show 137 + (i.val - 137) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_6_3 (i.val - 141) (List.mem_range.mpr (by omega))
        rw [show 141 + (i.val - 141) = i.val by omega] at h
        exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 21 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 21 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_6.getD (i.val - 129) []) pivL uCols = true := by
    unfold checkLURowAt_6 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 195) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_6.getD (i.val - 129) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 200 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.lOk_6
#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.luOk_6
