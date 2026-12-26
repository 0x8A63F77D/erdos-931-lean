module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU7SplitGroup0
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU7SplitGroup1
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU7SplitGroup2
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU7SplitGroup3

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

open SplitLU7Helpers

theorem lOk_7 (i : Fin 214) (_hlo : 133 ≤ i.val) (_hhi : i.val < 147) :
    checkLRow i.val (lRows_7.getD (i.val - 133) []) = true := by
  change checkLRowAt_7 i.val = true
  by_cases h_0_3 : i.val - 133 < 8
  ·
    by_cases h_0_1 : i.val - 133 < 4
    ·
      have h := List.all_eq_true.mp lChk_7_0 (i.val - 133) (List.mem_range.mpr (by omega))
      rw [show 133 + (i.val - 133) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_7_1 (i.val - 137) (List.mem_range.mpr (by omega))
      rw [show 137 + (i.val - 137) = i.val by omega] at h
      exact h
  ·
    by_cases h_2_3 : i.val - 133 < 12
    ·
      have h := List.all_eq_true.mp lChk_7_2 (i.val - 141) (List.mem_range.mpr (by omega))
      rw [show 141 + (i.val - 141) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_7_3 (i.val - 145) (List.mem_range.mpr (by omega))
      rw [show 145 + (i.val - 145) = i.val by omega] at h
      exact h

theorem luOk_7 (i : Fin 214) (_hlo : 133 ≤ i.val) (_hhi : i.val < 147) (j : Fin 214) :
    dotSparse (lRows_7.getD (i.val - 133) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 23 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 23 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_7 i.val = true := by
    by_cases h_0_3 : i.val - 133 < 8
    ·
      by_cases h_0_1 : i.val - 133 < 4
      ·
        have h := List.all_eq_true.mp luChk_7_0 (i.val - 133) (List.mem_range.mpr (by omega))
        rw [show 133 + (i.val - 133) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_7_1 (i.val - 137) (List.mem_range.mpr (by omega))
        rw [show 137 + (i.val - 137) = i.val by omega] at h
        exact h
    ·
      by_cases h_2_3 : i.val - 133 < 12
      ·
        have h := List.all_eq_true.mp luChk_7_2 (i.val - 141) (List.mem_range.mpr (by omega))
        rw [show 141 + (i.val - 141) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_7_3 (i.val - 145) (List.mem_range.mpr (by omega))
        rw [show 145 + (i.val - 145) = i.val by omega] at h
        exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 23 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 23 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_7.getD (i.val - 133) []) pivL uCols = true := by
    unfold checkLURowAt_7 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 214) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_7.getD (i.val - 133) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 218 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.lOk_7
#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.luOk_7
