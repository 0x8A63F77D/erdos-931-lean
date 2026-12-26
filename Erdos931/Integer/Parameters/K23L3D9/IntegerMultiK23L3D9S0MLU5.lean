module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU5SplitGroup0
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU5SplitGroup1
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU5SplitGroup2

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

open SplitLU5Helpers

theorem lOk_5 (i : Fin 214) (_hlo : 115 ≤ i.val) (_hhi : i.val < 125) :
    checkLRow i.val (lRows_5.getD (i.val - 115) []) = true := by
  change checkLRowAt_5 i.val = true
  by_cases h_0_2 : i.val - 115 < 8
  ·
    by_cases h_0_1 : i.val - 115 < 4
    ·
      have h := List.all_eq_true.mp lChk_5_0 (i.val - 115) (List.mem_range.mpr (by omega))
      rw [show 115 + (i.val - 115) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_5_1 (i.val - 119) (List.mem_range.mpr (by omega))
      rw [show 119 + (i.val - 119) = i.val by omega] at h
      exact h
  ·
    have h := List.all_eq_true.mp lChk_5_2 (i.val - 123) (List.mem_range.mpr (by omega))
    rw [show 123 + (i.val - 123) = i.val by omega] at h
    exact h

theorem luOk_5 (i : Fin 214) (_hlo : 115 ≤ i.val) (_hhi : i.val < 125) (j : Fin 214) :
    dotSparse (lRows_5.getD (i.val - 115) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 23 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 23 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_5 i.val = true := by
    by_cases h_0_2 : i.val - 115 < 8
    ·
      by_cases h_0_1 : i.val - 115 < 4
      ·
        have h := List.all_eq_true.mp luChk_5_0 (i.val - 115) (List.mem_range.mpr (by omega))
        rw [show 115 + (i.val - 115) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_5_1 (i.val - 119) (List.mem_range.mpr (by omega))
        rw [show 119 + (i.val - 119) = i.val by omega] at h
        exact h
    ·
      have h := List.all_eq_true.mp luChk_5_2 (i.val - 123) (List.mem_range.mpr (by omega))
      rw [show 123 + (i.val - 123) = i.val by omega] at h
      exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 23 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 23 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_5.getD (i.val - 115) []) pivL uCols = true := by
    unfold checkLURowAt_5 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 214) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_5.getD (i.val - 115) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 218 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.lOk_5
#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.luOk_5
