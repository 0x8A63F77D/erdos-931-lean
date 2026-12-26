module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU12SplitGroup0
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU12SplitGroup1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

open SplitLU12Helpers

theorem lOk_12 (i : Fin 214) (_hlo : 175 ≤ i.val) (_hhi : i.val < 180) :
    checkLRow i.val (lRows_12.getD (i.val - 175) []) = true := by
  change checkLRowAt_12 i.val = true
  by_cases h_0_1 : i.val - 175 < 4
  ·
    have h := List.all_eq_true.mp lChk_12_0 (i.val - 175) (List.mem_range.mpr (by omega))
    rw [show 175 + (i.val - 175) = i.val by omega] at h
    exact h
  ·
    have h := List.all_eq_true.mp lChk_12_1 (i.val - 179) (List.mem_range.mpr (by omega))
    rw [show 179 + (i.val - 179) = i.val by omega] at h
    exact h

theorem luOk_12 (i : Fin 214) (_hlo : 175 ≤ i.val) (_hhi : i.val < 180) (j : Fin 214) :
    dotSparse (lRows_12.getD (i.val - 175) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 23 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 23 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_12 i.val = true := by
    by_cases h_0_1 : i.val - 175 < 4
    ·
      have h := List.all_eq_true.mp luChk_12_0 (i.val - 175) (List.mem_range.mpr (by omega))
      rw [show 175 + (i.val - 175) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp luChk_12_1 (i.val - 179) (List.mem_range.mpr (by omega))
      rw [show 179 + (i.val - 179) = i.val by omega] at h
      exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 23 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 23 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_12.getD (i.val - 175) []) pivL uCols = true := by
    unfold checkLURowAt_12 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 214) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_12.getD (i.val - 175) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 218 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.lOk_12
#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.luOk_12
