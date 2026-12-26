module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU15SplitGroup0
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU15SplitGroup1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

open SplitLU15Helpers

theorem lOk_15 (i : Fin 214) (_hlo : 191 ≤ i.val) (_hhi : i.val < 196) :
    checkLRow i.val (lRows_15.getD (i.val - 191) []) = true := by
  change checkLRowAt_15 i.val = true
  by_cases h_0_1 : i.val - 191 < 4
  ·
    have h := List.all_eq_true.mp lChk_15_0 (i.val - 191) (List.mem_range.mpr (by omega))
    rw [show 191 + (i.val - 191) = i.val by omega] at h
    exact h
  ·
    have h := List.all_eq_true.mp lChk_15_1 (i.val - 195) (List.mem_range.mpr (by omega))
    rw [show 195 + (i.val - 195) = i.val by omega] at h
    exact h

theorem luOk_15 (i : Fin 214) (_hlo : 191 ≤ i.val) (_hhi : i.val < 196) (j : Fin 214) :
    dotSparse (lRows_15.getD (i.val - 191) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 23 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 23 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_15 i.val = true := by
    by_cases h_0_1 : i.val - 191 < 4
    ·
      have h := List.all_eq_true.mp luChk_15_0 (i.val - 191) (List.mem_range.mpr (by omega))
      rw [show 191 + (i.val - 191) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp luChk_15_1 (i.val - 195) (List.mem_range.mpr (by omega))
      rw [show 195 + (i.val - 195) = i.val by omega] at h
      exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 23 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 23 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_15.getD (i.val - 191) []) pivL uCols = true := by
    unfold checkLURowAt_15 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 214) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_15.getD (i.val - 191) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 218 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.lOk_15
#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.luOk_15
