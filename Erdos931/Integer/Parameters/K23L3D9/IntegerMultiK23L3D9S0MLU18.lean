module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU18SplitGroup0
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU18SplitGroup1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

open SplitLU18Helpers

theorem lOk_18 (i : Fin 214) (_hlo : 205 ≤ i.val) (_hhi : i.val < 210) :
    checkLRow i.val (lRows_18.getD (i.val - 205) []) = true := by
  change checkLRowAt_18 i.val = true
  by_cases h_0_1 : i.val - 205 < 4
  ·
    have h := List.all_eq_true.mp lChk_18_0 (i.val - 205) (List.mem_range.mpr (by omega))
    rw [show 205 + (i.val - 205) = i.val by omega] at h
    exact h
  ·
    have h := List.all_eq_true.mp lChk_18_1 (i.val - 209) (List.mem_range.mpr (by omega))
    rw [show 209 + (i.val - 209) = i.val by omega] at h
    exact h

theorem luOk_18 (i : Fin 214) (_hlo : 205 ≤ i.val) (_hhi : i.val < 210) (j : Fin 214) :
    dotSparse (lRows_18.getD (i.val - 205) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 23 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 23 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_18 i.val = true := by
    by_cases h_0_1 : i.val - 205 < 4
    ·
      have h := List.all_eq_true.mp luChk_18_0 (i.val - 205) (List.mem_range.mpr (by omega))
      rw [show 205 + (i.val - 205) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp luChk_18_1 (i.val - 209) (List.mem_range.mpr (by omega))
      rw [show 209 + (i.val - 209) = i.val by omega] at h
      exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 23 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 23 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_18.getD (i.val - 205) []) pivL uCols = true := by
    unfold checkLURowAt_18 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 214) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_18.getD (i.val - 205) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 218 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.lOk_18
#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.luOk_18
