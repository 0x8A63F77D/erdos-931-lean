module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU10SplitGroup0
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU10SplitGroup1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

open SplitLU10Helpers

theorem lOk_10 (i : Fin 195) (_hlo : 163 ≤ i.val) (_hhi : i.val < 170) :
    checkLRow i.val (lRows_10.getD (i.val - 163) []) = true := by
  change checkLRowAt_10 i.val = true
  by_cases h_0_1 : i.val - 163 < 4
  ·
    have h := List.all_eq_true.mp lChk_10_0 (i.val - 163) (List.mem_range.mpr (by omega))
    rw [show 163 + (i.val - 163) = i.val by omega] at h
    exact h
  ·
    have h := List.all_eq_true.mp lChk_10_1 (i.val - 167) (List.mem_range.mpr (by omega))
    rw [show 167 + (i.val - 167) = i.val by omega] at h
    exact h

theorem luOk_10 (i : Fin 195) (_hlo : 163 ≤ i.val) (_hhi : i.val < 170) (j : Fin 195) :
    dotSparse (lRows_10.getD (i.val - 163) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 21 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 21 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_10 i.val = true := by
    by_cases h_0_1 : i.val - 163 < 4
    ·
      have h := List.all_eq_true.mp luChk_10_0 (i.val - 163) (List.mem_range.mpr (by omega))
      rw [show 163 + (i.val - 163) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp luChk_10_1 (i.val - 167) (List.mem_range.mpr (by omega))
      rw [show 167 + (i.val - 167) = i.val by omega] at h
      exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 21 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 21 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_10.getD (i.val - 163) []) pivL uCols = true := by
    unfold checkLURowAt_10 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 195) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_10.getD (i.val - 163) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 200 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.lOk_10
#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.luOk_10
