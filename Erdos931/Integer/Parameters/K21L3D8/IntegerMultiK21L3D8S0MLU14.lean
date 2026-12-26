module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU14SplitGroup0
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU14SplitGroup1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

open SplitLU14Helpers

theorem lOk_14 (i : Fin 195) (_hlo : 190 ≤ i.val) (_hhi : i.val < 195) :
    checkLRow i.val (lRows_14.getD (i.val - 190) []) = true := by
  change checkLRowAt_14 i.val = true
  by_cases h_0_1 : i.val - 190 < 4
  ·
    have h := List.all_eq_true.mp lChk_14_0 (i.val - 190) (List.mem_range.mpr (by omega))
    rw [show 190 + (i.val - 190) = i.val by omega] at h
    exact h
  ·
    have h := List.all_eq_true.mp lChk_14_1 (i.val - 194) (List.mem_range.mpr (by omega))
    rw [show 194 + (i.val - 194) = i.val by omega] at h
    exact h

theorem luOk_14 (i : Fin 195) (_hlo : 190 ≤ i.val) (_hhi : i.val < 195) (j : Fin 195) :
    dotSparse (lRows_14.getD (i.val - 190) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 21 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 21 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_14 i.val = true := by
    by_cases h_0_1 : i.val - 190 < 4
    ·
      have h := List.all_eq_true.mp luChk_14_0 (i.val - 190) (List.mem_range.mpr (by omega))
      rw [show 190 + (i.val - 190) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp luChk_14_1 (i.val - 194) (List.mem_range.mpr (by omega))
      rw [show 194 + (i.val - 194) = i.val by omega] at h
      exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 21 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 21 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_14.getD (i.val - 190) []) pivL uCols = true := by
    unfold checkLURowAt_14 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 195) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_14.getD (i.val - 190) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 200 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.lOk_14
#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.luOk_14
