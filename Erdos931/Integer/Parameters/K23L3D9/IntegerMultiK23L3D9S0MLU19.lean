module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU19SplitGroup0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

open SplitLU19Helpers

theorem lOk_19 (i : Fin 214) (_hlo : 210 ≤ i.val) (_hhi : i.val < 214) :
    checkLRow i.val (lRows_19.getD (i.val - 210) []) = true := by
  change checkLRowAt_19 i.val = true
  have h := List.all_eq_true.mp lChk_19_0 (i.val - 210) (List.mem_range.mpr (by omega))
  rw [show 210 + (i.val - 210) = i.val by omega] at h
  exact h

theorem luOk_19 (i : Fin 214) (_hlo : 210 ≤ i.val) (_hhi : i.val < 214) (j : Fin 214) :
    dotSparse (lRows_19.getD (i.val - 210) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 23 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 23 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_19 i.val = true := by
    have h := List.all_eq_true.mp luChk_19_0 (i.val - 210) (List.mem_range.mpr (by omega))
    rw [show 210 + (i.val - 210) = i.val by omega] at h
    exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 23 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 23 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_19.getD (i.val - 210) []) pivL uCols = true := by
    unfold checkLURowAt_19 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 214) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_19.getD (i.val - 210) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 218 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.lOk_19
#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.luOk_19
