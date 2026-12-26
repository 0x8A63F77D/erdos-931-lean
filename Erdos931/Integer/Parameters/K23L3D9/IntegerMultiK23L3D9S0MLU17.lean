module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU17SplitGroup0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

open SplitLU17Helpers

theorem lOk_17 (i : Fin 214) (_hlo : 201 ≤ i.val) (_hhi : i.val < 205) :
    checkLRow i.val (lRows_17.getD (i.val - 201) []) = true := by
  change checkLRowAt_17 i.val = true
  have h := List.all_eq_true.mp lChk_17_0 (i.val - 201) (List.mem_range.mpr (by omega))
  rw [show 201 + (i.val - 201) = i.val by omega] at h
  exact h

theorem luOk_17 (i : Fin 214) (_hlo : 201 ≤ i.val) (_hhi : i.val < 205) (j : Fin 214) :
    dotSparse (lRows_17.getD (i.val - 201) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 23 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 23 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_17 i.val = true := by
    have h := List.all_eq_true.mp luChk_17_0 (i.val - 201) (List.mem_range.mpr (by omega))
    rw [show 201 + (i.val - 201) = i.val by omega] at h
    exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 23 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 23 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_17.getD (i.val - 201) []) pivL uCols = true := by
    unfold checkLURowAt_17 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 214) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_17.getD (i.val - 201) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 218 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.lOk_17
#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.luOk_17
