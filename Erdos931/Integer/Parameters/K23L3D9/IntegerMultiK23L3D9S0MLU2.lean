module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU2SplitGroup0
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU2SplitGroup1
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU2SplitGroup2
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU2SplitGroup3

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

open SplitLU2Helpers

theorem lOk_2 (i : Fin 214) (_hlo : 64 ≤ i.val) (_hhi : i.val < 85) :
    checkLRow i.val (lRows_2.getD (i.val - 64) []) = true := by
  change checkLRowAt_2 i.val = true
  by_cases h_0_3 : i.val - 64 < 12
  ·
    by_cases h_0_1 : i.val - 64 < 6
    ·
      have h := List.all_eq_true.mp lChk_2_0 (i.val - 64) (List.mem_range.mpr (by omega))
      rw [show 64 + (i.val - 64) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_2_1 (i.val - 70) (List.mem_range.mpr (by omega))
      rw [show 70 + (i.val - 70) = i.val by omega] at h
      exact h
  ·
    by_cases h_2_3 : i.val - 64 < 18
    ·
      have h := List.all_eq_true.mp lChk_2_2 (i.val - 76) (List.mem_range.mpr (by omega))
      rw [show 76 + (i.val - 76) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_2_3 (i.val - 82) (List.mem_range.mpr (by omega))
      rw [show 82 + (i.val - 82) = i.val by omega] at h
      exact h

theorem luOk_2 (i : Fin 214) (_hlo : 64 ≤ i.val) (_hhi : i.val < 85) (j : Fin 214) :
    dotSparse (lRows_2.getD (i.val - 64) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 23 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 23 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_2 i.val = true := by
    by_cases h_0_3 : i.val - 64 < 12
    ·
      by_cases h_0_1 : i.val - 64 < 6
      ·
        have h := List.all_eq_true.mp luChk_2_0 (i.val - 64) (List.mem_range.mpr (by omega))
        rw [show 64 + (i.val - 64) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_2_1 (i.val - 70) (List.mem_range.mpr (by omega))
        rw [show 70 + (i.val - 70) = i.val by omega] at h
        exact h
    ·
      by_cases h_2_3 : i.val - 64 < 18
      ·
        have h := List.all_eq_true.mp luChk_2_2 (i.val - 76) (List.mem_range.mpr (by omega))
        rw [show 76 + (i.val - 76) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_2_3 (i.val - 82) (List.mem_range.mpr (by omega))
        rw [show 82 + (i.val - 82) = i.val by omega] at h
        exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 23 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 23 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_2.getD (i.val - 64) []) pivL uCols = true := by
    unfold checkLURowAt_2 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 214) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_2.getD (i.val - 64) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 218 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.lOk_2
#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.luOk_2
