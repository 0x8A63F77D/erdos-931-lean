module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU1SplitGroup0
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU1SplitGroup1
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU1SplitGroup2
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU1SplitGroup3

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

open SplitLU1Helpers

theorem lOk_1 (i : Fin 214) (_hlo : 32 ≤ i.val) (_hhi : i.val < 64) :
    checkLRow i.val (lRows_1.getD (i.val - 32) []) = true := by
  change checkLRowAt_1 i.val = true
  by_cases h_0_3 : i.val - 32 < 16
  ·
    by_cases h_0_1 : i.val - 32 < 8
    ·
      have h := List.all_eq_true.mp lChk_1_0 (i.val - 32) (List.mem_range.mpr (by omega))
      rw [show 32 + (i.val - 32) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_1_1 (i.val - 40) (List.mem_range.mpr (by omega))
      rw [show 40 + (i.val - 40) = i.val by omega] at h
      exact h
  ·
    by_cases h_2_3 : i.val - 32 < 24
    ·
      have h := List.all_eq_true.mp lChk_1_2 (i.val - 48) (List.mem_range.mpr (by omega))
      rw [show 48 + (i.val - 48) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_1_3 (i.val - 56) (List.mem_range.mpr (by omega))
      rw [show 56 + (i.val - 56) = i.val by omega] at h
      exact h

theorem luOk_1 (i : Fin 214) (_hlo : 32 ≤ i.val) (_hhi : i.val < 64) (j : Fin 214) :
    dotSparse (lRows_1.getD (i.val - 32) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 23 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 23 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_1 i.val = true := by
    by_cases h_0_3 : i.val - 32 < 16
    ·
      by_cases h_0_1 : i.val - 32 < 8
      ·
        have h := List.all_eq_true.mp luChk_1_0 (i.val - 32) (List.mem_range.mpr (by omega))
        rw [show 32 + (i.val - 32) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_1_1 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_2_3 : i.val - 32 < 24
      ·
        have h := List.all_eq_true.mp luChk_1_2 (i.val - 48) (List.mem_range.mpr (by omega))
        rw [show 48 + (i.val - 48) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_1_3 (i.val - 56) (List.mem_range.mpr (by omega))
        rw [show 56 + (i.val - 56) = i.val by omega] at h
        exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 23 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 23 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_1.getD (i.val - 32) []) pivL uCols = true := by
    unfold checkLURowAt_1 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 214) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_1.getD (i.val - 32) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 218 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.lOk_1
#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.luOk_1
