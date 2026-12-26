module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU4SplitGroup0
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU4SplitGroup1
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU4SplitGroup2
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU4SplitGroup3

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

open SplitLU4Helpers

theorem lOk_4 (i : Fin 214) (_hlo : 99 ≤ i.val) (_hhi : i.val < 115) :
    checkLRow i.val (lRows_4.getD (i.val - 99) []) = true := by
  change checkLRowAt_4 i.val = true
  by_cases h_0_3 : i.val - 99 < 8
  ·
    by_cases h_0_1 : i.val - 99 < 4
    ·
      have h := List.all_eq_true.mp lChk_4_0 (i.val - 99) (List.mem_range.mpr (by omega))
      rw [show 99 + (i.val - 99) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_4_1 (i.val - 103) (List.mem_range.mpr (by omega))
      rw [show 103 + (i.val - 103) = i.val by omega] at h
      exact h
  ·
    by_cases h_2_3 : i.val - 99 < 12
    ·
      have h := List.all_eq_true.mp lChk_4_2 (i.val - 107) (List.mem_range.mpr (by omega))
      rw [show 107 + (i.val - 107) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_4_3 (i.val - 111) (List.mem_range.mpr (by omega))
      rw [show 111 + (i.val - 111) = i.val by omega] at h
      exact h

theorem luOk_4 (i : Fin 214) (_hlo : 99 ≤ i.val) (_hhi : i.val < 115) (j : Fin 214) :
    dotSparse (lRows_4.getD (i.val - 99) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 23 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 23 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_4 i.val = true := by
    by_cases h_0_3 : i.val - 99 < 8
    ·
      by_cases h_0_1 : i.val - 99 < 4
      ·
        have h := List.all_eq_true.mp luChk_4_0 (i.val - 99) (List.mem_range.mpr (by omega))
        rw [show 99 + (i.val - 99) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_4_1 (i.val - 103) (List.mem_range.mpr (by omega))
        rw [show 103 + (i.val - 103) = i.val by omega] at h
        exact h
    ·
      by_cases h_2_3 : i.val - 99 < 12
      ·
        have h := List.all_eq_true.mp luChk_4_2 (i.val - 107) (List.mem_range.mpr (by omega))
        rw [show 107 + (i.val - 107) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_4_3 (i.val - 111) (List.mem_range.mpr (by omega))
        rw [show 111 + (i.val - 111) = i.val by omega] at h
        exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 23 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 23 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_4.getD (i.val - 99) []) pivL uCols = true := by
    unfold checkLURowAt_4 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 214) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_4.getD (i.val - 99) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 218 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.lOk_4
#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.luOk_4
