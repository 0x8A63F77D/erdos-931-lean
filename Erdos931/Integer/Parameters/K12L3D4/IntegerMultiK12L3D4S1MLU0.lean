module
public import Erdos931.Integer.Parameters.K12L3D4.IntegerMultiK12L3D4S1MBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys1_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_0 : List (List (Nat × Nat)) := [
  [(0,1)],
  [(0,1),(1,1)],
  [(0,1),(1,3),(2,1)],
  [(0,1),(1,6),(2,5),(3,1)],
  [(0,1),(1,10),(2,15),(3,7),(4,1)],
  [(0,1),(1,15),(2,35),(3,28),(4,9),(5,1)],
  [(6,1)],
  [(6,3),(7,1)],
  [(6,5),(7,5),(8,1)],
  [(6,7),(7,14),(8,7),(9,1)],
  [(6,9),(7,30),(8,27),(9,9),(10,1)],
  [(6,11),(7,55),(8,77),(9,44),(10,11),(11,1)],
  [(12,1)],
  [(12,1),(13,1)],
  [(12,1),(13,1007),(14,1)],
  [(12,1),(13,1004),(14,5),(15,1)],
  [(12,1),(13,1000),(14,15),(15,7),(16,1)],
  [(12,1),(13,995),(14,35),(15,28),(16,9),(17,1)],
  [(18,1)],
  [(19,1)],
  [(19,338),(20,1)],
  [(19,675),(20,508),(21,1)],
  [(19,3),(20,109),(21,409),(22,1)],
  [(19,340),(20,419),(21,623),(22,680),(23,1)],
  [(19,673),(20,908),(21,173),(22,8),(23,273),(24,1)],
  [(1,606),(2,101),(3,861),(4,603),(5,283),(6,334),(7,530),(8,580),(9,185),(10,675),(11,73),(13,346),(14,615),(15,927),(16,375),(17,934),(19,162),(20,967),(21,8),(22,185),(23,826),(24,196),(25,1)],
  [(0,404),(1,404),(6,494),(7,882),(8,361),(9,673),(10,898),(11,940),(12,317),(18,90),(19,729),(26,1)],
  [(6,689),(7,686),(8,503),(9,784),(10,259),(11,161),(12,501),(18,449),(19,759),(26,763),(27,1)],
  [(0,654),(7,81),(8,508),(9,525),(10,741),(11,297),(28,1)],
  [(0,410),(1,221),(2,410),(6,140),(7,267),(8,241),(9,444),(10,471),(11,920),(12,259),(13,491),(14,259),(18,90),(19,597),(20,560),(26,1),(29,1)],
  [(0,410),(1,221),(2,410),(7,284),(8,810),(9,111),(10,370),(11,230),(28,1),(30,1)],
  [(18,1),(31,1)]
]
private def checkLURowAt_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 114) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 12 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 12 rs.i) (tagModNat 3 rs.j) colsList rs (lRows_0.getD (i - 0) []) pivL uCols

private def packedRow_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 114) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 12 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 12 rs.i) (tagModNat 3 rs.j) rs (lRows_0.getD (i - 0) []) packedColumns

private theorem packedRow_sound_0 (i : Nat) (h : packedRow_0 i = true) :
    checkLURowAt_0 i = true := by
  unfold checkLURowAt_0
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

private def checkLRowAt_0 (i : Nat) : Bool :=
  checkLRow i (lRows_0.getD (i - 0) [])

private theorem lChk_0_0 :
    ((List.range 8).all fun off => checkLRowAt_0 (0 + off)) = true := by decide +kernel
private theorem luChk_0_0 :
    ((List.range 8).all fun off => checkLURowAt_0 (0 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_0 0 8 (by decide +kernel)

private theorem lChk_0_1 :
    ((List.range 8).all fun off => checkLRowAt_0 (8 + off)) = true := by decide +kernel
private theorem luChk_0_1 :
    ((List.range 8).all fun off => checkLURowAt_0 (8 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_0 8 8 (by decide +kernel)

private theorem lChk_0_2 :
    ((List.range 8).all fun off => checkLRowAt_0 (16 + off)) = true := by decide +kernel
private theorem luChk_0_2 :
    ((List.range 8).all fun off => checkLURowAt_0 (16 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_0 16 8 (by decide +kernel)

private theorem lChk_0_3 :
    ((List.range 8).all fun off => checkLRowAt_0 (24 + off)) = true := by decide +kernel
private theorem luChk_0_3 :
    ((List.range 8).all fun off => checkLURowAt_0 (24 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_0 24 8 (by decide +kernel)

theorem lOk_0 (i : Fin 114) (_hlo : 0 ≤ i.val) (_hhi : i.val < 32) :
    checkLRow i.val (lRows_0.getD (i.val - 0) []) = true := by
  change checkLRowAt_0 i.val = true
  by_cases h_0 : i.val - 0 < 8
  ·
    have h := List.all_eq_true.mp lChk_0_0 (i.val - 0) (List.mem_range.mpr (by omega))
    rw [show 0 + (i.val - 0) = i.val by omega] at h
    exact h
  ·
    by_cases h_1 : i.val - 0 < 16
    ·
      have h := List.all_eq_true.mp lChk_0_1 (i.val - 8) (List.mem_range.mpr (by omega))
      rw [show 8 + (i.val - 8) = i.val by omega] at h
      exact h
    ·
      by_cases h_2 : i.val - 0 < 24
      ·
        have h := List.all_eq_true.mp lChk_0_2 (i.val - 16) (List.mem_range.mpr (by omega))
        rw [show 16 + (i.val - 16) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp lChk_0_3 (i.val - 24) (List.mem_range.mpr (by omega))
        rw [show 24 + (i.val - 24) = i.val by omega] at h
        exact h

theorem luOk_0 (i : Fin 114) (_hlo : 0 ≤ i.val) (_hhi : i.val < 32) (j : Fin 114) :
    dotSparse (lRows_0.getD (i.val - 0) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 12 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 12 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_0 i.val = true := by
    by_cases h_0 : i.val - 0 < 8
    ·
      have h := List.all_eq_true.mp luChk_0_0 (i.val - 0) (List.mem_range.mpr (by omega))
      rw [show 0 + (i.val - 0) = i.val by omega] at h
      exact h
    ·
      by_cases h_1 : i.val - 0 < 16
      ·
        have h := List.all_eq_true.mp luChk_0_1 (i.val - 8) (List.mem_range.mpr (by omega))
        rw [show 8 + (i.val - 8) = i.val by omega] at h
        exact h
      ·
        by_cases h_2 : i.val - 0 < 24
        ·
          have h := List.all_eq_true.mp luChk_0_2 (i.val - 16) (List.mem_range.mpr (by omega))
          rw [show 16 + (i.val - 16) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp luChk_0_3 (i.val - 24) (List.mem_range.mpr (by omega))
          rw [show 24 + (i.val - 24) = i.val by omega] at h
          exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 12 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 12 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_0.getD (i.val - 0) []) pivL uCols = true := by
    unfold checkLURowAt_0 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 114) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_0.getD (i.val - 0) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 121 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys1_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys1_M.lOk_0
#print axioms Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys1_M.luOk_0
