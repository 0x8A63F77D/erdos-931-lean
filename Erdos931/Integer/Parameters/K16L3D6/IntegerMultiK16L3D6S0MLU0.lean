module
public import Erdos931.Integer.Parameters.K16L3D6.IntegerMultiK16L3D6S0MBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK16L3D6.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_0 : List (List (Nat × Nat)) := [
  [(0,1)],
  [(0,1),(1,1)],
  [(0,1),(1,3),(2,1)],
  [(0,1),(1,6),(2,5),(3,1)],
  [(0,1),(1,10),(2,15),(3,402),(4,1)],
  [(0,1),(1,15),(2,35),(3,660),(4,155),(5,1)],
  [(0,1),(1,21),(2,70),(3,137),(4,197),(5,111),(6,1)],
  [(0,1),(1,28),(2,126),(3,484),(4,970),(5,554),(6,20),(7,1)],
  [(8,1)],
  [(9,1)],
  [(9,338),(10,1)],
  [(9,675),(10,508),(11,1)],
  [(9,3),(10,109),(11,409),(12,1)],
  [(9,340),(10,419),(11,623),(12,680),(13,1)],
  [(9,677),(10,26),(11,477),(12,79),(13,730),(14,1)],
  [(9,5),(10,545),(11,673),(12,891),(13,841),(14,768),(15,1)],
  [(9,673),(10,908),(11,173),(12,8),(13,273),(14,431),(15,364),(16,1)],
  [(17,1)],
  [(8,1),(18,1)],
  [(8,1),(18,507),(19,1)],
  [(8,1),(18,509),(19,206),(20,1)],
  [(8,1),(18,7),(19,213),(20,6),(21,1)],
  [(8,1),(18,10),(19,24),(20,598),(21,152),(22,1)],
  [(8,1),(18,504),(19,202),(20,72),(21,985),(22,558),(23,1)],
  [(8,1),(18,518),(19,45),(20,131),(21,684),(22,262),(23,429),(24,1)],
  [(25,1)],
  [(25,204),(26,1)],
  [(25,405),(26,390),(27,1)],
  [(25,809),(26,161),(27,338),(28,1)],
  [(25,202),(26,665),(27,240),(28,793),(29,1)],
  [(25,608),(26,598),(27,425),(28,704),(29,893),(30,1)],
  [(25,3),(26,622),(27,775),(28,35),(29,715),(30,908),(31,1)]
]
private def checkLURowAt_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 152) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 16 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 16 rs.i) (tagModNat 3 rs.j) colsList rs (lRows_0.getD (i - 0) []) pivL uCols

private def packedRow_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 152) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 16 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 16 rs.i) (tagModNat 3 rs.j) rs (lRows_0.getD (i - 0) []) packedColumns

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

theorem lOk_0 (i : Fin 152) (_hlo : 0 ≤ i.val) (_hhi : i.val < 32) :
    checkLRow i.val (lRows_0.getD (i.val - 0) []) = true := by
  change checkLRowAt_0 i.val = true
  by_cases h_0_3 : i.val - 0 < 16
  ·
    by_cases h_0_1 : i.val - 0 < 8
    ·
      have h := List.all_eq_true.mp lChk_0_0 (i.val - 0) (List.mem_range.mpr (by omega))
      rw [show 0 + (i.val - 0) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_0_1 (i.val - 8) (List.mem_range.mpr (by omega))
      rw [show 8 + (i.val - 8) = i.val by omega] at h
      exact h
  ·
    by_cases h_2_3 : i.val - 0 < 24
    ·
      have h := List.all_eq_true.mp lChk_0_2 (i.val - 16) (List.mem_range.mpr (by omega))
      rw [show 16 + (i.val - 16) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_0_3 (i.val - 24) (List.mem_range.mpr (by omega))
      rw [show 24 + (i.val - 24) = i.val by omega] at h
      exact h

theorem luOk_0 (i : Fin 152) (_hlo : 0 ≤ i.val) (_hhi : i.val < 32) (j : Fin 152) :
    dotSparse (lRows_0.getD (i.val - 0) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 16 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 16 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_0 i.val = true := by
    by_cases h_0_3 : i.val - 0 < 16
    ·
      by_cases h_0_1 : i.val - 0 < 8
      ·
        have h := List.all_eq_true.mp luChk_0_0 (i.val - 0) (List.mem_range.mpr (by omega))
        rw [show 0 + (i.val - 0) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_0_1 (i.val - 8) (List.mem_range.mpr (by omega))
        rw [show 8 + (i.val - 8) = i.val by omega] at h
        exact h
    ·
      by_cases h_2_3 : i.val - 0 < 24
      ·
        have h := List.all_eq_true.mp luChk_0_2 (i.val - 16) (List.mem_range.mpr (by omega))
        rw [show 16 + (i.val - 16) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_0_3 (i.val - 24) (List.mem_range.mpr (by omega))
        rw [show 24 + (i.val - 24) = i.val by omega] at h
        exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 16 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 16 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_0.getD (i.val - 0) []) pivL uCols = true := by
    unfold checkLURowAt_0 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 152) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_0.getD (i.val - 0) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 154 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK16L3D6.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK16L3D6.Sys0_M.lOk_0
#print axioms Conjectures.Erdos.P931.IntegerMultiK16L3D6.Sys0_M.luOk_0
