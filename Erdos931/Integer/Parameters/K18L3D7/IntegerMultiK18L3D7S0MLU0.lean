module
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S0MUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_0 : List (List (Nat × Nat)) := [
  [(0,1)],
  [(1,1)],
  [(0,1),(2,1)],
  [(0,1),(2,3),(3,1)],
  [(0,1),(2,6),(3,5),(4,1)],
  [(0,1),(2,10),(3,15),(4,7),(5,1)],
  [(0,1),(2,15),(3,35),(4,28),(5,9),(6,1)],
  [(0,1),(2,21),(3,70),(4,84),(5,45),(6,758),(7,1)],
  [(0,1),(2,28),(3,126),(4,210),(5,165),(6,75),(7,674),(8,1)],
  [(0,1),(2,36),(3,210),(4,462),(5,495),(6,426),(7,911),(8,949),(9,1)],
  [(10,1)],
  [(11,1)],
  [(11,338),(12,1)],
  [(11,675),(12,508),(13,1)],
  [(11,3),(12,109),(13,409),(14,1)],
  [(11,340),(12,419),(13,623),(14,680),(15,1)],
  [(11,677),(12,26),(13,477),(14,79),(15,730),(16,1)],
  [(11,673),(12,908),(13,173),(14,8),(15,273),(16,431),(17,1)],
  [(11,5),(12,545),(13,673),(14,891),(15,841),(16,768),(17,381),(18,1)],
  [(11,342),(12,564),(13,187),(14,540),(15,16),(16,658),(17,329),(18,17),(19,1)],
  [(1,1),(20,1)],
  [(1,1),(20,3),(21,1)],
  [(1,1),(20,6),(21,5),(22,1)],
  [(1,1),(20,10),(21,15),(22,7),(23,1)],
  [(1,1),(20,15),(21,35),(22,28),(23,9),(24,1)],
  [(1,1),(20,21),(21,70),(22,84),(23,45),(24,758),(25,1)],
  [(1,1),(20,28),(21,126),(22,210),(23,165),(24,75),(25,620),(26,1)],
  [(1,1),(20,36),(21,210),(22,462),(23,495),(24,426),(25,115),(26,15),(27,1)],
  [(28,1)],
  [(28,204),(29,1)],
  [(28,405),(29,390),(30,1)],
  [(28,809),(29,161),(30,338),(31,1)]
]
private def checkLURowAt_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 171) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 18 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 18 rs.i) (tagModNat 3 rs.j) colsList rs (lRows_0.getD (i - 0) []) pivL uCols

private def packedRow_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 171) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 18 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 18 rs.i) (tagModNat 3 rs.j) rs (lRows_0.getD (i - 0) []) packedColumns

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

theorem lOk_0 (i : Fin 171) (_hlo : 0 ≤ i.val) (_hhi : i.val < 32) :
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

theorem luOk_0 (i : Fin 171) (_hlo : 0 ≤ i.val) (_hhi : i.val < 32) (j : Fin 171) :
    dotSparse (lRows_0.getD (i.val - 0) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 18 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 18 (repSpec (rperm i)).i)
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
      (intMod1009 (labelZ 18 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 18 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_0.getD (i.val - 0) []) pivL uCols = true := by
    unfold checkLURowAt_0 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 171) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_0.getD (i.val - 0) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 172 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M.lOk_0
#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M.luOk_0
