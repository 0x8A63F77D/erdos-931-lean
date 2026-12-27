module
public import Erdos931.Integer.Parameters.K7L4D2.IntegerMultiK7L4D2S1EBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_0 : List (List (Nat × Nat)) := [
  [(0,1)],
  [(0,3),(1,1)],
  [(0,8),(2,1)],
  [(0,24),(1,8),(2,3),(3,1)],
  [(0,27),(2,9),(4,1)],
  [(0,81),(1,27),(2,27),(3,9),(4,3),(5,1)],
  [(4,763),(5,927),(6,1)],
  [(4,290),(7,1)],
  [(4,870),(5,290),(7,982),(8,1)],
  [(4,565),(5,528),(9,1)],
  [(4,565),(5,972),(9,112),(10,1)],
  [(4,565),(6,191),(7,369),(8,269),(10,438),(11,1)],
  [(6,662),(7,269),(8,379),(12,1)],
  [(6,315),(7,538),(8,758),(10,342),(11,139),(12,480),(13,1)],
  [(6,977),(7,807),(8,128),(10,513),(11,713),(12,927),(13,460),(14,1)],
  [(15,1)],
  [(15,673),(16,1)],
  [(15,339),(16,8),(17,1)],
  [(15,8),(17,3),(18,1)],
  [(15,9),(16,27),(17,9),(19,1)],
  [(15,27),(17,27),(18,9),(19,3),(20,1)],
  [(21,1)],
  [(21,673),(22,1)],
  [(21,339),(22,8),(23,1)],
  [(21,8),(23,3),(24,1)],
  [(21,9),(22,27),(23,9),(25,1)],
  [(21,27),(23,27),(24,9),(25,3),(26,1)],
  [(8,862),(27,1)],
  [(8,862),(27,1),(28,1)],
  [(8,715),(27,8),(28,8),(29,1)],
  [(8,715),(27,8),(29,1),(30,1)],
  [(8,568),(27,27),(28,27),(29,9),(31,1)]
]
private def checkLURowAt_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 98) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 7 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 7 rs.i) (tagModNat 4 rs.j) colsList rs (lRows_0.getD (i - 0) []) pivL uCols

private def packedRow_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 98) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 7 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 7 rs.i) (tagModNat 4 rs.j) rs (lRows_0.getD (i - 0) []) packedColumns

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

theorem lOk_0 (i : Fin 98) (_hlo : 0 ≤ i.val) (_hhi : i.val < 32) :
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

theorem luOk_0 (i : Fin 98) (_hlo : 0 ≤ i.val) (_hhi : i.val < 32) (j : Fin 98) :
    dotSparse (lRows_0.getD (i.val - 0) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 7 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
        (tagModNat 7 (repSpec (rperm i)).i)
        (tagModNat 4 (repSpec (rperm i)).j)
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
      (intMod1009 (labelZ 7 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 7 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_0.getD (i.val - 0) []) pivL uCols = true := by
    unfold checkLURowAt_0 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 98) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_0.getD (i.val - 0) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 108 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E

#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E.lOk_0
#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E.luOk_0
