module
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S1JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys1_J
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_0 : List (List (Nat × Nat)) := [
  [(0,1)],
  [(0,1),(1,1)],
  [(0,1),(1,6),(2,1)],
  [(0,1),(1,3),(2,202),(3,1)],
  [(0,1),(1,28),(2,227),(3,85),(4,1)],
  [(0,1),(1,10),(2,3),(3,989),(4,159),(5,1)],
  [(0,1),(1,21),(2,14),(3,659),(4,92),(5,522),(6,1)],
  [(0,1),(1,15),(2,7),(3,904),(4,422),(5,511),(6,105),(7,1)],
  [(0,1),(1,36),(2,42),(3,927),(4,3),(5,789),(6,691),(7,440),(8,1)],
  [(0,1),(1,1),(9,1)],
  [(10,1)],
  [(8,278),(11,1)],
  [(0,1),(1,1),(8,847),(9,1),(11,268),(12,1)],
  [(8,381),(11,43),(12,425),(13,1)],
  [(8,127),(11,177),(12,752),(13,426),(14,1)],
  [(8,985),(11,616),(12,632),(13,185),(14,919),(15,1)],
  [(8,834),(11,616),(12,742),(13,636),(14,925),(15,787),(16,1)],
  [(8,230),(11,348),(12,94),(13,78),(14,660),(15,245),(16,6),(17,1)],
  [(8,683),(11,484),(12,917),(13,526),(14,388),(15,605),(16,86),(17,966),(18,1)],
  [(8,532),(11,527),(12,313),(13,577),(14,852),(15,540),(16,864),(17,141),(18,805),(19,1)],
  [(8,429),(11,790),(12,778),(13,439),(14,42),(15,295),(16,828),(17,211),(18,559),(19,559),(20,1)],
  [(0,1),(1,3),(2,202),(3,1),(8,136),(9,1),(11,412),(12,978),(13,51),(14,732),(17,410),(18,93),(19,821),(20,863),(21,1)],
  [(1,758),(2,799),(3,379),(4,422),(5,517),(6,183),(7,380),(8,812),(11,358),(12,329),(13,70),(14,157),(15,138),(16,323),(17,713),(18,81),(19,797),(20,856),(21,518),(22,1)],
  [(1,759),(2,178),(3,736),(4,953),(5,976),(6,667),(7,167),(8,305),(11,462),(12,833),(13,69),(14,538),(15,673),(16,915),(17,13),(18,976),(19,425),(20,958),(21,567),(22,122),(23,1)],
  [(10,1),(24,1)],
  [(24,379),(25,1)],
  [(24,38),(25,920),(26,1)],
  [(24,504),(25,895),(26,738),(27,1)],
  [(24,103),(25,410),(26,907),(27,32),(28,1)],
  [(24,144),(25,47),(26,358),(27,414),(28,453),(29,1)],
  [(24,289),(25,854),(26,221),(27,401),(28,483),(29,79),(30,1)],
  [(24,990),(25,856),(26,39),(27,445),(28,517),(29,100),(30,857),(31,1)]
]
private def checkLURowAt_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 81) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 18 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 18 rs.i) (tagModNat 3 rs.j) colsList rs (lRows_0.getD (i - 0) []) pivL uCols

private def packedRow_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 81) ⟨0,0,0,0,0,0,0⟩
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

theorem lOk_0 (i : Fin 81) (_hlo : 0 ≤ i.val) (_hhi : i.val < 32) :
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

theorem luOk_0 (i : Fin 81) (_hlo : 0 ≤ i.val) (_hhi : i.val < 32) (j : Fin 81) :
    dotSparse (lRows_0.getD (i.val - 0) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 18 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 18 (repSpec (rperm i)).i)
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
      (intMod1009 (labelZ 18 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 18 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_0.getD (i.val - 0) []) pivL uCols = true := by
    unfold checkLURowAt_0 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 81) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_0.getD (i.val - 0) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 91 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys1_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys1_J.lOk_0
#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys1_J.luOk_0
