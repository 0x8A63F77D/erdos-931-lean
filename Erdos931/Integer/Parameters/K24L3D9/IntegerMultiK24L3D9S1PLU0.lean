module
public import Erdos931.Integer.Parameters.K24L3D9.IntegerMultiK24L3D9S1PUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys1_P
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_0 : List (List (Nat × Nat)) := [
  [(0,1)],
  [(1,1)],
  [(1,3),(2,1)],
  [(1,5),(2,5),(3,1)],
  [(1,7),(2,14),(3,7),(4,1)],
  [(1,9),(2,30),(3,27),(4,9),(5,1)],
  [(1,23),(2,506),(3,262),(4,786),(5,301),(6,1)],
  [(1,11),(2,55),(3,77),(4,44),(5,11),(6,396),(7,1)],
  [(1,13),(2,91),(3,182),(4,156),(5,65),(6,322),(7,51),(8,1)],
  [(1,15),(2,140),(3,378),(4,450),(5,275),(6,204),(7,949),(8,696),(9,1)],
  [(1,17),(2,204),(3,714),(4,113),(5,935),(6,921),(7,653),(8,902),(9,74),(10,1)],
  [(1,19),(2,285),(3,245),(4,490),(5,699),(6,807),(7,607),(8,257),(9,84),(10,902),(11,1)],
  [(1,21),(2,385),(3,61),(4,103),(5,953),(6,361),(7,296),(8,260),(9,154),(10,59),(11,14),(12,1)],
  [(13,1)],
  [(14,1)],
  [(0,1),(15,1)],
  [(0,1),(15,3),(16,1)],
  [(0,1),(15,6),(16,5),(17,1)],
  [(0,1),(15,10),(16,15),(17,7),(18,1)],
  [(0,1),(15,66),(16,715),(17,985),(18,381),(19,1)],
  [(0,1),(15,15),(16,35),(17,28),(18,9),(19,825),(20,1)],
  [(0,1),(15,21),(16,70),(17,84),(18,45),(19,779),(20,74),(21,1)],
  [(0,1),(15,28),(16,126),(17,210),(18,165),(19,326),(20,784),(21,437),(22,1)],
  [(0,1),(15,36),(16,210),(17,462),(18,495),(19,318),(20,468),(21,397),(22,596),(23,1)],
  [(0,1),(15,45),(16,330),(17,924),(18,278),(19,831),(20,393),(21,885),(22,916),(23,920),(24,1)],
  [(0,1),(15,55),(16,495),(17,707),(18,985),(19,802),(20,551),(21,557),(22,781),(23,157),(24,58),(25,1)],
  [(26,1)],
  [(26,204),(27,1)],
  [(26,405),(27,390),(28,1)],
  [(26,809),(27,161),(28,338),(29,1)],
  [(26,608),(27,598),(28,425),(29,704),(30,1)],
  [(26,3),(27,622),(28,775),(29,35),(30,681),(31,1)]
]
private def checkLURowAt_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 228) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 24 rs.i) (tagModNat 3 rs.j) colsList rs (lRows_0.getD (i - 0) []) pivL uCols

private def packedRow_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 228) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 24 rs.i) (tagModNat 3 rs.j) rs (lRows_0.getD (i - 0) []) packedColumns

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

theorem lOk_0 (i : Fin 228) (_hlo : 0 ≤ i.val) (_hhi : i.val < 32) :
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

theorem luOk_0 (i : Fin 228) (_hlo : 0 ≤ i.val) (_hhi : i.val < 32) (j : Fin 228) :
    dotSparse (lRows_0.getD (i.val - 0) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 24 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 24 (repSpec (rperm i)).i)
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
      (intMod1009 (labelZ 24 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 24 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_0.getD (i.val - 0) []) pivL uCols = true := by
    unfold checkLURowAt_0 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 228) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_0.getD (i.val - 0) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 229 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys1_P

#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys1_P.lOk_0
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys1_P.luOk_0
