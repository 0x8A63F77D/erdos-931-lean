module
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_0 : List (List (Nat × Nat)) := [
  [(0,1)],
  [(0,1),(1,1)],
  [(0,1),(1,3),(2,1)],
  [(0,1),(1,6),(2,5),(3,1)],
  [(0,1),(1,10),(2,15),(3,7),(4,1)],
  [(0,1),(1,15),(2,35),(3,28),(4,9),(5,1)],
  [(0,1),(1,21),(2,70),(3,84),(4,45),(5,758),(6,1)],
  [(0,1),(1,28),(2,126),(3,210),(4,165),(5,75),(6,620),(7,1)],
  [(0,1),(1,36),(2,210),(3,462),(4,495),(5,426),(6,115),(7,15),(8,1)],
  [(0,1),(1,45),(2,330),(3,924),(4,278),(5,999),(6,647),(7,120),(8,17),(9,1)],
  [(0,1),(1,55),(2,495),(3,707),(4,985),(5,884),(6,890),(7,680),(8,153),(9,9),(10,1)],
  [(9,278),(10,514),(11,1)],
  [(9,429),(10,391),(11,35),(12,1)],
  [(9,127),(10,74),(11,581),(12,524),(13,1)],
  [(9,230),(10,645),(11,613),(12,251),(13,588),(14,1)],
  [(9,985),(10,923),(11,8),(12,649),(13,793),(14,161),(15,1)],
  [(9,834),(10,707),(11,972),(12,151),(13,703),(14,811),(15,209),(16,1)],
  [(9,683),(10,93),(11,753),(12,886),(13,933),(14,834),(15,704),(16,134),(17,1)],
  [(9,532),(10,195),(11,112),(12,755),(13,601),(14,431),(15,115),(16,911),(17,945),(18,1)],
  [(9,381),(10,723),(11,165),(12,265),(13,961),(14,809),(15,404),(16,50),(17,754),(18,803),(19,1)],
  [(9,79),(10,132),(11,178),(12,584),(13,192),(14,580),(15,334),(16,186),(17,750),(18,535),(19,574),(20,1)],
  [(9,937),(10,644),(11,153),(12,33),(13,583),(14,522),(15,803),(16,747),(17,163),(18,22),(19,88),(20,204),(21,1)],
  [(1,256),(2,665),(3,299),(4,209),(5,863),(6,501),(7,756),(8,473),(9,980),(10,483),(11,959),(12,121),(13,638),(14,795),(15,876),(16,510),(17,435),(18,89),(19,759),(20,425),(21,497),(22,1)],
  [(0,1),(1,3),(2,1),(9,985),(10,841),(11,166),(12,260),(13,906),(14,846),(15,148),(17,388),(18,574),(19,498),(20,570),(21,144),(22,725),(23,1)],
  [(1,254),(2,802),(3,985),(4,946),(5,644),(6,928),(7,741),(8,520),(9,963),(10,277),(11,733),(12,861),(13,865),(14,875),(15,694),(16,589),(17,586),(18,54),(19,431),(20,223),(21,713),(22,1001),(23,615),(24,1)],
  [(0,1),(1,36),(2,210),(3,462),(4,495),(5,426),(6,115),(7,15),(8,1),(9,237),(10,296),(11,866),(12,541),(13,443),(14,75),(15,42),(17,357),(18,43),(19,362),(20,743),(21,250),(22,623),(23,173),(24,446),(25,1)],
  [(26,1)],
  [(26,96),(27,1)],
  [(26,24),(27,1),(28,1)],
  [(0,1),(1,6),(2,5),(3,1),(26,817),(27,977),(28,979),(29,1)],
  [(26,798),(28,317),(29,110),(30,1)],
  [(26,901),(27,1),(28,362),(29,314),(30,933),(31,1)]
]
private def checkLURowAt_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 99) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 22 rs.i) (tagModNat 3 rs.j) colsList rs (lRows_0.getD (i - 0) []) pivL uCols

private def packedRow_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 99) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 22 rs.i) (tagModNat 3 rs.j) rs (lRows_0.getD (i - 0) []) packedColumns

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

theorem lOk_0 (i : Fin 99) (_hlo : 0 ≤ i.val) (_hhi : i.val < 32) :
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

theorem luOk_0 (i : Fin 99) (_hlo : 0 ≤ i.val) (_hhi : i.val < 32) (j : Fin 99) :
    dotSparse (lRows_0.getD (i.val - 0) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 22 (repSpec (rperm i)).i)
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
      (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 22 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_0.getD (i.val - 0) []) pivL uCols = true := by
    unfold checkLURowAt_0 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 99) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_0.getD (i.val - 0) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 114 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J.lOk_0
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J.luOk_0
