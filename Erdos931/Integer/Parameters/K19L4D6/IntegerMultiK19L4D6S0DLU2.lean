module
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_2 : List (List (Nat × Nat)) := [
  [(0,16),(3,777),(4,672),(5,948),(6,84),(7,350),(8,231),(9,1008),(10,370),(11,149),(12,321),(13,793),(14,447),(15,635),(16,650),(17,557),(18,518),(19,18),(20,280),(21,761),(22,757),(23,525),(24,396),(25,156),(26,83),(27,708),(28,831),(29,1004),(30,436),(34,874),(35,116),(36,725),(37,613),(38,825),(39,410),(40,871),(41,990),(42,488),(43,248),(44,166),(45,116),(46,788),(47,510),(48,201),(49,1)],
  [(0,12),(3,785),(4,662),(5,388),(6,515),(7,796),(8,809),(9,222),(10,505),(12,519),(13,975),(14,915),(15,41),(16,206),(17,462),(18,275),(19,669),(20,911),(21,127),(22,240),(23,128),(24,381),(25,942),(26,784),(34,334),(35,607),(36,650),(37,942),(38,579),(39,655),(40,871),(41,435),(42,971),(43,1),(44,716),(45,933),(46,963),(47,868),(48,82),(49,547),(50,1)],
  [(0,81),(1,1),(3,893),(4,411),(5,187),(6,91),(7,850),(8,532),(9,959),(10,534),(11,519),(12,799),(13,164),(14,950),(15,486),(16,345),(17,846),(18,239),(19,855),(20,734),(21,81),(34,993),(35,24),(36,744),(37,954),(38,325),(39,242),(40,568),(41,111),(42,700),(43,633),(44,288),(45,950),(46,243),(47,135),(48,839),(49,431),(50,919),(51,1)],
  [(0,10),(3,842),(4,567),(5,558),(6,523),(7,314),(8,139),(9,505),(12,479),(13,747),(14,366),(15,499),(16,455),(17,464),(18,582),(19,531),(20,63),(21,336),(22,800),(23,192),(24,911),(25,784),(34,678),(35,50),(36,1),(37,313),(38,917),(39,297),(40,185),(41,850),(42,276),(43,551),(44,894),(45,793),(47,700),(48,89),(49,263),(50,51),(51,981),(52,1)],
  [(13,4),(14,75),(15,278),(16,617),(17,947),(18,966),(19,444),(34,634),(35,326),(36,40),(37,275),(38,207),(39,340),(40,825),(41,323),(42,557),(43,932),(44,316),(45,652),(46,315),(47,738),(48,617),(49,915),(50,225),(51,323),(52,223),(53,1)],
  [(0,8),(3,980),(4,20),(5,681),(6,505),(12,180),(13,19),(14,827),(15,752),(16,194),(17,759),(18,325),(19,524),(20,862),(21,666),(22,946),(34,246),(35,701),(36,274),(37,401),(38,770),(39,637),(40,200),(41,447),(42,457),(43,652),(44,385),(45,443),(46,640),(47,369),(48,400),(49,315),(50,615),(51,623),(52,382),(53,490),(54,1)],
  [(0,160),(3,355),(4,1000),(5,856),(6,296),(7,988),(8,206),(9,8),(12,601),(13,349),(14,363),(15,651),(16,841),(17,49),(18,796),(19,702),(20,1008),(21,331),(22,692),(23,45),(24,450),(25,436),(34,648),(35,994),(36,902),(37,774),(38,640),(39,335),(40,366),(41,439),(42,754),(43,436),(44,456),(45,942),(46,380),(47,439),(48,178),(49,588),(50,572),(51,170),(52,666),(53,236),(54,513),(55,1)],
  [(0,810),(1,10),(3,346),(4,662),(5,549),(6,874),(7,872),(8,431),(9,869),(12,471),(13,881),(14,620),(15,800),(16,532),(17,452),(18,257),(19,732),(20,58),(21,982),(22,224),(23,417),(24,134),(25,946),(34,20),(35,179),(36,282),(37,226),(38,414),(39,797),(40,644),(41,580),(42,664),(43,718),(44,304),(45,416),(46,326),(47,885),(48,48),(49,550),(50,866),(51,55),(53,555),(54,240),(55,190),(56,1)],
  [(0,1),(3,218),(4,295),(5,417),(6,906),(7,822),(8,228),(9,585),(10,515),(11,846),(12,961),(13,557),(15,596),(16,638),(17,750),(18,507),(19,44),(20,637),(21,621),(22,342),(23,961),(24,436),(34,984),(35,46),(36,589),(37,191),(38,837),(39,121),(40,725),(41,822),(42,38),(43,122),(44,980),(45,347),(46,379),(47,813),(48,627),(49,601),(50,517),(51,43),(52,40),(53,873),(54,214),(55,619),(56,911),(57,1)],
  [(0,810),(1,10),(3,346),(4,662),(5,549),(6,874),(7,872),(8,431),(9,869),(12,471),(13,564),(14,952),(15,777),(16,543),(17,887),(18,93),(20,58),(21,982),(22,224),(23,417),(24,134),(25,946),(34,471),(35,407),(36,870),(37,48),(38,648),(39,972),(40,827),(41,54),(42,138),(43,390),(44,546),(45,836),(46,1000),(47,181),(48,237),(49,899),(50,887),(51,167),(52,513),(53,208),(54,471),(55,542),(56,846),(57,606),(58,1)],
  [(0,81),(1,1),(3,911),(4,17),(5,859),(6,674),(7,1004),(8,449),(9,319),(10,794),(11,838),(12,366),(13,317),(14,13),(15,785),(16,464),(17,90),(18,230),(19,759),(20,704),(21,488),(22,319),(23,806),(24,590),(25,851),(26,856),(27,859),(28,81),(34,396),(35,918),(36,76),(37,758),(38,118),(39,601),(40,85),(41,991),(42,842),(43,500),(44,404),(45,28),(46,468),(47,469),(48,476),(49,502),(50,145),(51,61),(52,212),(53,575),(54,660),(55,263),(56,209),(57,959),(58,520),(59,1)],
  [(13,508),(14,80),(15,499),(16,789),(17,491),(18,331),(19,349),(34,471),(35,728),(36,182),(37,332),(38,159),(39,716),(40,712),(41,279),(42,646),(43,721),(44,842),(45,957),(46,59),(47,475),(48,357),(49,519),(50,403),(51,543),(52,173),(53,323),(54,679),(55,362),(56,430),(57,268),(58,654),(59,932),(60,1)]
]
private def checkLURowAt_2 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 110) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 19 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 19 rs.i) (tagModNat 4 rs.j) colsList rs (lRows_2.getD (i - 49) []) pivL uCols

private def packedRow_2 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 110) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 19 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 19 rs.i) (tagModNat 4 rs.j) rs (lRows_2.getD (i - 49) []) packedColumns

private theorem packedRow_sound_2 (i : Nat) (h : packedRow_2 i = true) :
    checkLURowAt_2 i = true := by
  unfold checkLURowAt_2
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

private def checkLRowAt_2 (i : Nat) : Bool :=
  checkLRow i (lRows_2.getD (i - 49) [])

private theorem lChk_2_0 :
    ((List.range 4).all fun off => checkLRowAt_2 (49 + off)) = true := by decide +kernel
private theorem luChk_2_0 :
    ((List.range 4).all fun off => checkLURowAt_2 (49 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_2 49 4 (by decide +kernel)

private theorem lChk_2_1 :
    ((List.range 4).all fun off => checkLRowAt_2 (53 + off)) = true := by decide +kernel
private theorem luChk_2_1 :
    ((List.range 4).all fun off => checkLURowAt_2 (53 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_2 53 4 (by decide +kernel)

private theorem lChk_2_2 :
    ((List.range 4).all fun off => checkLRowAt_2 (57 + off)) = true := by decide +kernel
private theorem luChk_2_2 :
    ((List.range 4).all fun off => checkLURowAt_2 (57 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_2 57 4 (by decide +kernel)

theorem lOk_2 (i : Fin 110) (_hlo : 49 ≤ i.val) (_hhi : i.val < 61) :
    checkLRow i.val (lRows_2.getD (i.val - 49) []) = true := by
  change checkLRowAt_2 i.val = true
  by_cases h_0_2 : i.val - 49 < 8
  ·
    by_cases h_0_1 : i.val - 49 < 4
    ·
      have h := List.all_eq_true.mp lChk_2_0 (i.val - 49) (List.mem_range.mpr (by omega))
      rw [show 49 + (i.val - 49) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_2_1 (i.val - 53) (List.mem_range.mpr (by omega))
      rw [show 53 + (i.val - 53) = i.val by omega] at h
      exact h
  ·
    have h := List.all_eq_true.mp lChk_2_2 (i.val - 57) (List.mem_range.mpr (by omega))
    rw [show 57 + (i.val - 57) = i.val by omega] at h
    exact h

theorem luOk_2 (i : Fin 110) (_hlo : 49 ≤ i.val) (_hhi : i.val < 61) (j : Fin 110) :
    dotSparse (lRows_2.getD (i.val - 49) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 4
        (intMod1009 (labelZ 19 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
        (tagModNat 19 (repSpec (rperm i)).i)
        (tagModNat 4 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_2 i.val = true := by
    by_cases h_0_2 : i.val - 49 < 8
    ·
      by_cases h_0_1 : i.val - 49 < 4
      ·
        have h := List.all_eq_true.mp luChk_2_0 (i.val - 49) (List.mem_range.mpr (by omega))
        rw [show 49 + (i.val - 49) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_2_1 (i.val - 53) (List.mem_range.mpr (by omega))
        rw [show 53 + (i.val - 53) = i.val by omega] at h
        exact h
    ·
      have h := List.all_eq_true.mp luChk_2_2 (i.val - 57) (List.mem_range.mpr (by omega))
      rw [show 57 + (i.val - 57) = i.val by omega] at h
      exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 19 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 19 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_2.getD (i.val - 49) []) pivL uCols = true := by
    unfold checkLURowAt_2 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 110) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_2.getD (i.val - 49) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 117 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D

#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D.lOk_2
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D.luOk_2
