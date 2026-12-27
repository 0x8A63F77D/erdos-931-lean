module
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_3 : List (List (Nat × Nat)) := [
  [(0,125),(1,14),(3,5),(4,824),(5,115),(6,834),(7,308),(8,772),(9,457),(10,803),(11,869),(12,830),(13,755),(14,880),(15,453),(16,393),(17,580),(18,723),(19,939),(20,137),(21,145),(22,767),(23,231),(24,646),(25,534),(26,40),(27,171),(28,892),(29,447),(30,736),(31,990),(32,951),(34,839),(35,474),(36,595),(37,564),(38,690),(40,532),(41,539),(42,238),(43,44),(44,634),(45,446),(46,780),(47,367),(48,662),(49,1002),(50,410),(51,250),(52,18),(53,224),(54,394),(55,838),(56,566),(57,269),(59,780),(60,789),(61,1)],
  [(13,286),(14,966),(15,487),(16,97),(17,229),(18,90),(19,255),(34,986),(35,198),(36,960),(37,343),(38,852),(39,770),(40,989),(41,966),(42,140),(43,439),(44,957),(45,721),(46,780),(47,723),(48,944),(49,45),(50,582),(51,288),(52,723),(53,512),(54,530),(55,678),(56,992),(57,155),(58,376),(59,978),(60,669),(61,900),(62,1)],
  [(13,882),(14,338),(15,159),(16,169),(17,170),(18,591),(19,641),(34,1004),(35,561),(36,516),(37,498),(38,495),(39,153),(40,682),(41,743),(42,264),(43,795),(44,809),(45,740),(46,677),(47,1006),(48,705),(49,705),(50,221),(51,348),(52,716),(53,551),(54,775),(55,129),(56,793),(57,583),(58,729),(59,519),(60,552),(61,836),(62,553),(63,1)],
  [(13,974),(14,299),(15,948),(16,710),(17,726),(18,984),(19,827),(34,589),(35,914),(36,479),(37,454),(38,437),(39,115),(40,993),(41,839),(42,843),(43,182),(44,720),(45,817),(46,114),(47,3),(48,876),(49,484),(50,848),(51,550),(52,480),(54,142),(55,699),(56,649),(57,682),(58,227),(59,869),(60,999),(61,921),(62,552),(63,817),(64,1)],
  [(0,10),(3,842),(4,567),(5,558),(6,523),(7,314),(8,139),(9,505),(12,479),(13,726),(14,910),(15,437),(16,977),(17,69),(18,791),(19,911),(20,63),(21,336),(22,800),(23,192),(24,911),(25,784),(34,255),(35,616),(36,834),(37,857),(38,378),(39,639),(40,130),(41,118),(42,953),(43,795),(44,251),(45,306),(46,426),(47,220),(48,286),(49,743),(50,598),(51,993),(52,811),(53,849),(54,618),(55,973),(56,897),(57,882),(58,878),(59,624),(60,36),(61,98),(62,791),(63,14),(64,561),(65,1)],
  [(0,574),(1,32),(3,12),(5,252),(12,555),(13,441),(14,136),(15,226),(16,850),(17,669),(18,853),(19,61),(20,392),(21,300),(22,796),(23,287),(34,324),(35,834),(36,680),(37,797),(38,992),(39,288),(40,851),(41,368),(42,683),(43,381),(44,533),(45,587),(46,701),(47,702),(48,165),(50,958),(51,869),(52,1000),(53,976),(54,945),(55,758),(56,348),(57,755),(58,531),(59,339),(60,352),(61,907),(62,6),(63,882),(64,818),(65,211),(66,1)],
  [(0,972),(1,12),(3,162),(4,296),(5,359),(6,87),(7,109),(8,505),(9,398),(10,869),(12,371),(13,989),(14,872),(15,921),(16,975),(17,846),(18,742),(19,513),(20,134),(21,197),(22,269),(23,278),(24,591),(25,627),(26,946),(34,117),(35,427),(36,800),(37,185),(38,360),(39,970),(40,996),(41,796),(42,214),(43,717),(44,937),(45,887),(46,33),(47,121),(48,402),(49,733),(50,941),(51,9),(52,469),(53,552),(54,220),(55,444),(56,430),(57,762),(58,398),(59,515),(60,973),(61,917),(62,488),(63,543),(64,2),(65,618),(66,293),(67,1)],
  [(13,14),(14,629),(15,925),(16,641),(17,603),(18,105),(19,441),(34,471),(35,646),(36,466),(37,377),(38,469),(39,462),(40,1005),(41,656),(42,132),(43,97),(44,429),(45,127),(46,277),(47,230),(48,772),(49,69),(50,77),(51,718),(52,627),(53,785),(54,662),(55,394),(56,154),(57,591),(58,908),(59,458),(60,873),(61,584),(62,667),(63,507),(64,201),(65,640),(66,482),(67,620),(68,1)],
  [(0,648),(1,8),(3,48),(4,454),(5,29),(6,869),(12,458),(13,35),(14,308),(15,77),(16,156),(17,250),(18,995),(19,51),(20,201),(21,469),(22,951),(34,304),(35,496),(36,71),(37,232),(38,270),(39,1002),(40,868),(41,181),(42,124),(43,189),(44,376),(45,372),(46,438),(47,892),(48,57),(49,25),(50,993),(51,464),(52,124),(53,154),(54,463),(55,508),(56,810),(57,697),(58,473),(59,388),(60,846),(61,336),(62,225),(63,210),(64,100),(65,530),(67,843),(68,577),(69,1)],
  [(0,192),(3,452),(4,502),(5,154),(6,168),(7,628),(8,836),(9,525),(10,8),(12,232),(13,215),(14,9),(15,709),(16,672),(17,289),(18,663),(19,655),(20,450),(21,14),(22,813),(23,30),(24,42),(25,946),(26,436),(34,45),(35,275),(36,185),(37,840),(38,358),(39,123),(40,522),(41,575),(42,314),(43,930),(44,620),(45,874),(46,835),(48,549),(49,145),(50,24),(51,6),(52,915),(53,769),(54,878),(55,332),(56,759),(57,274),(58,856),(59,840),(60,927),(61,577),(62,52),(63,938),(64,613),(65,958),(66,678),(67,430),(68,122),(69,143),(70,1)],
  [(13,420),(14,586),(15,567),(16,12),(17,111),(18,343),(19,494),(34,426),(35,140),(36,858),(37,932),(38,825),(39,357),(40,815),(41,824),(42,576),(43,864),(44,397),(45,551),(46,379),(47,78),(48,30),(49,678),(50,262),(51,144),(52,112),(53,605),(54,488),(55,309),(56,146),(57,148),(58,29),(59,451),(61,819),(62,251),(63,732),(64,402),(65,299),(66,455),(67,419),(68,512),(69,563),(70,339),(71,1)]
]
private def checkLURowAt_3 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 110) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 19 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 19 rs.i) (tagModNat 4 rs.j) colsList rs (lRows_3.getD (i - 61) []) pivL uCols

private def packedRow_3 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 110) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 19 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 19 rs.i) (tagModNat 4 rs.j) rs (lRows_3.getD (i - 61) []) packedColumns

private theorem packedRow_sound_3 (i : Nat) (h : packedRow_3 i = true) :
    checkLURowAt_3 i = true := by
  unfold checkLURowAt_3
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

private def checkLRowAt_3 (i : Nat) : Bool :=
  checkLRow i (lRows_3.getD (i - 61) [])

private theorem lChk_3_0 :
    ((List.range 4).all fun off => checkLRowAt_3 (61 + off)) = true := by decide +kernel
private theorem luChk_3_0 :
    ((List.range 4).all fun off => checkLURowAt_3 (61 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_3 61 4 (by decide +kernel)

private theorem lChk_3_1 :
    ((List.range 4).all fun off => checkLRowAt_3 (65 + off)) = true := by decide +kernel
private theorem luChk_3_1 :
    ((List.range 4).all fun off => checkLURowAt_3 (65 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_3 65 4 (by decide +kernel)

private theorem lChk_3_2 :
    ((List.range 3).all fun off => checkLRowAt_3 (69 + off)) = true := by decide +kernel
private theorem luChk_3_2 :
    ((List.range 3).all fun off => checkLURowAt_3 (69 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_3 69 3 (by decide +kernel)

theorem lOk_3 (i : Fin 110) (_hlo : 61 ≤ i.val) (_hhi : i.val < 72) :
    checkLRow i.val (lRows_3.getD (i.val - 61) []) = true := by
  change checkLRowAt_3 i.val = true
  by_cases h_0_2 : i.val - 61 < 8
  ·
    by_cases h_0_1 : i.val - 61 < 4
    ·
      have h := List.all_eq_true.mp lChk_3_0 (i.val - 61) (List.mem_range.mpr (by omega))
      rw [show 61 + (i.val - 61) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_3_1 (i.val - 65) (List.mem_range.mpr (by omega))
      rw [show 65 + (i.val - 65) = i.val by omega] at h
      exact h
  ·
    have h := List.all_eq_true.mp lChk_3_2 (i.val - 69) (List.mem_range.mpr (by omega))
    rw [show 69 + (i.val - 69) = i.val by omega] at h
    exact h

theorem luOk_3 (i : Fin 110) (_hlo : 61 ≤ i.val) (_hhi : i.val < 72) (j : Fin 110) :
    dotSparse (lRows_3.getD (i.val - 61) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 4
        (intMod1009 (labelZ 19 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
        (tagModNat 19 (repSpec (rperm i)).i)
        (tagModNat 4 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_3 i.val = true := by
    by_cases h_0_2 : i.val - 61 < 8
    ·
      by_cases h_0_1 : i.val - 61 < 4
      ·
        have h := List.all_eq_true.mp luChk_3_0 (i.val - 61) (List.mem_range.mpr (by omega))
        rw [show 61 + (i.val - 61) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_3_1 (i.val - 65) (List.mem_range.mpr (by omega))
        rw [show 65 + (i.val - 65) = i.val by omega] at h
        exact h
    ·
      have h := List.all_eq_true.mp luChk_3_2 (i.val - 69) (List.mem_range.mpr (by omega))
      rw [show 69 + (i.val - 69) = i.val by omega] at h
      exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 19 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 19 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_3.getD (i.val - 61) []) pivL uCols = true := by
    unfold checkLURowAt_3 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 110) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_3.getD (i.val - 61) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 117 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D

#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D.lOk_3
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D.luOk_3
