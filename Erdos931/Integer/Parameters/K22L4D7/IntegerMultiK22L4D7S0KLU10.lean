module
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_10 : List (List (Nat × Nat)) := [
  [(3,414),(4,594),(5,159),(6,272),(7,928),(8,147),(9,966),(10,184),(11,261),(12,329),(13,2),(14,654),(15,973),(16,122),(17,46),(18,435),(19,474),(20,11),(21,85),(22,807),(25,496),(26,754),(27,800),(28,674),(29,907),(30,415),(31,197),(32,362),(33,383),(34,740),(35,556),(36,245),(37,963),(39,572),(40,332),(41,805),(42,996),(43,757),(44,470),(45,478),(46,679),(47,348),(48,97),(49,370),(50,936),(51,239),(52,737),(53,756),(54,484),(55,631),(56,345),(57,834),(58,877),(59,462),(60,627),(61,393),(62,273),(63,868),(64,60),(65,764),(66,412),(67,337),(68,746),(70,955),(71,685),(72,686),(73,19),(74,432),(75,129),(76,211),(77,826),(78,984),(79,749),(80,954),(81,620),(82,318),(83,358),(84,187),(85,675),(86,11),(87,233),(89,611),(90,111),(91,901),(92,413),(93,503),(94,112),(95,670),(96,313),(97,92),(98,841),(99,592),(100,772),(101,771),(102,826),(103,956),(104,315),(105,683),(106,878),(107,1)],
  [(0,505),(1,542),(2,1),(3,527),(4,174),(5,698),(6,891),(7,695),(8,666),(9,274),(10,43),(11,182),(12,257),(13,342),(14,505),(16,130),(17,600),(18,784),(19,1003),(20,769),(21,882),(22,690),(23,584),(24,780),(25,1001),(26,61),(27,828),(28,809),(29,885),(30,842),(31,644),(32,693),(33,158),(34,467),(35,260),(36,946),(37,455),(38,42),(39,230),(40,55),(41,826),(42,962),(43,691),(44,805),(45,946),(47,991),(48,394),(49,206),(50,910),(51,521),(52,537),(53,126),(54,686),(55,781),(56,206),(57,264),(58,426),(59,625),(60,654),(61,469),(62,724),(63,973),(64,466),(65,96),(66,750),(67,245),(68,973),(69,187),(70,772),(71,894),(72,419),(73,231),(74,673),(75,865),(76,366),(77,996),(78,871),(79,962),(80,50),(81,442),(82,62),(83,903),(84,308),(85,964),(86,996),(87,899),(88,331),(89,523),(90,104),(91,193),(92,941),(93,922),(94,307),(95,706),(96,806),(97,968),(98,210),(99,355),(100,702),(101,278),(102,288),(103,857),(104,499),(105,916),(106,991),(107,531),(108,1)],
  [(16,185),(17,401),(18,558),(19,209),(20,287),(21,489),(23,67),(24,516),(25,173),(26,441),(27,376),(28,992),(29,453),(47,490),(48,611),(49,245),(50,814),(51,12),(52,335),(53,604),(54,945),(55,455),(56,891),(57,778),(58,210),(59,1004),(60,705),(61,239),(62,562),(63,652),(64,328),(65,865),(66,987),(67,408),(68,400),(69,840),(70,871),(71,502),(72,113),(73,657),(74,495),(75,785),(76,522),(77,880),(78,203),(79,123),(80,611),(81,409),(82,265),(83,269),(84,564),(85,592),(86,865),(87,423),(88,468),(89,261),(90,172),(91,17),(92,251),(93,513),(94,572),(95,117),(96,432),(97,588),(98,672),(99,587),(100,678),(101,425),(102,54),(103,607),(104,248),(105,826),(106,238),(107,604),(108,127),(109,1)],
  [(0,505),(1,542),(2,1),(3,527),(4,174),(5,698),(6,891),(7,695),(8,666),(9,274),(10,43),(11,182),(12,257),(13,342),(14,505),(16,812),(17,153),(18,474),(19,999),(20,541),(21,81),(22,749),(23,360),(24,851),(25,699),(26,784),(27,68),(28,657),(29,219),(30,842),(31,644),(32,693),(33,158),(34,467),(35,260),(36,946),(37,455),(38,42),(39,230),(40,55),(41,826),(42,962),(43,691),(44,805),(45,946),(47,919),(48,528),(49,652),(50,560),(51,688),(52,731),(53,79),(54,403),(55,758),(56,463),(57,748),(58,455),(59,300),(60,409),(61,62),(62,461),(63,691),(64,121),(65,68),(66,147),(67,489),(68,922),(69,659),(70,557),(71,1005),(72,498),(73,700),(74,471),(75,299),(76,702),(77,537),(78,696),(79,413),(80,602),(81,31),(82,533),(83,281),(84,201),(85,920),(86,16),(87,357),(88,384),(89,450),(90,375),(92,934),(93,49),(94,32),(95,364),(96,835),(97,651),(98,781),(99,197),(100,3),(101,626),(102,967),(103,611),(104,1001),(105,849),(106,876),(107,166),(108,320),(109,792),(110,1)],
  [(0,869),(1,852),(2,81),(3,618),(4,448),(5,656),(6,678),(7,506),(8,726),(9,869),(16,309),(17,607),(18,280),(19,826),(20,183),(21,438),(22,145),(23,323),(24,57),(25,807),(26,619),(27,25),(28,554),(29,505),(30,492),(31,127),(32,1),(47,34),(48,785),(49,586),(50,543),(51,11),(52,531),(53,685),(54,860),(55,230),(56,473),(57,828),(58,452),(59,66),(60,491),(61,573),(62,76),(64,141),(65,40),(66,393),(67,463),(68,821),(69,358),(70,581),(71,853),(72,591),(73,672),(74,152),(75,396),(76,767),(77,476),(78,824),(79,1008),(80,295),(81,260),(82,672),(83,294),(84,763),(85,229),(86,405),(87,952),(88,788),(89,313),(90,454),(91,482),(92,658),(93,748),(94,161),(95,374),(96,260),(97,499),(98,936),(99,564),(100,944),(101,854),(102,936),(103,52),(104,164),(105,888),(106,688),(107,812),(108,781),(109,265),(110,877),(111,1)]
]
private def checkLURowAt_10 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) colsList rs (lRows_10.getD (i - 107) []) pivL uCols

private def packedRow_10 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) rs (lRows_10.getD (i - 107) []) packedColumns

private theorem packedRow_sound_10 (i : Nat) (h : packedRow_10 i = true) :
    checkLURowAt_10 i = true := by
  unfold checkLURowAt_10
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

private def checkLRowAt_10 (i : Nat) : Bool :=
  checkLRow i (lRows_10.getD (i - 107) [])

private theorem lChk_10_0 :
    ((List.range 4).all fun off => checkLRowAt_10 (107 + off)) = true := by decide +kernel
private theorem luChk_10_0 :
    ((List.range 4).all fun off => checkLURowAt_10 (107 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_10 107 4 (by decide +kernel)

private theorem lChk_10_1 :
    ((List.range 1).all fun off => checkLRowAt_10 (111 + off)) = true := by decide +kernel
private theorem luChk_10_1 :
    ((List.range 1).all fun off => checkLURowAt_10 (111 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_10 111 1 (by decide +kernel)

theorem lOk_10 (i : Fin 132) (_hlo : 107 ≤ i.val) (_hhi : i.val < 112) :
    checkLRow i.val (lRows_10.getD (i.val - 107) []) = true := by
  change checkLRowAt_10 i.val = true
  by_cases h_0_1 : i.val - 107 < 4
  ·
    have h := List.all_eq_true.mp lChk_10_0 (i.val - 107) (List.mem_range.mpr (by omega))
    rw [show 107 + (i.val - 107) = i.val by omega] at h
    exact h
  ·
    have h := List.all_eq_true.mp lChk_10_1 (i.val - 111) (List.mem_range.mpr (by omega))
    rw [show 111 + (i.val - 111) = i.val by omega] at h
    exact h

theorem luOk_10 (i : Fin 132) (_hlo : 107 ≤ i.val) (_hhi : i.val < 112) (j : Fin 132) :
    dotSparse (lRows_10.getD (i.val - 107) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 4
        (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
        (tagModNat 22 (repSpec (rperm i)).i)
        (tagModNat 4 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_10 i.val = true := by
    by_cases h_0_1 : i.val - 107 < 4
    ·
      have h := List.all_eq_true.mp luChk_10_0 (i.val - 107) (List.mem_range.mpr (by omega))
      rw [show 107 + (i.val - 107) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp luChk_10_1 (i.val - 111) (List.mem_range.mpr (by omega))
      rw [show 111 + (i.val - 111) = i.val by omega] at h
      exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 22 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_10.getD (i.val - 107) []) pivL uCols = true := by
    unfold checkLURowAt_10 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 132) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_10.getD (i.val - 107) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 141 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.lOk_10
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.luOk_10
