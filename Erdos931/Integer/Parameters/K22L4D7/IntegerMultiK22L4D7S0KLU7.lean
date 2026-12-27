module
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_7 : List (List (Nat × Nat)) := [
  [(0,8),(1,600),(2,16),(3,8),(4,600),(16,978),(17,158),(18,481),(19,868),(20,909),(21,34),(22,847),(23,563),(24,813),(25,19),(26,44),(27,451),(28,656),(29,3),(30,599),(31,969),(32,920),(33,756),(34,496),(35,418),(36,872),(37,767),(38,607),(39,922),(47,66),(48,863),(49,857),(50,743),(51,245),(52,327),(53,591),(54,28),(55,933),(56,738),(57,274),(58,1000),(59,207),(60,630),(61,509),(62,469),(63,780),(64,334),(65,979),(66,539),(67,30),(68,868),(69,205),(70,520),(71,633),(72,729),(73,688),(74,229),(75,58),(76,137),(77,457),(78,316),(79,200),(80,783),(81,253),(82,99),(83,233),(84,124),(85,514),(86,386),(87,52),(88,1)],
  [(0,869),(1,852),(2,81),(3,116),(4,649),(5,869),(6,852),(16,413),(17,801),(18,159),(19,15),(20,798),(21,155),(22,826),(23,911),(24,844),(25,754),(26,152),(27,358),(28,468),(29,579),(30,22),(31,461),(32,350),(33,605),(34,375),(35,304),(36,27),(37,910),(38,269),(39,112),(40,473),(41,253),(42,137),(43,996),(44,936),(45,422),(46,544),(47,524),(48,693),(49,774),(50,684),(52,885),(53,829),(54,548),(55,423),(56,273),(57,341),(58,703),(59,630),(60,1004),(61,531),(62,398),(63,505),(64,332),(65,923),(66,37),(68,92),(69,249),(70,478),(71,864),(72,192),(73,731),(74,24),(75,883),(76,202),(77,70),(78,117),(79,829),(80,464),(81,712),(82,442),(83,912),(84,608),(85,212),(86,565),(87,598),(88,96),(89,1)],
  [(16,714),(17,453),(18,568),(19,94),(20,307),(21,143),(22,971),(23,907),(24,832),(25,268),(26,488),(27,620),(28,588),(29,298),(47,984),(48,882),(49,110),(50,222),(51,193),(52,230),(53,606),(54,276),(56,97),(57,235),(58,20),(59,651),(60,942),(61,852),(62,366),(63,536),(64,46),(65,280),(66,351),(67,16),(68,534),(69,795),(70,873),(71,767),(72,551),(73,113),(74,621),(75,124),(76,849),(77,318),(78,111),(79,675),(80,611),(81,426),(82,997),(83,27),(84,24),(85,151),(86,6),(87,269),(88,882),(89,924),(90,1)],
  [(3,554),(4,751),(5,321),(6,987),(7,168),(8,592),(9,221),(10,324),(11,675),(12,6),(13,123),(14,143),(15,84),(16,222),(17,582),(19,241),(20,964),(21,337),(22,21),(25,934),(26,595),(27,679),(28,388),(29,99),(30,718),(31,340),(32,849),(33,538),(34,706),(35,958),(36,801),(37,293),(38,798),(39,5),(40,331),(41,352),(42,664),(43,81),(47,999),(48,348),(49,1007),(50,99),(51,295),(52,44),(53,318),(54,791),(55,981),(56,579),(57,978),(58,300),(59,327),(60,744),(61,404),(62,687),(63,978),(64,11),(66,333),(67,702),(69,81),(70,466),(71,427),(72,100),(73,328),(74,540),(75,917),(76,835),(77,95),(78,333),(79,408),(80,253),(81,990),(82,729),(83,795),(84,485),(85,287),(86,99),(87,355),(88,756),(89,334),(90,472),(91,1)],
  [(0,505),(1,542),(2,1),(3,3),(4,225),(5,989),(6,518),(7,204),(8,165),(9,921),(10,785),(11,505),(16,183),(17,245),(18,350),(19,395),(20,748),(21,976),(22,629),(23,422),(24,499),(25,953),(26,418),(27,60),(28,436),(29,825),(30,436),(47,743),(48,830),(49,328),(50,121),(51,948),(52,896),(53,580),(55,999),(56,534),(57,55),(58,210),(59,200),(60,759),(61,567),(62,240),(63,559),(64,355),(65,424),(66,648),(67,269),(68,737),(69,25),(70,773),(71,825),(72,827),(73,984),(74,52),(75,900),(76,50),(77,351),(78,547),(79,567),(80,580),(81,776),(82,87),(83,618),(84,711),(85,274),(86,11),(87,119),(88,810),(89,827),(90,199),(91,901),(92,1)],
  [(0,505),(1,542),(2,1),(3,5),(4,375),(5,949),(6,545),(7,409),(8,405),(9,505),(16,620),(17,451),(18,963),(19,53),(20,487),(21,241),(22,38),(23,260),(24,314),(25,262),(26,908),(27,623),(28,439),(29,351),(30,604),(31,886),(32,436),(47,182),(48,485),(49,923),(50,649),(51,497),(52,359),(53,182),(54,983),(55,249),(56,757),(57,222),(58,12),(59,518),(60,387),(61,597),(62,876),(63,50),(64,252),(65,302),(66,609),(67,382),(68,30),(69,900),(70,734),(71,425),(72,938),(73,439),(74,658),(75,539),(76,300),(77,288),(78,106),(79,629),(80,314),(81,135),(82,954),(83,638),(84,316),(85,738),(86,926),(87,285),(88,721),(89,430),(90,109),(91,298),(92,444),(93,1)],
  [(16,470),(17,73),(18,1005),(19,738),(20,542),(22,146),(23,167),(24,86),(25,237),(26,941),(27,407),(28,306),(29,718),(47,832),(48,242),(49,799),(50,715),(51,734),(52,456),(53,379),(55,939),(56,793),(57,419),(58,812),(59,411),(60,483),(61,9),(62,636),(63,719),(64,518),(65,135),(66,495),(67,262),(68,565),(69,503),(70,257),(72,294),(73,70),(74,847),(75,533),(76,706),(77,255),(78,156),(79,793),(80,155),(81,978),(83,633),(84,321),(85,263),(86,394),(87,866),(88,480),(89,963),(90,75),(91,489),(92,901),(93,44),(94,1)]
]
private def checkLURowAt_7 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) colsList rs (lRows_7.getD (i - 88) []) pivL uCols

private def packedRow_7 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) rs (lRows_7.getD (i - 88) []) packedColumns

private theorem packedRow_sound_7 (i : Nat) (h : packedRow_7 i = true) :
    checkLURowAt_7 i = true := by
  unfold checkLURowAt_7
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

private def checkLRowAt_7 (i : Nat) : Bool :=
  checkLRow i (lRows_7.getD (i - 88) [])

private theorem lChk_7_0 :
    ((List.range 4).all fun off => checkLRowAt_7 (88 + off)) = true := by decide +kernel
private theorem luChk_7_0 :
    ((List.range 4).all fun off => checkLURowAt_7 (88 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_7 88 4 (by decide +kernel)

private theorem lChk_7_1 :
    ((List.range 3).all fun off => checkLRowAt_7 (92 + off)) = true := by decide +kernel
private theorem luChk_7_1 :
    ((List.range 3).all fun off => checkLURowAt_7 (92 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_7 92 3 (by decide +kernel)

theorem lOk_7 (i : Fin 132) (_hlo : 88 ≤ i.val) (_hhi : i.val < 95) :
    checkLRow i.val (lRows_7.getD (i.val - 88) []) = true := by
  change checkLRowAt_7 i.val = true
  by_cases h_0_1 : i.val - 88 < 4
  ·
    have h := List.all_eq_true.mp lChk_7_0 (i.val - 88) (List.mem_range.mpr (by omega))
    rw [show 88 + (i.val - 88) = i.val by omega] at h
    exact h
  ·
    have h := List.all_eq_true.mp lChk_7_1 (i.val - 92) (List.mem_range.mpr (by omega))
    rw [show 92 + (i.val - 92) = i.val by omega] at h
    exact h

theorem luOk_7 (i : Fin 132) (_hlo : 88 ≤ i.val) (_hhi : i.val < 95) (j : Fin 132) :
    dotSparse (lRows_7.getD (i.val - 88) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 4
        (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
        (tagModNat 22 (repSpec (rperm i)).i)
        (tagModNat 4 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_7 i.val = true := by
    by_cases h_0_1 : i.val - 88 < 4
    ·
      have h := List.all_eq_true.mp luChk_7_0 (i.val - 88) (List.mem_range.mpr (by omega))
      rw [show 88 + (i.val - 88) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp luChk_7_1 (i.val - 92) (List.mem_range.mpr (by omega))
      rw [show 92 + (i.val - 92) = i.val by omega] at h
      exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 22 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_7.getD (i.val - 88) []) pivL uCols = true := by
    unfold checkLURowAt_7 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 132) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_7.getD (i.val - 88) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 141 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.lOk_7
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.luOk_7
