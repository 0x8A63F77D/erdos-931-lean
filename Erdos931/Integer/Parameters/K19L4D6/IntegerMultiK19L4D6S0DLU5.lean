module
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_5 : List (List (Nat × Nat)) := [
  [(0,4),(3,627),(4,505),(5,150),(12,482),(13,894),(14,579),(15,794),(16,157),(17,603),(18,809),(19,477),(20,506),(21,502),(22,143),(23,600),(24,612),(25,562),(26,246),(27,436),(34,656),(35,671),(36,20),(37,895),(38,917),(39,320),(40,22),(41,178),(42,966),(43,26),(44,375),(45,222),(46,680),(47,344),(48,374),(49,947),(50,508),(51,43),(52,706),(53,429),(54,274),(55,717),(56,548),(57,274),(58,927),(59,452),(60,381),(61,538),(62,657),(63,527),(64,178),(65,449),(66,398),(67,781),(68,480),(69,211),(70,216),(71,408),(72,432),(73,4),(74,991),(75,686),(76,496),(77,127),(78,432),(79,904),(80,222),(81,1)],
  [(0,991),(1,224),(3,80),(4,67),(5,831),(6,227),(7,892),(8,244),(9,249),(10,740),(11,787),(12,163),(13,501),(14,928),(15,606),(16,323),(17,262),(18,980),(19,423),(20,174),(21,302),(22,164),(23,669),(24,246),(25,472),(26,640),(27,718),(28,146),(29,89),(30,677),(31,705),(32,81),(34,728),(35,705),(36,445),(37,430),(38,77),(39,74),(40,381),(41,759),(42,204),(43,363),(44,255),(45,838),(46,71),(47,208),(48,585),(49,684),(50,138),(51,657),(52,649),(53,351),(54,220),(55,324),(56,786),(57,591),(58,471),(59,94),(60,166),(61,163),(62,108),(63,960),(64,107),(65,344),(66,764),(67,348),(68,978),(69,407),(70,998),(71,646),(72,37),(73,934),(74,346),(75,558),(76,640),(77,470),(78,786),(79,284),(80,249),(81,178),(82,1)],
  [(0,1),(3,953),(4,697),(5,41),(6,719),(7,10),(8,974),(9,105),(10,699),(11,551),(12,835),(13,158),(14,623),(15,951),(16,308),(17,60),(18,645),(19,238),(20,702),(21,68),(22,783),(23,456),(24,854),(25,867),(26,87),(27,56),(28,876),(29,874),(30,84),(31,161),(32,165),(33,772),(34,712),(35,470),(36,339),(37,252),(38,703),(39,59),(40,944),(41,127),(42,242),(43,846),(44,974),(45,980),(46,313),(47,457),(48,421),(49,902),(50,852),(51,83),(52,308),(53,28),(54,595),(55,824),(56,39),(57,395),(58,196),(59,724),(60,903),(61,776),(62,307),(63,291),(64,538),(65,325),(66,51),(67,84),(68,94),(69,322),(70,571),(71,776),(72,505),(73,129),(74,847),(75,618),(76,654),(77,10),(78,810),(79,736),(80,237),(81,56),(82,593),(83,1)],
  [(0,1),(3,148),(4,607),(5,778),(6,558),(7,585),(8,745),(9,194),(10,248),(11,182),(12,677),(13,178),(14,293),(15,885),(16,837),(17,662),(18,779),(19,56),(20,172),(21,408),(22,944),(23,925),(24,927),(25,743),(26,224),(27,636),(28,169),(29,394),(30,569),(31,141),(32,292),(33,676),(34,495),(35,931),(36,351),(37,458),(38,769),(39,36),(40,886),(41,724),(42,133),(43,160),(44,812),(45,605),(46,378),(47,932),(48,850),(49,750),(50,416),(51,744),(52,143),(53,721),(54,303),(55,684),(56,970),(57,174),(58,171),(59,555),(60,171),(61,150),(62,498),(63,453),(64,991),(65,877),(66,72),(67,300),(68,276),(69,333),(70,580),(71,497),(72,874),(73,297),(74,871),(75,359),(76,575),(77,30),(78,888),(79,120),(80,991),(81,732),(82,79),(83,59),(84,1)],
  [(0,81),(1,1),(3,938),(4,561),(5,933),(6,155),(7,667),(8,263),(9,166),(10,181),(11,499),(12,451),(13,686),(14,535),(15,253),(16,200),(17,654),(18,587),(19,961),(20,815),(21,760),(22,789),(23,259),(24,421),(25,652),(26,991),(27,57),(28,572),(29,635),(30,684),(31,322),(32,445),(33,270),(34,9),(35,554),(36,602),(37,147),(38,265),(39,936),(40,416),(41,389),(42,983),(43,32),(44,13),(45,403),(46,994),(47,699),(48,631),(49,627),(50,534),(51,72),(52,290),(53,266),(54,787),(55,961),(56,157),(57,667),(58,484),(59,265),(60,173),(61,429),(62,669),(63,243),(65,31),(66,314),(67,860),(68,697),(69,608),(70,681),(71,771),(72,257),(73,677),(74,422),(75,818),(76,333),(77,285),(78,531),(79,476),(80,396),(81,517),(82,329),(83,215),(84,712),(85,1)],
  [(0,713),(1,96),(3,324),(4,20),(5,858),(6,799),(7,527),(8,787),(12,162),(13,937),(14,165),(15,19),(17,493),(18,357),(19,936),(20,287),(34,118),(35,15),(36,338),(37,733),(38,496),(39,880),(40,531),(41,643),(42,32),(43,47),(44,796),(45,1007),(46,872),(47,437),(48,166),(49,359),(50,911),(51,54),(52,605),(53,839),(54,304),(55,296),(56,580),(57,608),(58,809),(59,931),(60,142),(61,216),(62,918),(63,389),(64,197),(65,817),(66,23),(67,504),(68,440),(69,628),(70,275),(71,531),(72,42),(73,210),(74,322),(75,774),(76,361),(77,573),(78,866),(79,317),(80,900),(82,486),(83,587),(84,562),(85,624),(86,1)],
  [(13,671),(14,850),(15,441),(16,14),(18,947),(19,179),(34,125),(35,708),(36,921),(37,604),(38,981),(39,345),(40,221),(41,822),(42,826),(43,730),(44,540),(45,615),(46,453),(47,239),(48,886),(49,114),(50,947),(51,121),(52,462),(53,95),(54,984),(55,540),(56,940),(57,579),(58,553),(59,188),(60,457),(61,67),(62,909),(63,56),(64,394),(65,194),(66,615),(67,842),(68,909),(69,523),(70,764),(71,210),(72,634),(73,722),(74,208),(75,491),(76,721),(77,616),(78,376),(79,625),(80,495),(81,588),(82,465),(83,1005),(84,260),(85,325),(86,772),(87,1)]
]
private def checkLURowAt_5 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 110) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 19 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 19 rs.i) (tagModNat 4 rs.j) colsList rs (lRows_5.getD (i - 81) []) pivL uCols

private def packedRow_5 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 110) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 19 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 19 rs.i) (tagModNat 4 rs.j) rs (lRows_5.getD (i - 81) []) packedColumns

private theorem packedRow_sound_5 (i : Nat) (h : packedRow_5 i = true) :
    checkLURowAt_5 i = true := by
  unfold checkLURowAt_5
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

private def checkLRowAt_5 (i : Nat) : Bool :=
  checkLRow i (lRows_5.getD (i - 81) [])

private theorem lChk_5_0 :
    ((List.range 4).all fun off => checkLRowAt_5 (81 + off)) = true := by decide +kernel
private theorem luChk_5_0 :
    ((List.range 4).all fun off => checkLURowAt_5 (81 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_5 81 4 (by decide +kernel)

private theorem lChk_5_1 :
    ((List.range 3).all fun off => checkLRowAt_5 (85 + off)) = true := by decide +kernel
private theorem luChk_5_1 :
    ((List.range 3).all fun off => checkLURowAt_5 (85 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_5 85 3 (by decide +kernel)

theorem lOk_5 (i : Fin 110) (_hlo : 81 ≤ i.val) (_hhi : i.val < 88) :
    checkLRow i.val (lRows_5.getD (i.val - 81) []) = true := by
  change checkLRowAt_5 i.val = true
  by_cases h_0_1 : i.val - 81 < 4
  ·
    have h := List.all_eq_true.mp lChk_5_0 (i.val - 81) (List.mem_range.mpr (by omega))
    rw [show 81 + (i.val - 81) = i.val by omega] at h
    exact h
  ·
    have h := List.all_eq_true.mp lChk_5_1 (i.val - 85) (List.mem_range.mpr (by omega))
    rw [show 85 + (i.val - 85) = i.val by omega] at h
    exact h

theorem luOk_5 (i : Fin 110) (_hlo : 81 ≤ i.val) (_hhi : i.val < 88) (j : Fin 110) :
    dotSparse (lRows_5.getD (i.val - 81) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 4
        (intMod1009 (labelZ 19 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
        (tagModNat 19 (repSpec (rperm i)).i)
        (tagModNat 4 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_5 i.val = true := by
    by_cases h_0_1 : i.val - 81 < 4
    ·
      have h := List.all_eq_true.mp luChk_5_0 (i.val - 81) (List.mem_range.mpr (by omega))
      rw [show 81 + (i.val - 81) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp luChk_5_1 (i.val - 85) (List.mem_range.mpr (by omega))
      rw [show 85 + (i.val - 85) = i.val by omega] at h
      exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 19 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 19 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_5.getD (i.val - 81) []) pivL uCols = true := by
    unfold checkLURowAt_5 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 110) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_5.getD (i.val - 81) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 117 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D

#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D.lOk_5
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D.luOk_5
