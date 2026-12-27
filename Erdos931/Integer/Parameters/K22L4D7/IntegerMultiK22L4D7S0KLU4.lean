module
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_4 : List (List (Nat × Nat)) := [
  [(16,796),(17,133),(18,282),(19,494),(20,279),(21,288),(22,881),(23,666),(24,818),(25,940),(26,348),(27,788),(28,598),(29,645),(47,605),(48,676),(49,784),(50,974),(51,125),(52,225),(53,710),(54,409),(55,237),(56,521),(57,279),(58,203),(59,847),(60,615),(61,682),(62,775),(63,219),(64,565),(65,841),(66,1)],
  [(0,8),(1,600),(2,16),(3,224),(4,656),(5,8),(6,600),(16,563),(17,186),(18,396),(19,559),(20,967),(21,906),(22,206),(23,797),(24,887),(25,763),(26,174),(27,287),(28,101),(29,151),(30,104),(31,253),(32,829),(33,842),(34,672),(35,795),(36,678),(37,541),(38,813),(39,346),(40,218),(41,187),(42,189),(43,122),(44,297),(45,619),(46,95),(47,366),(48,208),(49,547),(50,141),(51,446),(52,919),(53,465),(54,184),(55,708),(56,614),(57,531),(58,617),(59,156),(60,877),(61,554),(62,682),(63,969),(64,878),(65,506),(66,918),(67,1)],
  [(0,505),(1,542),(2,1),(3,515),(4,283),(5,729),(6,189),(7,817),(8,735),(9,675),(10,320),(11,529),(12,176),(13,505),(16,945),(17,901),(18,756),(19,731),(20,813),(21,903),(22,62),(23,734),(24,150),(25,20),(26,843),(27,602),(28,594),(29,136),(30,100),(31,831),(32,551),(34,273),(35,781),(36,523),(37,784),(47,756),(48,820),(49,759),(50,622),(51,764),(52,15),(53,241),(54,636),(55,925),(56,578),(57,341),(58,323),(59,890),(60,578),(61,429),(62,742),(63,347),(64,735),(65,448),(66,86),(67,285),(68,1)],
  [(3,379),(4,173),(5,164),(6,192),(7,711),(8,857),(9,328),(10,819),(11,439),(12,160),(13,373),(14,784),(15,58),(16,331),(17,997),(18,611),(19,159),(20,116),(21,419),(22,71),(25,595),(26,415),(27,556),(28,979),(29,552),(30,491),(31,833),(32,80),(33,295),(34,970),(35,829),(36,434),(37,799),(38,301),(39,119),(40,859),(41,445),(42,653),(43,462),(44,870),(45,31),(46,436),(47,998),(48,548),(49,127),(50,510),(51,284),(52,656),(53,163),(54,70),(55,378),(56,422),(57,573),(58,122),(59,87),(60,666),(61,572),(62,535),(63,754),(64,209),(65,552),(66,357),(67,1006),(68,985),(69,1)],
  [(16,916),(17,460),(18,418),(19,795),(20,254),(21,207),(22,137),(23,467),(24,893),(25,595),(26,899),(27,370),(28,243),(29,518),(47,653),(48,427),(49,1005),(50,175),(51,611),(52,624),(53,388),(55,546),(56,279),(57,55),(58,16),(59,836),(60,851),(61,570),(62,537),(63,276),(64,464),(65,964),(66,756),(67,700),(68,29),(69,785),(70,1)],
  [(0,505),(1,542),(2,1),(3,14),(4,41),(5,505),(6,542),(16,862),(17,68),(18,49),(19,815),(20,882),(21,321),(22,292),(23,1007),(24,976),(25,658),(26,963),(27,90),(28,948),(29,293),(30,511),(31,205),(32,241),(33,431),(34,42),(35,365),(36,673),(37,223),(38,240),(39,400),(40,392),(41,327),(42,201),(43,386),(44,460),(45,354),(46,69),(47,634),(48,620),(49,472),(50,175),(51,809),(52,559),(53,905),(54,812),(55,376),(56,188),(57,85),(58,53),(59,396),(60,999),(61,770),(62,335),(63,494),(64,885),(65,747),(66,838),(67,744),(68,802),(69,892),(70,373),(71,1)],
  [(16,477),(17,256),(18,175),(19,1003),(20,610),(21,77),(22,444),(23,325),(24,901),(25,356),(26,520),(27,525),(28,151),(29,76),(47,782),(48,984),(49,199),(50,632),(51,109),(52,855),(53,47),(54,367),(55,17),(56,756),(57,924),(58,180),(59,400),(60,475),(61,546),(62,850),(63,932),(64,439),(65,533),(66,689),(67,963),(68,149),(69,732),(70,74),(71,392),(72,1)],
  [(16,670),(17,902),(18,488),(19,713),(20,566),(21,736),(22,550),(23,152),(24,930),(25,828),(26,328),(27,759),(28,833),(29,343),(47,780),(48,423),(49,706),(50,962),(51,27),(52,435),(53,1008),(54,464),(55,851),(56,719),(57,627),(58,671),(59,228),(60,826),(61,786),(62,622),(63,876),(64,12),(65,237),(66,932),(67,460),(68,832),(69,132),(70,249),(71,901),(72,55),(73,1)],
  [(3,484),(4,168),(5,158),(6,797),(7,628),(8,243),(9,875),(10,159),(11,240),(12,140),(13,982),(14,463),(15,48),(16,4),(17,218),(18,878),(19,711),(20,561),(21,563),(22,815),(25,239),(26,62),(27,554),(28,127),(29,144),(30,350),(31,1004),(32,925),(33,739),(34,817),(35,296),(36,191),(37,363),(38,477),(39,462),(40,536),(41,212),(42,81),(47,170),(48,453),(49,688),(50,117),(51,71),(52,202),(53,152),(54,196),(55,291),(56,203),(57,673),(58,344),(59,17),(60,639),(61,269),(62,648),(63,114),(64,88),(65,656),(66,108),(67,221),(68,826),(69,383),(70,193),(71,838),(72,428),(73,404),(74,1)]
]
private def checkLURowAt_4 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) colsList rs (lRows_4.getD (i - 66) []) pivL uCols

private def packedRow_4 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) rs (lRows_4.getD (i - 66) []) packedColumns

private theorem packedRow_sound_4 (i : Nat) (h : packedRow_4 i = true) :
    checkLURowAt_4 i = true := by
  unfold checkLURowAt_4
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

private def checkLRowAt_4 (i : Nat) : Bool :=
  checkLRow i (lRows_4.getD (i - 66) [])

private theorem lChk_4_0 :
    ((List.range 4).all fun off => checkLRowAt_4 (66 + off)) = true := by decide +kernel
private theorem luChk_4_0 :
    ((List.range 4).all fun off => checkLURowAt_4 (66 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_4 66 4 (by decide +kernel)

private theorem lChk_4_1 :
    ((List.range 4).all fun off => checkLRowAt_4 (70 + off)) = true := by decide +kernel
private theorem luChk_4_1 :
    ((List.range 4).all fun off => checkLURowAt_4 (70 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_4 70 4 (by decide +kernel)

private theorem lChk_4_2 :
    ((List.range 1).all fun off => checkLRowAt_4 (74 + off)) = true := by decide +kernel
private theorem luChk_4_2 :
    ((List.range 1).all fun off => checkLURowAt_4 (74 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_4 74 1 (by decide +kernel)

theorem lOk_4 (i : Fin 132) (_hlo : 66 ≤ i.val) (_hhi : i.val < 75) :
    checkLRow i.val (lRows_4.getD (i.val - 66) []) = true := by
  change checkLRowAt_4 i.val = true
  by_cases h_0_2 : i.val - 66 < 8
  ·
    by_cases h_0_1 : i.val - 66 < 4
    ·
      have h := List.all_eq_true.mp lChk_4_0 (i.val - 66) (List.mem_range.mpr (by omega))
      rw [show 66 + (i.val - 66) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_4_1 (i.val - 70) (List.mem_range.mpr (by omega))
      rw [show 70 + (i.val - 70) = i.val by omega] at h
      exact h
  ·
    have h := List.all_eq_true.mp lChk_4_2 (i.val - 74) (List.mem_range.mpr (by omega))
    rw [show 74 + (i.val - 74) = i.val by omega] at h
    exact h

theorem luOk_4 (i : Fin 132) (_hlo : 66 ≤ i.val) (_hhi : i.val < 75) (j : Fin 132) :
    dotSparse (lRows_4.getD (i.val - 66) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 4
        (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
        (tagModNat 22 (repSpec (rperm i)).i)
        (tagModNat 4 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_4 i.val = true := by
    by_cases h_0_2 : i.val - 66 < 8
    ·
      by_cases h_0_1 : i.val - 66 < 4
      ·
        have h := List.all_eq_true.mp luChk_4_0 (i.val - 66) (List.mem_range.mpr (by omega))
        rw [show 66 + (i.val - 66) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_4_1 (i.val - 70) (List.mem_range.mpr (by omega))
        rw [show 70 + (i.val - 70) = i.val by omega] at h
        exact h
    ·
      have h := List.all_eq_true.mp luChk_4_2 (i.val - 74) (List.mem_range.mpr (by omega))
      rw [show 74 + (i.val - 74) = i.val by omega] at h
      exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 22 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_4.getD (i.val - 66) []) pivL uCols = true := by
    unfold checkLURowAt_4 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 132) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_4.getD (i.val - 66) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 141 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.lOk_4
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.luOk_4
