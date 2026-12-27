module
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_5 : List (List (Nat × Nat)) := [
  [(0,8),(1,600),(2,16),(3,168),(4,492),(5,565),(6,1006),(7,964),(8,661),(9,710),(10,75),(11,392),(12,798),(13,8),(16,408),(17,236),(18,272),(19,127),(20,316),(21,405),(22,837),(23,524),(24,396),(25,823),(26,369),(27,479),(28,732),(29,799),(30,591),(31,179),(32,744),(34,332),(35,388),(36,296),(37,436),(47,84),(48,767),(49,726),(50,994),(51,314),(52,923),(53,838),(54,407),(55,699),(56,929),(57,670),(58,325),(59,396),(60,856),(61,907),(62,274),(63,844),(64,104),(65,1006),(66,867),(67,146),(68,508),(69,768),(70,5),(71,748),(72,448),(73,662),(74,167),(75,1)],
  [(0,787),(1,515),(2,287),(3,100),(4,977),(5,860),(6,532),(7,174),(8,469),(9,433),(10,79),(11,921),(12,918),(13,511),(14,787),(17,232),(18,375),(19,149),(20,60),(21,366),(22,50),(23,357),(24,776),(25,219),(26,971),(27,224),(28,277),(29,181),(30,503),(31,181),(32,118),(33,950),(34,841),(35,963),(36,81),(37,424),(38,955),(39,425),(40,650),(41,956),(42,637),(43,553),(44,983),(45,81),(47,858),(48,894),(49,480),(50,52),(51,112),(52,350),(53,997),(54,934),(55,479),(56,649),(57,173),(58,265),(59,105),(60,255),(61,645),(63,628),(64,984),(65,464),(66,195),(67,278),(68,579),(69,143),(70,198),(71,278),(72,513),(73,48),(74,760),(75,581),(76,1)],
  [(0,505),(1,542),(2,1),(3,14),(4,41),(5,505),(6,542),(16,521),(17,619),(18,201),(19,337),(20,565),(21,431),(22,739),(23,998),(24,1000),(25,280),(26,25),(27,754),(28,867),(29,43),(30,511),(31,205),(32,241),(33,431),(34,42),(35,365),(36,673),(37,223),(38,240),(39,400),(40,392),(41,327),(42,201),(43,386),(44,460),(45,354),(46,69),(47,246),(48,714),(49,308),(50,105),(51,750),(52,579),(53,126),(54,777),(55,558),(56,926),(57,186),(58,882),(59,541),(60,829),(61,463),(62,239),(63,781),(64,688),(65,258),(66,978),(67,315),(68,574),(69,546),(70,255),(71,358),(72,272),(73,353),(74,3),(75,737),(76,359),(77,1)],
  [(3,883),(4,640),(5,841),(6,517),(7,750),(8,755),(9,739),(10,575),(11,895),(12,64),(13,119),(14,180),(15,671),(16,415),(17,496),(18,942),(19,198),(20,702),(21,901),(22,245),(25,937),(26,284),(27,118),(28,636),(29,972),(30,536),(31,211),(32,984),(33,506),(34,601),(35,784),(36,797),(37,244),(38,234),(39,51),(40,436),(47,660),(48,793),(49,822),(50,423),(51,190),(52,413),(53,925),(54,58),(55,435),(56,727),(57,661),(58,518),(59,960),(60,646),(61,278),(62,802),(63,857),(64,297),(65,972),(66,342),(67,51),(68,803),(69,419),(70,297),(71,90),(72,42),(73,684),(74,356),(75,867),(76,405),(77,232),(78,1)],
  [(0,869),(1,852),(2,81),(3,116),(4,649),(5,869),(6,852),(16,35),(17,27),(18,986),(19,262),(20,556),(21,583),(22,801),(23,992),(24,489),(25,962),(26,632),(27,433),(28,542),(29,665),(30,22),(31,461),(32,350),(33,605),(34,375),(35,304),(36,27),(37,910),(38,269),(39,112),(40,473),(41,253),(42,137),(43,996),(44,936),(45,422),(46,544),(47,989),(48,266),(49,27),(50,992),(51,325),(52,814),(53,13),(54,863),(55,935),(56,736),(57,314),(58,625),(59,750),(60,311),(61,10),(62,550),(63,165),(64,264),(65,502),(66,146),(67,266),(68,238),(69,480),(70,971),(71,762),(72,587),(73,789),(74,255),(75,18),(76,345),(77,74),(78,942),(79,1)],
  [(0,869),(1,852),(2,81),(3,763),(4,1007),(5,306),(6,790),(7,137),(8,723),(9,973),(10,68),(11,499),(12,688),(13,95),(14,869),(16,631),(17,965),(18,578),(19,405),(20,469),(21,549),(22,89),(23,212),(24,715),(27,996),(28,629),(29,434),(30,599),(31,705),(32,638),(33,690),(34,494),(35,880),(36,951),(37,531),(38,375),(39,468),(40,419),(41,312),(42,229),(43,476),(44,629),(45,951),(47,270),(48,809),(49,834),(50,126),(51,783),(52,32),(53,363),(54,809),(55,990),(56,890),(57,424),(58,634),(59,32),(60,249),(61,167),(62,645),(63,699),(64,323),(65,209),(66,546),(67,164),(68,486),(69,572),(70,914),(71,258),(72,547),(73,861),(74,387),(75,527),(76,821),(77,680),(78,247),(79,79),(80,1)]
]
private def checkLURowAt_5 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) colsList rs (lRows_5.getD (i - 75) []) pivL uCols

private def packedRow_5 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) rs (lRows_5.getD (i - 75) []) packedColumns

private theorem packedRow_sound_5 (i : Nat) (h : packedRow_5 i = true) :
    checkLURowAt_5 i = true := by
  unfold checkLURowAt_5
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

private def checkLRowAt_5 (i : Nat) : Bool :=
  checkLRow i (lRows_5.getD (i - 75) [])

private theorem lChk_5_0 :
    ((List.range 4).all fun off => checkLRowAt_5 (75 + off)) = true := by decide +kernel
private theorem luChk_5_0 :
    ((List.range 4).all fun off => checkLURowAt_5 (75 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_5 75 4 (by decide +kernel)

private theorem lChk_5_1 :
    ((List.range 2).all fun off => checkLRowAt_5 (79 + off)) = true := by decide +kernel
private theorem luChk_5_1 :
    ((List.range 2).all fun off => checkLURowAt_5 (79 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_5 79 2 (by decide +kernel)

theorem lOk_5 (i : Fin 132) (_hlo : 75 ≤ i.val) (_hhi : i.val < 81) :
    checkLRow i.val (lRows_5.getD (i.val - 75) []) = true := by
  change checkLRowAt_5 i.val = true
  by_cases h_0_1 : i.val - 75 < 4
  ·
    have h := List.all_eq_true.mp lChk_5_0 (i.val - 75) (List.mem_range.mpr (by omega))
    rw [show 75 + (i.val - 75) = i.val by omega] at h
    exact h
  ·
    have h := List.all_eq_true.mp lChk_5_1 (i.val - 79) (List.mem_range.mpr (by omega))
    rw [show 79 + (i.val - 79) = i.val by omega] at h
    exact h

theorem luOk_5 (i : Fin 132) (_hlo : 75 ≤ i.val) (_hhi : i.val < 81) (j : Fin 132) :
    dotSparse (lRows_5.getD (i.val - 75) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 4
        (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
        (tagModNat 22 (repSpec (rperm i)).i)
        (tagModNat 4 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_5 i.val = true := by
    by_cases h_0_1 : i.val - 75 < 4
    ·
      have h := List.all_eq_true.mp luChk_5_0 (i.val - 75) (List.mem_range.mpr (by omega))
      rw [show 75 + (i.val - 75) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp luChk_5_1 (i.val - 79) (List.mem_range.mpr (by omega))
      rw [show 79 + (i.val - 79) = i.val by omega] at h
      exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 22 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_5.getD (i.val - 75) []) pivL uCols = true := by
    unfold checkLURowAt_5 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 132) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_5.getD (i.val - 75) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 141 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.lOk_5
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.luOk_5
