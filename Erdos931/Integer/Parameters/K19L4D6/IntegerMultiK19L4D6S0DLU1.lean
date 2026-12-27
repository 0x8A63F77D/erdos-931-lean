module
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_1 : List (List (Nat × Nat)) := [
  [(0,224),(3,288),(4,443),(5,522),(6,10),(7,386),(8,273),(9,291),(10,646),(11,8),(12,683),(13,139),(14,610),(15,423),(16,110),(17,968),(18,748),(19,218),(20,189),(21,502),(22,874),(23,83),(24,302),(25,965),(26,556),(27,258),(28,89),(29,462),(30,544),(31,644),(32,1)],
  [(0,1),(3,559),(4,988),(5,198),(6,574),(7,661),(8,676),(9,173),(10,195),(11,662),(12,159),(13,36),(15,160),(16,32),(17,211),(18,602),(19,244),(20,996),(21,232),(22,610),(23,25),(24,910),(25,846),(27,756),(28,345),(29,625),(30,636),(31,175),(32,63),(33,1)],
  [(0,278),(1,128),(3,768),(4,201),(5,464),(6,787),(12,265),(13,989),(14,852),(15,916),(17,335),(18,707),(19,909),(20,189),(21,441),(22,81),(34,1)],
  [(0,2),(3,709),(5,813),(12,241),(13,802),(14,746),(15,59),(16,82),(17,625),(18,74),(19,919),(20,592),(21,103),(22,502),(23,1),(34,445),(35,1)],
  [(0,648),(1,8),(3,48),(4,454),(5,29),(6,869),(12,458),(13,179),(14,617),(15,464),(16,938),(17,653),(18,18),(19,15),(20,201),(21,469),(22,951),(34,353),(35,378),(36,1)],
  [(0,14),(3,18),(4,343),(5,411),(6,379),(7,907),(8,963),(9,838),(10,671),(11,505),(12,358),(14,674),(15,37),(16,725),(17,806),(18,51),(19,690),(20,201),(21,662),(22,433),(23,825),(24,145),(25,754),(26,287),(27,899),(28,447),(29,155),(30,34),(31,797),(32,946),(34,201),(35,93),(36,862),(37,1)],
  [(0,486),(1,6),(3,777),(4,758),(5,432),(6,113),(7,96),(8,869),(12,893),(13,576),(14,513),(16,505),(17,771),(18,567),(19,27),(20,81),(34,735),(35,634),(36,820),(37,779),(38,1)],
  [(0,8),(3,980),(4,20),(5,681),(6,505),(12,180),(13,802),(14,300),(15,523),(16,208),(17,710),(18,710),(19,278),(20,862),(21,666),(22,946),(34,652),(35,72),(36,795),(37,576),(38,1008),(39,1)],
  [(0,256),(3,324),(4,662),(5,33),(6,335),(7,555),(8,669),(9,993),(10,875),(11,366),(12,91),(13,788),(14,694),(15,200),(16,536),(17,770),(18,555),(19,759),(20,444),(21,68),(22,4),(23,328),(24,282),(25,478),(26,319),(27,229),(28,179),(29,929),(30,922),(34,128),(35,931),(36,295),(37,807),(38,36),(39,513),(40,1)],
  [(0,139),(1,64),(3,96),(4,787),(5,10),(12,101),(13,125),(14,678),(15,370),(16,383),(17,996),(18,631),(19,4),(20,935),(21,796),(22,681),(23,670),(24,78),(25,863),(26,981),(27,16),(34,80),(35,945),(36,983),(37,868),(38,574),(39,583),(40,949),(41,1)],
  [(13,959),(14,204),(15,300),(16,456),(17,634),(18,703),(19,593),(34,580),(35,911),(36,1002),(37,198),(38,72),(39,665),(40,800),(41,689),(42,1)],
  [(0,12),(3,785),(4,662),(5,388),(6,515),(7,796),(8,809),(9,222),(10,505),(12,519),(13,376),(14,476),(15,217),(16,134),(17,879),(18,395),(19,605),(20,911),(21,127),(22,240),(23,128),(24,381),(25,942),(26,784),(34,962),(35,793),(36,490),(37,915),(38,651),(39,285),(40,219),(41,247),(42,300),(43,1)],
  [(0,81),(1,1),(3,884),(4,835),(5,875),(6,720),(7,576),(8,412),(9,1001),(10,895),(11,296),(12,412),(13,376),(14,635),(15,138),(16,104),(17,264),(18,940),(19,613),(20,965),(21,630),(22,978),(23,7),(24,53),(25,923),(27,696),(28,702),(29,175),(30,57),(31,49),(32,58),(33,81),(34,933),(35,321),(36,436),(37,643),(38,670),(39,966),(40,34),(41,217),(42,14),(43,711),(44,1)],
  [(0,972),(1,12),(3,162),(4,296),(5,359),(6,87),(7,109),(8,505),(9,398),(10,869),(12,371),(13,902),(14,628),(15,42),(16,109),(17,958),(18,47),(19,714),(20,134),(21,197),(22,269),(23,278),(24,591),(25,627),(26,946),(34,230),(35,472),(36,193),(37,755),(38,722),(39,784),(40,845),(41,138),(42,929),(43,72),(44,70),(45,1)],
  [(0,81),(1,1),(3,18),(4,779),(5,145),(6,368),(7,568),(8,733),(9,779),(10,852),(11,238),(12,897),(13,897),(14,643),(15,412),(16,332),(17,791),(18,215),(19,377),(20,301),(21,634),(22,351),(23,949),(24,496),(25,774),(26,1004),(27,647),(28,752),(29,81),(34,165),(35,508),(36,293),(37,758),(38,415),(39,922),(40,380),(41,515),(42,931),(43,484),(44,776),(45,628),(46,1)],
  [(13,197),(14,874),(15,238),(16,61),(17,763),(18,649),(19,585),(34,338),(35,112),(36,591),(37,90),(38,485),(39,574),(40,313),(41,559),(43,908),(44,465),(45,329),(46,740),(47,1)],
  [(13,274),(14,597),(15,881),(16,921),(17,176),(18,97),(19,67),(34,193),(35,150),(36,162),(37,477),(38,482),(39,155),(41,487),(42,576),(43,221),(44,949),(45,337),(46,460),(47,244),(48,1)]
]
private def checkLURowAt_1 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 110) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 19 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 19 rs.i) (tagModNat 4 rs.j) colsList rs (lRows_1.getD (i - 32) []) pivL uCols

private def packedRow_1 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 110) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 19 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 19 rs.i) (tagModNat 4 rs.j) rs (lRows_1.getD (i - 32) []) packedColumns

private theorem packedRow_sound_1 (i : Nat) (h : packedRow_1 i = true) :
    checkLURowAt_1 i = true := by
  unfold checkLURowAt_1
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

private def checkLRowAt_1 (i : Nat) : Bool :=
  checkLRow i (lRows_1.getD (i - 32) [])

private theorem lChk_1_0 :
    ((List.range 5).all fun off => checkLRowAt_1 (32 + off)) = true := by decide +kernel
private theorem luChk_1_0 :
    ((List.range 5).all fun off => checkLURowAt_1 (32 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_1 32 5 (by decide +kernel)

private theorem lChk_1_1 :
    ((List.range 5).all fun off => checkLRowAt_1 (37 + off)) = true := by decide +kernel
private theorem luChk_1_1 :
    ((List.range 5).all fun off => checkLURowAt_1 (37 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_1 37 5 (by decide +kernel)

private theorem lChk_1_2 :
    ((List.range 5).all fun off => checkLRowAt_1 (42 + off)) = true := by decide +kernel
private theorem luChk_1_2 :
    ((List.range 5).all fun off => checkLURowAt_1 (42 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_1 42 5 (by decide +kernel)

private theorem lChk_1_3 :
    ((List.range 2).all fun off => checkLRowAt_1 (47 + off)) = true := by decide +kernel
private theorem luChk_1_3 :
    ((List.range 2).all fun off => checkLURowAt_1 (47 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_1 47 2 (by decide +kernel)

theorem lOk_1 (i : Fin 110) (_hlo : 32 ≤ i.val) (_hhi : i.val < 49) :
    checkLRow i.val (lRows_1.getD (i.val - 32) []) = true := by
  change checkLRowAt_1 i.val = true
  by_cases h_0_3 : i.val - 32 < 10
  ·
    by_cases h_0_1 : i.val - 32 < 5
    ·
      have h := List.all_eq_true.mp lChk_1_0 (i.val - 32) (List.mem_range.mpr (by omega))
      rw [show 32 + (i.val - 32) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_1_1 (i.val - 37) (List.mem_range.mpr (by omega))
      rw [show 37 + (i.val - 37) = i.val by omega] at h
      exact h
  ·
    by_cases h_2_3 : i.val - 32 < 15
    ·
      have h := List.all_eq_true.mp lChk_1_2 (i.val - 42) (List.mem_range.mpr (by omega))
      rw [show 42 + (i.val - 42) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_1_3 (i.val - 47) (List.mem_range.mpr (by omega))
      rw [show 47 + (i.val - 47) = i.val by omega] at h
      exact h

theorem luOk_1 (i : Fin 110) (_hlo : 32 ≤ i.val) (_hhi : i.val < 49) (j : Fin 110) :
    dotSparse (lRows_1.getD (i.val - 32) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 4
        (intMod1009 (labelZ 19 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
        (tagModNat 19 (repSpec (rperm i)).i)
        (tagModNat 4 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_1 i.val = true := by
    by_cases h_0_3 : i.val - 32 < 10
    ·
      by_cases h_0_1 : i.val - 32 < 5
      ·
        have h := List.all_eq_true.mp luChk_1_0 (i.val - 32) (List.mem_range.mpr (by omega))
        rw [show 32 + (i.val - 32) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_1_1 (i.val - 37) (List.mem_range.mpr (by omega))
        rw [show 37 + (i.val - 37) = i.val by omega] at h
        exact h
    ·
      by_cases h_2_3 : i.val - 32 < 15
      ·
        have h := List.all_eq_true.mp luChk_1_2 (i.val - 42) (List.mem_range.mpr (by omega))
        rw [show 42 + (i.val - 42) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_1_3 (i.val - 47) (List.mem_range.mpr (by omega))
        rw [show 47 + (i.val - 47) = i.val by omega] at h
        exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 19 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 19 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_1.getD (i.val - 32) []) pivL uCols = true := by
    unfold checkLURowAt_1 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 110) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_1.getD (i.val - 32) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 117 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D

#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D.lOk_1
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D.luOk_1
