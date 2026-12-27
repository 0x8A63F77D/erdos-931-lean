module
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_4 : List (List (Nat × Nat)) := [
  [(0,4),(3,627),(4,505),(5,150),(12,482),(13,119),(14,191),(15,68),(16,502),(17,686),(18,426),(19,901),(20,506),(21,502),(22,143),(23,600),(24,612),(25,562),(26,246),(27,436),(34,439),(35,208),(36,948),(37,989),(38,356),(39,938),(40,698),(41,132),(42,757),(43,403),(44,805),(45,221),(46,879),(47,78),(48,859),(49,584),(50,429),(51,67),(52,943),(53,684),(54,730),(55,227),(56,702),(57,236),(58,303),(59,57),(60,178),(61,706),(62,836),(63,758),(64,516),(65,167),(66,504),(67,261),(68,353),(69,154),(70,127),(71,741),(72,1)],
  [(0,81),(1,1),(3,545),(4,586),(5,887),(6,480),(7,227),(8,719),(9,870),(10,26),(11,97),(12,748),(13,752),(14,981),(15,570),(16,55),(17,493),(19,185),(20,358),(21,463),(22,865),(23,612),(24,562),(25,606),(26,993),(27,500),(28,326),(29,164),(30,750),(31,933),(32,248),(33,983),(34,323),(35,536),(36,695),(37,800),(38,80),(39,259),(40,655),(41,914),(42,484),(43,630),(44,170),(45,381),(46,492),(47,478),(48,457),(49,998),(50,831),(51,217),(52,11),(53,420),(54,190),(55,108),(56,47),(57,338),(58,920),(59,835),(60,268),(61,958),(62,323),(63,651),(64,138),(65,122),(66,256),(67,623),(68,34),(69,250),(70,854),(71,70),(72,341),(73,1)],
  [(0,96),(3,561),(4,72),(5,271),(6,253),(7,81),(8,8),(12,60),(13,584),(14,705),(15,809),(16,5),(17,478),(18,281),(19,193),(20,16),(34,12),(35,663),(36,673),(37,313),(38,615),(39,904),(40,555),(41,912),(42,956),(43,228),(44,685),(45,890),(46,468),(47,156),(48,82),(49,717),(50,507),(51,982),(52,351),(53,816),(54,479),(56,586),(57,435),(58,80),(59,831),(60,435),(61,58),(62,49),(64,139),(65,771),(66,585),(67,911),(68,50),(69,368),(70,666),(71,748),(72,644),(73,419),(74,1)],
  [(13,125),(14,806),(15,362),(16,111),(17,615),(18,853),(19,770),(34,502),(35,521),(36,703),(37,228),(38,37),(39,208),(40,763),(41,750),(42,825),(43,969),(44,295),(45,745),(46,694),(47,765),(48,485),(49,50),(50,365),(51,48),(52,676),(53,540),(54,690),(55,249),(56,258),(57,237),(58,672),(59,655),(60,944),(61,812),(62,440),(63,626),(64,52),(65,668),(66,775),(67,567),(68,490),(69,832),(70,819),(71,1000),(72,153),(73,703),(74,622),(75,1)],
  [(0,14),(3,18),(4,343),(5,411),(6,379),(7,907),(8,963),(9,838),(10,671),(11,505),(12,358),(13,361),(14,724),(15,715),(16,29),(17,740),(18,153),(19,473),(20,201),(21,662),(22,433),(23,825),(24,145),(25,754),(26,287),(27,899),(28,447),(29,155),(30,34),(31,797),(32,946),(35,435),(36,171),(37,42),(39,764),(40,984),(41,624),(42,801),(43,173),(44,252),(45,241),(46,359),(47,1000),(48,781),(49,821),(50,777),(51,703),(52,406),(53,946),(54,827),(55,1001),(56,346),(57,590),(58,379),(59,682),(60,387),(61,442),(62,665),(63,475),(64,133),(65,924),(66,358),(67,868),(68,142),(69,532),(70,136),(71,67),(72,903),(73,967),(74,804),(75,282),(76,1)],
  [(13,565),(14,992),(15,468),(16,94),(17,712),(18,875),(19,1003),(34,848),(35,651),(36,704),(37,236),(38,920),(39,566),(40,35),(41,968),(42,669),(44,463),(45,571),(46,359),(47,518),(48,8),(49,305),(50,586),(51,979),(52,375),(53,149),(54,805),(55,293),(56,557),(57,823),(58,622),(59,25),(60,468),(61,29),(62,163),(63,590),(64,903),(65,508),(66,926),(67,306),(68,563),(69,36),(70,570),(71,388),(72,160),(73,685),(74,744),(75,873),(76,127),(77,1)],
  [(0,6),(3,981),(4,509),(5,80),(6,205),(7,951),(8,505),(12,256),(13,702),(14,519),(15,253),(16,716),(17,618),(18,340),(19,694),(20,1),(34,586),(35,896),(36,682),(37,329),(38,401),(39,682),(40,862),(41,219),(42,722),(43,129),(44,223),(46,553),(47,678),(48,79),(49,23),(50,204),(51,942),(52,414),(53,880),(54,1004),(55,494),(56,679),(57,948),(58,32),(59,25),(60,797),(61,62),(62,531),(63,547),(64,983),(65,431),(66,390),(67,216),(68,140),(69,1006),(70,619),(71,514),(72,208),(73,957),(74,177),(75,622),(76,524),(77,497),(78,1)],
  [(0,125),(1,14),(3,5),(4,824),(5,115),(6,834),(7,308),(8,772),(9,457),(10,803),(11,869),(12,830),(13,735),(14,894),(15,885),(16,264),(17,474),(18,737),(19,454),(20,137),(21,145),(22,767),(23,231),(24,646),(25,534),(26,40),(27,171),(28,892),(29,447),(30,736),(31,990),(32,951),(34,191),(35,345),(36,329),(37,497),(38,632),(39,966),(40,304),(41,769),(42,4),(43,858),(44,519),(45,306),(46,461),(47,740),(48,837),(49,152),(50,678),(51,562),(52,503),(53,391),(54,164),(55,232),(56,410),(58,889),(60,866),(61,89),(62,427),(63,1000),(64,269),(65,971),(66,811),(67,854),(68,47),(69,482),(70,957),(71,758),(72,6),(73,272),(74,538),(75,264),(76,587),(77,632),(78,940),(79,1)],
  [(13,865),(14,349),(15,779),(16,257),(17,178),(18,576),(19,507),(34,580),(35,54),(36,109),(37,919),(38,359),(39,763),(40,930),(41,500),(42,640),(43,591),(44,569),(45,1005),(46,462),(47,966),(48,726),(49,366),(50,613),(51,525),(52,806),(53,723),(54,844),(55,524),(56,387),(57,21),(58,350),(59,627),(60,955),(61,582),(62,470),(63,776),(64,927),(65,653),(66,189),(67,285),(68,341),(69,947),(70,462),(71,35),(72,308),(73,964),(74,25),(75,140),(76,272),(77,621),(78,114),(79,814),(80,1)]
]
private def checkLURowAt_4 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 110) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 19 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 19 rs.i) (tagModNat 4 rs.j) colsList rs (lRows_4.getD (i - 72) []) pivL uCols

private def packedRow_4 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 110) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 19 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 19 rs.i) (tagModNat 4 rs.j) rs (lRows_4.getD (i - 72) []) packedColumns

private theorem packedRow_sound_4 (i : Nat) (h : packedRow_4 i = true) :
    checkLURowAt_4 i = true := by
  unfold checkLURowAt_4
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

private def checkLRowAt_4 (i : Nat) : Bool :=
  checkLRow i (lRows_4.getD (i - 72) [])

private theorem lChk_4_0 :
    ((List.range 4).all fun off => checkLRowAt_4 (72 + off)) = true := by decide +kernel
private theorem luChk_4_0 :
    ((List.range 4).all fun off => checkLURowAt_4 (72 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_4 72 4 (by decide +kernel)

private theorem lChk_4_1 :
    ((List.range 4).all fun off => checkLRowAt_4 (76 + off)) = true := by decide +kernel
private theorem luChk_4_1 :
    ((List.range 4).all fun off => checkLURowAt_4 (76 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_4 76 4 (by decide +kernel)

private theorem lChk_4_2 :
    ((List.range 1).all fun off => checkLRowAt_4 (80 + off)) = true := by decide +kernel
private theorem luChk_4_2 :
    ((List.range 1).all fun off => checkLURowAt_4 (80 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_4 80 1 (by decide +kernel)

theorem lOk_4 (i : Fin 110) (_hlo : 72 ≤ i.val) (_hhi : i.val < 81) :
    checkLRow i.val (lRows_4.getD (i.val - 72) []) = true := by
  change checkLRowAt_4 i.val = true
  by_cases h_0_2 : i.val - 72 < 8
  ·
    by_cases h_0_1 : i.val - 72 < 4
    ·
      have h := List.all_eq_true.mp lChk_4_0 (i.val - 72) (List.mem_range.mpr (by omega))
      rw [show 72 + (i.val - 72) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_4_1 (i.val - 76) (List.mem_range.mpr (by omega))
      rw [show 76 + (i.val - 76) = i.val by omega] at h
      exact h
  ·
    have h := List.all_eq_true.mp lChk_4_2 (i.val - 80) (List.mem_range.mpr (by omega))
    rw [show 80 + (i.val - 80) = i.val by omega] at h
    exact h

theorem luOk_4 (i : Fin 110) (_hlo : 72 ≤ i.val) (_hhi : i.val < 81) (j : Fin 110) :
    dotSparse (lRows_4.getD (i.val - 72) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 4
        (intMod1009 (labelZ 19 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
        (tagModNat 19 (repSpec (rperm i)).i)
        (tagModNat 4 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_4 i.val = true := by
    by_cases h_0_2 : i.val - 72 < 8
    ·
      by_cases h_0_1 : i.val - 72 < 4
      ·
        have h := List.all_eq_true.mp luChk_4_0 (i.val - 72) (List.mem_range.mpr (by omega))
        rw [show 72 + (i.val - 72) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_4_1 (i.val - 76) (List.mem_range.mpr (by omega))
        rw [show 76 + (i.val - 76) = i.val by omega] at h
        exact h
    ·
      have h := List.all_eq_true.mp luChk_4_2 (i.val - 80) (List.mem_range.mpr (by omega))
      rw [show 80 + (i.val - 80) = i.val by omega] at h
      exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 19 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 19 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_4.getD (i.val - 72) []) pivL uCols = true := by
    unfold checkLURowAt_4 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 110) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_4.getD (i.val - 72) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 117 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D

#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D.lOk_4
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D.luOk_4
