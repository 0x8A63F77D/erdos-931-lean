module
public import Erdos931.Integer.Parameters.K6L3D2.IntegerMultiK6L3D2S0BBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_1 : List (List (Nat × Nat)) := [
  [(0,4),(1,15),(2,1),(4,4),(7,60),(8,10),(9,336),(10,15),(15,654),(16,109),(29,213),(30,605),(31,915),(32,1)],
  [(0,4),(1,15),(2,1),(4,12),(5,4),(7,180),(8,90),(9,9),(10,928),(11,15),(15,953),(16,981),(29,975),(30,546),(31,780),(32,33),(33,1)],
  [(0,3),(1,256),(2,469),(3,1),(4,3),(7,15),(8,507),(9,84),(10,256),(15,999),(16,671),(29,810),(30,908),(31,481),(32,469),(34,1)],
  [(0,3),(1,256),(2,469),(3,1),(4,9),(5,3),(7,45),(8,527),(9,759),(10,232),(11,256),(15,979),(16,994),(29,496),(30,641),(31,195),(32,342),(33,469),(34,447),(35,1)],
  [(6,942),(18,672),(19,611),(20,304),(21,187),(36,1)],
  [(18,254),(19,720),(20,29),(21,678),(36,337),(37,1)],
  [(6,942),(18,325),(19,28),(20,242),(21,502),(36,3),(37,950),(38,1)],
  [(18,142),(19,768),(20,721),(21,891),(36,247),(37,351),(38,666),(39,1)],
  [(18,286),(19,1),(20,577),(21,798),(37,103),(38,533),(39,384),(40,1)],
  [(37,211),(38,574),(39,46),(40,757),(41,1)],
  [(37,587),(38,899),(39,475),(40,253),(41,1006),(42,1)],
  [(18,87),(19,1),(20,755),(21,963),(37,833),(38,752),(39,538),(40,3),(41,985),(42,24),(43,1)],
  [(37,92),(38,955),(39,476),(40,758),(41,984),(42,35),(43,927),(44,1)],
  [(40,96),(41,192),(42,945),(43,674),(44,804),(45,1)],
  [(17,1),(22,364),(23,66),(24,974),(25,308),(26,889),(27,488),(28,73),(36,464),(37,616),(38,238),(39,278),(40,31),(41,354),(42,277),(43,8),(44,700),(45,956),(46,1)],
  [(6,942),(17,24),(18,172),(19,765),(20,886),(21,564),(22,477),(23,180),(24,102),(25,810),(26,537),(27,110),(28,942),(36,150),(37,28),(38,836),(39,151),(40,328),(41,403),(42,606),(43,782),(47,1)],
  [(40,817),(41,188),(42,467),(43,985),(44,442),(45,1001),(46,308),(47,961),(48,1)],
  [(18,1002),(19,964),(20,920),(21,494),(36,741),(37,999),(38,616),(39,403),(40,964),(47,476),(48,421),(49,1)],
  [(36,247),(37,786),(38,989),(39,111),(40,866),(41,572),(42,482),(47,32),(48,870),(49,317),(50,1)],
  [(17,2),(22,864),(23,585),(24,53),(25,1),(36,2),(37,310),(38,883),(39,522),(40,611),(41,426),(47,724),(48,339),(49,514),(50,750),(51,1)],
  [(40,960),(41,403),(42,503),(43,480),(44,624),(45,1000),(46,535),(47,681),(48,424),(49,190),(50,764),(51,968),(52,1)],
  [(17,10),(22,345),(23,879),(24,506),(25,6),(26,362),(27,885),(28,318),(36,61),(37,887),(38,491),(39,205),(40,193),(41,674),(42,699),(43,874),(44,855),(45,571),(46,669),(47,534),(48,224),(49,665),(50,31),(51,481),(52,912),(53,1)],
  [(18,882),(19,482),(20,647),(21,259),(36,741),(37,550),(38,71),(39,652),(40,482),(47,476),(48,421),(49,1),(54,1)],
  [(6,1),(17,30),(18,502),(19,21),(20,131),(21,449),(22,136),(23,309),(24,768),(25,475),(26,256),(36,527),(37,583),(38,881),(39,767),(40,925),(47,329),(48,840),(49,431),(54,641),(55,1)],
  [(17,6),(22,886),(23,741),(24,311),(25,583),(26,283),(27,1),(36,1005),(37,665),(38,726),(39,782),(40,269),(41,942),(42,695),(47,649),(48,807),(49,722),(50,241),(54,737),(55,276),(56,1)],
  [(6,942),(17,8),(18,827),(19,723),(20,1004),(21,789),(22,978),(23,486),(24,3),(25,463),(26,1),(36,997),(37,403),(38,331),(39,1005),(40,695),(47,699),(48,561),(49,241),(54,511),(55,998),(56,97),(57,1)],
  [(36,247),(37,709),(38,255),(39,417),(40,519),(41,719),(42,406),(43,865),(44,617),(47,657),(48,596),(49,259),(50,602),(51,131),(52,550),(53,817),(54,507),(55,998),(56,854),(57,310),(58,1)],
  [(36,247),(37,883),(38,916),(39,686),(40,192),(41,768),(47,622),(48,1002),(49,921),(50,806),(51,628),(54,460),(55,628),(56,643),(57,288),(58,516),(59,1)],
  [(17,10),(22,345),(23,879),(24,506),(25,6),(26,362),(27,885),(28,318),(36,81),(37,825),(38,114),(39,945),(40,975),(41,169),(42,397),(43,832),(44,68),(45,571),(46,669),(47,914),(48,452),(49,351),(50,92),(51,30),(52,66),(53,300),(54,913),(55,330),(56,838),(57,279),(58,84),(59,134),(60,1)],
  [(6,942),(17,24),(18,221),(19,543),(20,606),(21,948),(22,477),(23,180),(24,102),(25,810),(26,537),(27,110),(28,942),(36,50),(37,901),(38,195),(39,45),(40,671),(41,686),(42,323),(43,560),(47,673),(54,550),(55,735),(56,968),(57,114),(61,1)],
  [(17,1),(22,749),(23,814),(24,871),(25,483),(26,724),(27,816),(28,231),(36,124),(37,56),(38,925),(39,863),(40,707),(41,75),(42,889),(43,622),(44,618),(45,121),(46,400),(47,507),(48,691),(49,301),(50,81),(51,830),(52,924),(53,712),(54,874),(55,936),(56,831),(57,119),(58,17),(59,113),(60,68),(61,514),(62,1)],
  [(18,740),(19,617),(20,777),(21,978),(36,226),(37,347),(38,701),(39,788),(40,842),(41,327),(42,682),(43,617),(47,580),(54,699),(55,674),(56,898),(57,727),(61,219),(63,1)]
]
private def checkLURowAt_1 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 6 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 6 rs.i) (tagModNat 3 rs.j) colsList rs (lRows_1.getD (i - 32) []) pivL uCols

private def packedRow_1 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 6 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 6 rs.i) (tagModNat 3 rs.j) rs (lRows_1.getD (i - 32) []) packedColumns

private theorem packedRow_sound_1 (i : Nat) (h : packedRow_1 i = true) :
    checkLURowAt_1 i = true := by
  unfold checkLURowAt_1
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

private def checkLRowAt_1 (i : Nat) : Bool :=
  checkLRow i (lRows_1.getD (i - 32) [])

private theorem lChk_1_0 :
    ((List.range 8).all fun off => checkLRowAt_1 (32 + off)) = true := by decide +kernel
private theorem luChk_1_0 :
    ((List.range 8).all fun off => checkLURowAt_1 (32 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_1 32 8 (by decide +kernel)

private theorem lChk_1_1 :
    ((List.range 8).all fun off => checkLRowAt_1 (40 + off)) = true := by decide +kernel
private theorem luChk_1_1 :
    ((List.range 8).all fun off => checkLURowAt_1 (40 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_1 40 8 (by decide +kernel)

private theorem lChk_1_2 :
    ((List.range 8).all fun off => checkLRowAt_1 (48 + off)) = true := by decide +kernel
private theorem luChk_1_2 :
    ((List.range 8).all fun off => checkLURowAt_1 (48 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_1 48 8 (by decide +kernel)

private theorem lChk_1_3 :
    ((List.range 8).all fun off => checkLRowAt_1 (56 + off)) = true := by decide +kernel
private theorem luChk_1_3 :
    ((List.range 8).all fun off => checkLURowAt_1 (56 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_1 56 8 (by decide +kernel)

theorem lOk_1 (i : Fin 132) (_hlo : 32 ≤ i.val) (_hhi : i.val < 64) :
    checkLRow i.val (lRows_1.getD (i.val - 32) []) = true := by
  change checkLRowAt_1 i.val = true
  by_cases h_0_3 : i.val - 32 < 16
  ·
    by_cases h_0_1 : i.val - 32 < 8
    ·
      have h := List.all_eq_true.mp lChk_1_0 (i.val - 32) (List.mem_range.mpr (by omega))
      rw [show 32 + (i.val - 32) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_1_1 (i.val - 40) (List.mem_range.mpr (by omega))
      rw [show 40 + (i.val - 40) = i.val by omega] at h
      exact h
  ·
    by_cases h_2_3 : i.val - 32 < 24
    ·
      have h := List.all_eq_true.mp lChk_1_2 (i.val - 48) (List.mem_range.mpr (by omega))
      rw [show 48 + (i.val - 48) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_1_3 (i.val - 56) (List.mem_range.mpr (by omega))
      rw [show 56 + (i.val - 56) = i.val by omega] at h
      exact h

theorem luOk_1 (i : Fin 132) (_hlo : 32 ≤ i.val) (_hhi : i.val < 64) (j : Fin 132) :
    dotSparse (lRows_1.getD (i.val - 32) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 8
        (intMod1009 (labelZ 6 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 6 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_1 i.val = true := by
    by_cases h_0_3 : i.val - 32 < 16
    ·
      by_cases h_0_1 : i.val - 32 < 8
      ·
        have h := List.all_eq_true.mp luChk_1_0 (i.val - 32) (List.mem_range.mpr (by omega))
        rw [show 32 + (i.val - 32) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_1_1 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_2_3 : i.val - 32 < 24
      ·
        have h := List.all_eq_true.mp luChk_1_2 (i.val - 48) (List.mem_range.mpr (by omega))
        rw [show 48 + (i.val - 48) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_1_3 (i.val - 56) (List.mem_range.mpr (by omega))
        rw [show 56 + (i.val - 56) = i.val by omega] at h
        exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 6 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 6 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_1.getD (i.val - 32) []) pivL uCols = true := by
    unfold checkLURowAt_1 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 132) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_1.getD (i.val - 32) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 139 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B

#print axioms Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B.lOk_1
#print axioms Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B.luOk_1
