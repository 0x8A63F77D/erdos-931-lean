module
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_8 : List (List (Nat × Nat)) := [
  [(0,787),(1,515),(2,287),(3,686),(4,63),(5,808),(6,589),(7,234),(8,248),(9,730),(10,574),(11,787),(16,817),(17,600),(18,369),(19,466),(20,602),(21,948),(22,590),(23,915),(24,412),(25,305),(26,880),(27,171),(28,813),(29,1006),(30,16),(47,526),(48,829),(49,481),(50,487),(51,128),(52,142),(53,912),(55,106),(56,441),(57,673),(58,31),(59,826),(60,403),(62,221),(63,179),(64,940),(65,881),(66,325),(67,931),(68,530),(69,573),(70,349),(71,988),(72,515),(73,252),(74,772),(75,345),(76,45),(77,1),(78,443),(79,539),(80,775),(81,801),(82,569),(83,405),(84,1008),(85,491),(86,831),(87,303),(88,811),(89,150),(90,971),(91,704),(93,50),(94,352),(95,1)],
  [(0,505),(1,542),(2,1),(3,18),(4,341),(5,169),(6,567),(7,370),(8,507),(9,658),(10,579),(11,744),(12,867),(13,149),(14,739),(15,505),(16,192),(17,472),(18,38),(19,941),(20,869),(21,349),(22,420),(23,779),(24,712),(25,256),(26,674),(27,787),(28,309),(29,849),(30,506),(31,448),(32,945),(33,554),(34,76),(35,308),(36,93),(37,805),(38,436),(47,322),(48,21),(49,507),(50,451),(51,565),(52,719),(53,378),(54,517),(55,277),(56,680),(57,715),(58,95),(59,911),(60,248),(61,812),(62,1005),(63,272),(64,948),(65,969),(66,104),(67,40),(68,782),(69,399),(70,863),(71,588),(72,472),(73,947),(74,802),(75,1004),(76,224),(77,657),(78,614),(79,19),(80,72),(81,306),(82,831),(83,196),(84,418),(85,500),(86,302),(87,983),(88,822),(89,931),(90,698),(91,284),(92,849),(93,972),(94,636),(95,635),(96,1)],
  [(16,287),(17,936),(18,871),(19,878),(20,991),(21,126),(22,650),(23,296),(24,523),(25,782),(26,45),(27,171),(28,420),(29,520),(47,933),(48,439),(49,19),(50,871),(51,747),(52,468),(53,73),(54,254),(55,361),(56,275),(57,666),(58,129),(59,889),(60,204),(61,20),(62,172),(63,900),(64,853),(65,684),(66,470),(67,348),(68,645),(69,564),(70,785),(71,917),(72,999),(73,88),(74,493),(75,990),(76,397),(77,260),(78,72),(79,846),(80,322),(81,841),(82,831),(83,189),(84,347),(85,678),(86,578),(87,880),(88,136),(89,661),(90,583),(91,103),(92,764),(93,190),(94,937),(95,13),(96,236),(97,1)],
  [(0,505),(1,542),(2,1),(3,18),(4,341),(5,169),(6,567),(7,370),(8,507),(9,658),(10,579),(11,744),(12,867),(13,149),(14,739),(15,505),(16,264),(17,524),(18,703),(19,205),(20,841),(21,262),(22,310),(23,131),(24,935),(25,274),(26,70),(27,836),(28,389),(29,777),(30,506),(31,448),(32,945),(33,554),(34,76),(35,308),(36,93),(37,805),(38,436),(47,652),(48,528),(49,154),(50,953),(51,503),(52,317),(53,258),(54,370),(55,858),(58,670),(59,157),(60,154),(61,159),(62,691),(63,75),(64,382),(65,347),(66,160),(67,311),(68,613),(69,331),(70,801),(71,129),(72,313),(73,646),(74,752),(75,277),(76,230),(77,920),(78,517),(79,674),(80,206),(81,35),(82,330),(83,556),(84,201),(85,109),(86,629),(87,12),(88,350),(89,955),(90,129),(91,489),(92,526),(93,805),(94,682),(95,138),(96,944),(97,850),(98,1)],
  [(0,8),(1,600),(2,16),(3,288),(4,411),(5,686),(6,1000),(7,875),(8,40),(9,438),(10,183),(11,805),(12,755),(13,366),(14,725),(15,8),(16,478),(17,73),(18,333),(19,764),(20,223),(21,248),(22,180),(23,930),(24,214),(25,866),(26,914),(27,696),(28,250),(29,587),(30,24),(31,105),(32,994),(33,792),(34,207),(35,892),(36,479),(37,772),(38,922),(47,805),(48,462),(49,842),(50,112),(51,434),(52,952),(53,98),(54,788),(55,541),(56,710),(57,722),(58,385),(59,803),(60,1001),(61,183),(62,568),(63,240),(64,794),(65,65),(66,200),(67,938),(68,868),(69,18),(70,229),(71,406),(72,785),(73,934),(75,162),(76,470),(77,937),(78,266),(79,432),(80,559),(81,489),(82,418),(83,250),(84,356),(85,17),(86,17),(87,290),(88,684),(89,36),(90,388),(91,635),(92,394),(93,750),(94,861),(95,526),(96,93),(97,771),(98,776),(99,1)],
  [(0,869),(1,852),(2,81),(3,927),(4,672),(5,858),(6,573),(7,479),(8,775),(9,44),(10,869),(16,749),(17,67),(18,858),(19,119),(20,821),(21,215),(22,415),(23,258),(24,252),(25,324),(26,498),(28,811),(29,921),(30,869),(31,478),(32,770),(33,27),(34,951),(47,501),(48,213),(49,404),(50,45),(51,285),(52,341),(53,149),(54,804),(55,639),(56,529),(57,666),(58,919),(59,810),(60,982),(61,115),(62,850),(63,793),(64,805),(65,221),(66,758),(67,593),(68,356),(69,19),(70,402),(71,522),(72,227),(73,318),(74,924),(75,814),(76,807),(77,383),(78,648),(79,929),(80,286),(81,122),(82,835),(83,195),(84,776),(85,902),(86,79),(87,407),(88,671),(89,565),(90,394),(91,470),(92,139),(93,604),(94,149),(95,523),(96,431),(97,997),(98,706),(99,989),(100,1)]
]
private def checkLURowAt_8 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) colsList rs (lRows_8.getD (i - 95) []) pivL uCols

private def packedRow_8 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) rs (lRows_8.getD (i - 95) []) packedColumns

private theorem packedRow_sound_8 (i : Nat) (h : packedRow_8 i = true) :
    checkLURowAt_8 i = true := by
  unfold checkLURowAt_8
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

private def checkLRowAt_8 (i : Nat) : Bool :=
  checkLRow i (lRows_8.getD (i - 95) [])

private theorem lChk_8_0 :
    ((List.range 4).all fun off => checkLRowAt_8 (95 + off)) = true := by decide +kernel
private theorem luChk_8_0 :
    ((List.range 4).all fun off => checkLURowAt_8 (95 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_8 95 4 (by decide +kernel)

private theorem lChk_8_1 :
    ((List.range 2).all fun off => checkLRowAt_8 (99 + off)) = true := by decide +kernel
private theorem luChk_8_1 :
    ((List.range 2).all fun off => checkLURowAt_8 (99 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_8 99 2 (by decide +kernel)

theorem lOk_8 (i : Fin 132) (_hlo : 95 ≤ i.val) (_hhi : i.val < 101) :
    checkLRow i.val (lRows_8.getD (i.val - 95) []) = true := by
  change checkLRowAt_8 i.val = true
  by_cases h_0_1 : i.val - 95 < 4
  ·
    have h := List.all_eq_true.mp lChk_8_0 (i.val - 95) (List.mem_range.mpr (by omega))
    rw [show 95 + (i.val - 95) = i.val by omega] at h
    exact h
  ·
    have h := List.all_eq_true.mp lChk_8_1 (i.val - 99) (List.mem_range.mpr (by omega))
    rw [show 99 + (i.val - 99) = i.val by omega] at h
    exact h

theorem luOk_8 (i : Fin 132) (_hlo : 95 ≤ i.val) (_hhi : i.val < 101) (j : Fin 132) :
    dotSparse (lRows_8.getD (i.val - 95) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 4
        (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
        (tagModNat 22 (repSpec (rperm i)).i)
        (tagModNat 4 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_8 i.val = true := by
    by_cases h_0_1 : i.val - 95 < 4
    ·
      have h := List.all_eq_true.mp luChk_8_0 (i.val - 95) (List.mem_range.mpr (by omega))
      rw [show 95 + (i.val - 95) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp luChk_8_1 (i.val - 99) (List.mem_range.mpr (by omega))
      rw [show 99 + (i.val - 99) = i.val by omega] at h
      exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 22 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_8.getD (i.val - 95) []) pivL uCols = true := by
    unfold checkLURowAt_8 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 132) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_8.getD (i.val - 95) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 141 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.lOk_8
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.luOk_8
