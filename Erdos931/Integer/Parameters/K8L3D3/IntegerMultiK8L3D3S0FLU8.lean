module
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_8 : List (List (Nat × Nat)) := [
  [(2,928),(3,782),(4,240),(8,363),(9,948),(10,172),(12,24),(13,142),(14,41),(15,646),(16,61),(17,837),(19,35),(20,166),(21,157),(22,105),(23,369),(24,810),(25,81),(26,227),(27,769),(29,739),(30,677),(31,76),(35,135),(44,94),(45,948),(46,838),(47,721),(48,52),(103,449),(104,762),(105,922),(107,32),(108,11),(109,149),(110,353),(111,349),(112,996),(113,177),(114,846),(115,259),(116,443),(117,238),(118,908),(119,458),(120,99),(121,761),(122,386),(123,425),(124,871),(125,154),(126,25),(127,308),(128,768),(129,692),(130,643),(131,50),(132,590),(133,532),(134,317),(135,113),(136,140),(137,844),(138,474),(139,123),(140,596),(142,183),(143,764),(144,72),(145,546),(146,936),(147,675),(148,713),(149,581),(150,740),(151,526),(152,668),(153,1)],
  [(0,432),(1,299),(2,973),(3,259),(4,913),(5,560),(6,681),(7,630),(9,435),(10,957),(11,722),(14,410),(18,886),(19,945),(20,739),(21,612),(28,836),(29,490),(32,288),(33,42),(34,465),(36,158),(37,756),(38,224),(39,882),(40,320),(41,379),(42,910),(43,689),(49,720),(51,277),(52,46),(53,567),(54,584),(55,487),(56,360),(57,440),(58,384),(59,200),(60,161),(61,447),(62,773),(63,759),(64,851),(65,699),(66,80),(67,856),(68,105),(69,876),(70,773),(71,476),(72,691),(73,403),(74,114),(75,792),(76,650),(77,470),(78,548),(79,266),(80,274),(81,529),(82,232),(83,163),(84,645),(85,279),(86,669),(87,157),(89,426),(90,731),(91,765),(92,689),(93,1),(94,296),(95,963),(96,67),(97,397),(98,591),(99,809),(100,569),(101,160),(102,822),(103,471),(104,879),(105,938),(106,869),(107,28),(108,335),(109,29),(110,524),(111,345),(112,455),(113,452),(114,272),(115,397),(116,770),(118,51),(119,551),(120,660),(121,146),(122,756),(123,240),(124,446),(125,439),(126,463),(127,101),(128,17),(129,450),(130,156),(132,168),(133,344),(134,153),(135,126),(136,243),(137,154),(138,318),(139,55),(140,572),(141,525),(142,973),(143,347),(144,200),(145,752),(146,980),(147,29),(148,673),(149,561),(150,763),(151,279),(152,638),(153,516),(154,1)],
  [(3,782),(4,864),(8,989),(9,889),(10,825),(13,568),(14,994),(15,271),(16,617),(17,677),(19,904),(20,439),(21,931),(23,859),(24,242),(26,402),(27,199),(29,213),(30,583),(31,154),(35,123),(44,79),(45,429),(46,238),(47,160),(48,314),(101,665),(103,769),(104,759),(105,186),(107,340),(108,209),(109,160),(110,395),(111,616),(112,220),(113,488),(114,550),(115,2),(116,82),(117,830),(118,748),(119,383),(120,108),(121,497),(122,804),(123,923),(124,111),(125,38),(126,522),(127,986),(128,458),(129,737),(130,722),(131,230),(132,725),(133,956),(134,268),(135,946),(136,528),(137,850),(138,880),(139,522),(140,355),(141,940),(142,230),(143,148),(144,334),(145,470),(146,663),(147,713),(148,468),(149,698),(150,350),(151,340),(152,654),(153,101),(154,979),(155,1)]
]
private def checkLURowAt_8 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 156) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 8 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 8 rs.i) (tagModNat 3 rs.j) colsList rs (lRows_8.getD (i - 153) []) pivL uCols

private def packedRow_8 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 156) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 8 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 8 rs.i) (tagModNat 3 rs.j) rs (lRows_8.getD (i - 153) []) packedColumns

private theorem packedRow_sound_8 (i : Nat) (h : packedRow_8 i = true) :
    checkLURowAt_8 i = true := by
  unfold checkLURowAt_8
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

private def checkLRowAt_8 (i : Nat) : Bool :=
  checkLRow i (lRows_8.getD (i - 153) [])

private theorem lChk_8_0 :
    ((List.range 3).all fun off => checkLRowAt_8 (153 + off)) = true := by decide +kernel
private theorem luChk_8_0 :
    ((List.range 3).all fun off => checkLURowAt_8 (153 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_8 153 3 (by decide +kernel)

theorem lOk_8 (i : Fin 156) (_hlo : 153 ≤ i.val) (_hhi : i.val < 156) :
    checkLRow i.val (lRows_8.getD (i.val - 153) []) = true := by
  change checkLRowAt_8 i.val = true
  have h := List.all_eq_true.mp lChk_8_0 (i.val - 153) (List.mem_range.mpr (by omega))
  rw [show 153 + (i.val - 153) = i.val by omega] at h
  exact h

theorem luOk_8 (i : Fin 156) (_hlo : 153 ≤ i.val) (_hhi : i.val < 156) (j : Fin 156) :
    dotSparse (lRows_8.getD (i.val - 153) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 7
        (intMod1009 (labelZ 8 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 8 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_8 i.val = true := by
    have h := List.all_eq_true.mp luChk_8_0 (i.val - 153) (List.mem_range.mpr (by omega))
    rw [show 153 + (i.val - 153) = i.val by omega] at h
    exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 8 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 8 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_8.getD (i.val - 153) []) pivL uCols = true := by
    unfold checkLURowAt_8 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 156) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_8.getD (i.val - 153) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 162 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F

#print axioms Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F.lOk_8
#print axioms Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F.luOk_8
