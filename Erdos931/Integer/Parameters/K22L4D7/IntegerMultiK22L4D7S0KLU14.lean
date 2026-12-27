module
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_14 : List (List (Nat × Nat)) := [
  [(0,787),(1,515),(2,287),(3,807),(4,105),(5,406),(6,758),(7,24),(8,517),(9,787),(16,777),(17,971),(18,660),(19,471),(20,986),(21,478),(22,63),(23,801),(24,479),(25,38),(26,864),(27,240),(28,231),(29,71),(30,809),(31,14),(32,16),(47,680),(48,658),(49,962),(51,755),(52,467),(53,115),(54,47),(55,999),(56,336),(57,802),(58,446),(59,839),(60,939),(61,258),(62,84),(63,112),(64,53),(65,325),(66,452),(67,5),(68,372),(69,16),(70,245),(71,314),(72,980),(73,291),(74,773),(75,984),(76,384),(77,149),(78,83),(79,703),(80,508),(81,751),(82,30),(83,535),(84,619),(85,365),(86,822),(87,997),(88,753),(89,805),(90,567),(91,679),(92,264),(93,240),(94,295),(95,408),(96,734),(97,131),(99,681),(100,953),(101,885),(102,7),(103,339),(104,498),(105,990),(106,601),(107,106),(108,560),(109,211),(110,724),(111,852),(116,838),(117,608),(118,503),(119,132),(122,317),(123,164),(124,198),(125,224),(126,586),(127,900),(128,200),(129,1)],
  [(0,8),(1,600),(2,16),(3,48),(4,573),(5,689),(6,216),(7,237),(8,622),(9,610),(10,452),(11,8),(16,83),(17,698),(18,312),(19,598),(20,96),(21,283),(22,185),(23,212),(24,249),(25,583),(26,815),(27,941),(28,889),(29,52),(30,922),(47,857),(48,42),(49,652),(50,436),(51,965),(52,171),(53,222),(55,329),(56,248),(57,133),(58,557),(59,715),(60,177),(61,60),(62,612),(63,179),(64,706),(65,342),(66,384),(67,225),(68,583),(69,932),(70,193),(71,221),(72,281),(73,692),(74,262),(75,788),(76,728),(78,418),(79,539),(80,367),(81,520),(82,280),(83,83),(84,156),(85,312),(86,728),(87,546),(88,363),(89,456),(90,603),(91,602),(92,572),(93,64),(94,224),(95,931),(96,84),(97,137),(98,610),(99,41),(100,928),(101,461),(102,117),(103,650),(104,114),(105,475),(106,71),(107,51),(108,844),(109,896),(110,345),(116,582),(117,282),(118,201),(122,725),(123,376),(124,924),(125,343),(126,728),(127,602),(128,38),(129,113),(130,1)],
  [(16,562),(17,983),(18,105),(19,283),(20,837),(21,569),(22,271),(23,729),(24,112),(25,142),(26,80),(27,104),(28,777),(29,657),(47,932),(48,338),(49,816),(50,304),(51,181),(52,722),(53,130),(54,11),(55,861),(56,997),(57,304),(58,875),(59,188),(60,360),(61,915),(62,797),(63,157),(64,772),(65,476),(66,590),(67,680),(68,412),(69,860),(70,173),(71,398),(72,653),(73,361),(74,586),(75,189),(76,341),(77,423),(78,159),(79,360),(80,563),(81,749),(82,217),(83,360),(84,309),(85,37),(86,233),(87,448),(88,357),(89,840),(90,583),(91,990),(92,458),(93,367),(94,556),(95,382),(97,297),(98,404),(99,361),(100,183),(101,934),(102,866),(103,502),(104,529),(105,528),(106,392),(107,585),(108,882),(109,150),(110,251),(111,420),(116,545),(117,474),(118,110),(119,669),(122,146),(123,294),(124,313),(125,10),(126,833),(127,292),(128,377),(129,164),(130,652),(131,1)]
]
private def checkLURowAt_14 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) colsList rs (lRows_14.getD (i - 129) []) pivL uCols

private def packedRow_14 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) rs (lRows_14.getD (i - 129) []) packedColumns

private theorem packedRow_sound_14 (i : Nat) (h : packedRow_14 i = true) :
    checkLURowAt_14 i = true := by
  unfold checkLURowAt_14
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

private def checkLRowAt_14 (i : Nat) : Bool :=
  checkLRow i (lRows_14.getD (i - 129) [])

private theorem lChk_14_0 :
    ((List.range 3).all fun off => checkLRowAt_14 (129 + off)) = true := by decide +kernel
private theorem luChk_14_0 :
    ((List.range 3).all fun off => checkLURowAt_14 (129 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_14 129 3 (by decide +kernel)

theorem lOk_14 (i : Fin 132) (_hlo : 129 ≤ i.val) (_hhi : i.val < 132) :
    checkLRow i.val (lRows_14.getD (i.val - 129) []) = true := by
  change checkLRowAt_14 i.val = true
  have h := List.all_eq_true.mp lChk_14_0 (i.val - 129) (List.mem_range.mpr (by omega))
  rw [show 129 + (i.val - 129) = i.val by omega] at h
  exact h

theorem luOk_14 (i : Fin 132) (_hlo : 129 ≤ i.val) (_hhi : i.val < 132) (j : Fin 132) :
    dotSparse (lRows_14.getD (i.val - 129) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 4
        (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
        (tagModNat 22 (repSpec (rperm i)).i)
        (tagModNat 4 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_14 i.val = true := by
    have h := List.all_eq_true.mp luChk_14_0 (i.val - 129) (List.mem_range.mpr (by omega))
    rw [show 129 + (i.val - 129) = i.val by omega] at h
    exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 22 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_14.getD (i.val - 129) []) pivL uCols = true := by
    unfold checkLURowAt_14 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 132) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_14.getD (i.val - 129) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 141 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.lOk_14
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.luOk_14
