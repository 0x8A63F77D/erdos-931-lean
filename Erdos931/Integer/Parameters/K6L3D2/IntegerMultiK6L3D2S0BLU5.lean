module
public import Erdos931.Integer.Parameters.K6L3D2.IntegerMultiK6L3D2S0BBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_5 : List (List (Nat × Nat)) := [
  [(18,897),(19,147),(20,78),(21,864),(29,512),(32,1008),(33,880),(34,986),(35,633),(36,1007),(37,513),(38,232),(39,226),(40,147),(47,621),(48,598),(49,881),(54,1),(55,36),(56,120),(57,823),(63,910),(64,103),(65,801),(66,328),(67,336),(77,713),(81,413),(82,508),(85,482),(86,702),(87,482),(90,810),(91,322),(92,809),(93,1004),(94,49),(95,93),(96,721),(97,123),(98,434),(99,927),(100,621),(101,942),(102,764),(103,508),(104,454),(105,164),(106,833),(107,94),(108,706),(109,998),(111,765),(112,678),(113,629),(114,332),(115,133),(117,793),(118,133),(119,759),(120,58),(121,604),(122,999),(123,994),(124,314),(125,1),(126,994),(127,486),(128,704),(129,247),(130,1)],
  [(5,904),(8,886),(9,644),(10,214),(11,643),(12,901),(13,178),(14,883),(15,1002),(16,960),(22,872),(23,890),(24,256),(29,321),(30,602),(31,849),(32,199),(33,1000),(34,746),(35,425),(41,607),(42,396),(43,509),(44,188),(45,989),(46,279),(47,275),(48,929),(49,320),(50,126),(51,830),(52,154),(53,546),(54,5),(56,673),(57,664),(58,625),(59,499),(60,988),(61,926),(62,374),(63,229),(64,75),(65,29),(66,504),(67,962),(68,86),(69,968),(70,355),(71,563),(72,812),(73,869),(74,983),(75,130),(76,851),(77,104),(78,194),(79,245),(80,154),(81,544),(82,315),(83,632),(84,353),(85,391),(86,802),(87,793),(88,91),(89,121),(90,844),(91,403),(92,826),(93,524),(94,253),(95,130),(97,595),(98,559),(99,846),(100,773),(101,661),(102,134),(103,847),(104,475),(105,236),(106,4),(107,289),(108,3),(109,229),(110,271),(111,11),(112,135),(113,451),(114,406),(115,450),(117,437),(118,501),(119,655),(120,662),(121,184),(122,955),(123,426),(124,993),(125,689),(126,653),(127,373),(128,275),(129,137),(130,399),(131,1)]
]
private def checkLURowAt_5 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 6 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 6 rs.i) (tagModNat 3 rs.j) colsList rs (lRows_5.getD (i - 130) []) pivL uCols

private def packedRow_5 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 6 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 6 rs.i) (tagModNat 3 rs.j) rs (lRows_5.getD (i - 130) []) packedColumns

private theorem packedRow_sound_5 (i : Nat) (h : packedRow_5 i = true) :
    checkLURowAt_5 i = true := by
  unfold checkLURowAt_5
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

private def checkLRowAt_5 (i : Nat) : Bool :=
  checkLRow i (lRows_5.getD (i - 130) [])

private theorem lChk_5_0 :
    ((List.range 2).all fun off => checkLRowAt_5 (130 + off)) = true := by decide +kernel
private theorem luChk_5_0 :
    ((List.range 2).all fun off => checkLURowAt_5 (130 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_5 130 2 (by decide +kernel)

theorem lOk_5 (i : Fin 132) (_hlo : 130 ≤ i.val) (_hhi : i.val < 132) :
    checkLRow i.val (lRows_5.getD (i.val - 130) []) = true := by
  change checkLRowAt_5 i.val = true
  have h := List.all_eq_true.mp lChk_5_0 (i.val - 130) (List.mem_range.mpr (by omega))
  rw [show 130 + (i.val - 130) = i.val by omega] at h
  exact h

theorem luOk_5 (i : Fin 132) (_hlo : 130 ≤ i.val) (_hhi : i.val < 132) (j : Fin 132) :
    dotSparse (lRows_5.getD (i.val - 130) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 8
        (intMod1009 (labelZ 6 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 6 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_5 i.val = true := by
    have h := List.all_eq_true.mp luChk_5_0 (i.val - 130) (List.mem_range.mpr (by omega))
    rw [show 130 + (i.val - 130) = i.val by omega] at h
    exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 6 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 6 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_5.getD (i.val - 130) []) pivL uCols = true := by
    unfold checkLURowAt_5 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 132) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_5.getD (i.val - 130) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 139 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B

#print axioms Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B.lOk_5
#print axioms Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B.luOk_5
