module
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_6 : List (List (Nat × Nat)) := [
  [(0,869),(1,852),(2,81),(3,763),(4,1007),(5,306),(6,790),(7,137),(8,723),(9,973),(10,68),(11,499),(12,688),(13,95),(14,869),(16,884),(17,848),(18,552),(19,818),(20,805),(21,363),(22,736),(23,214),(24,728),(25,851),(26,966),(27,86),(28,665),(29,744),(30,599),(31,705),(32,638),(33,690),(34,494),(35,880),(36,951),(37,531),(38,375),(39,468),(40,419),(41,312),(42,229),(43,476),(44,629),(45,951),(47,631),(48,707),(49,113),(50,922),(51,932),(52,149),(53,395),(54,280),(55,684),(56,892),(57,909),(58,824),(59,856),(60,294),(61,106),(62,149),(63,392),(64,155),(65,1005),(66,980),(67,484),(68,223),(69,958),(70,395),(71,227),(72,608),(73,713),(74,175),(75,252),(76,423),(77,617),(78,371),(80,820),(81,1)],
  [(0,869),(1,852),(2,81),(3,87),(4,739),(5,707),(6,137),(7,283),(8,757),(9,692),(10,201),(11,203),(12,161),(13,869),(16,1005),(17,469),(18,290),(19,168),(20,654),(21,164),(22,295),(23,549),(24,608),(25,932),(26,639),(27,636),(28,579),(30,28),(31,717),(32,235),(34,924),(35,703),(36,994),(37,946),(47,191),(48,60),(49,359),(50,366),(51,116),(52,49),(53,746),(54,481),(55,30),(56,108),(57,849),(58,619),(59,446),(60,149),(61,54),(62,137),(63,875),(64,865),(65,41),(66,217),(67,750),(68,522),(69,28),(70,599),(71,638),(72,386),(73,923),(74,770),(75,936),(76,685),(77,658),(78,191),(79,939),(80,343),(81,202),(82,1)],
  [(0,869),(1,852),(2,81),(3,87),(4,739),(5,707),(6,137),(7,283),(8,757),(9,692),(10,201),(11,203),(12,161),(13,869),(16,793),(17,539),(18,340),(19,448),(20,566),(21,674),(22,782),(23,553),(24,286),(25,580),(26,489),(27,597),(28,163),(29,443),(30,28),(31,717),(32,235),(34,924),(35,703),(36,994),(37,946),(47,955),(48,879),(49,599),(50,348),(51,362),(52,283),(53,868),(54,387),(55,637),(56,770),(57,277),(58,566),(59,953),(60,608),(61,365),(62,760),(63,554),(64,210),(65,686),(66,130),(67,619),(68,584),(69,258),(70,232),(71,325),(72,960),(73,423),(74,56),(75,551),(76,449),(77,627),(78,221),(79,277),(80,10),(81,893),(82,682),(83,1)],
  [(0,869),(1,852),(2,81),(3,169),(4,67),(5,555),(6,226),(7,393),(8,520),(9,424),(10,162),(11,869),(16,531),(17,753),(18,681),(19,571),(20,643),(21,652),(22,311),(23,772),(24,338),(25,1004),(26,426),(27,327),(28,525),(29,110),(30,1),(47,373),(48,673),(49,114),(50,518),(51,940),(52,84),(53,936),(55,427),(56,393),(57,279),(58,108),(60,424),(61,581),(62,478),(63,370),(64,529),(65,891),(66,579),(67,274),(68,927),(69,755),(70,946),(71,547),(72,620),(73,89),(74,736),(75,593),(76,18),(77,662),(78,654),(79,588),(80,399),(81,279),(82,127),(83,690),(84,1)],
  [(16,216),(17,595),(18,425),(19,362),(21,63),(22,952),(23,359),(24,609),(25,58),(26,42),(27,859),(28,838),(29,435),(47,966),(48,902),(49,651),(50,703),(51,158),(52,206),(53,402),(54,140),(55,797),(56,443),(57,596),(58,221),(59,908),(60,634),(61,601),(62,139),(63,968),(64,282),(65,522),(66,52),(67,349),(68,245),(69,971),(70,181),(71,597),(72,774),(73,695),(74,164),(75,341),(76,442),(77,210),(78,420),(79,669),(80,426),(81,314),(82,835),(83,982),(84,414),(85,1)],
  [(3,127),(4,444),(5,828),(6,551),(7,610),(8,345),(9,101),(10,722),(11,209),(12,183),(13,390),(14,253),(15,746),(16,575),(17,346),(18,272),(19,440),(20,738),(21,791),(22,411),(25,502),(26,154),(27,46),(28,702),(29,629),(30,719),(31,436),(47,237),(48,924),(49,758),(50,306),(51,132),(52,415),(53,727),(54,163),(55,693),(56,260),(57,375),(58,947),(59,707),(60,977),(61,692),(62,694),(63,550),(64,511),(65,782),(66,283),(67,278),(68,63),(69,908),(70,233),(71,204),(73,929),(74,465),(75,819),(76,645),(77,66),(78,716),(79,111),(80,260),(81,70),(82,500),(83,132),(84,959),(85,765),(86,1)],
  [(3,904),(4,639),(5,140),(6,157),(7,82),(8,337),(9,505),(10,966),(11,354),(12,985),(13,557),(14,330),(15,433),(16,239),(17,148),(18,753),(19,984),(20,659),(21,325),(22,303),(25,288),(26,967),(27,376),(28,681),(29,269),(30,865),(31,913),(32,783),(33,36),(34,730),(35,23),(37,349),(38,361),(39,351),(40,916),(41,496),(42,57),(43,542),(44,204),(45,547),(46,1003),(48,618),(49,864),(50,666),(51,422),(52,616),(53,544),(54,68),(55,99),(56,690),(57,620),(58,17),(59,192),(60,66),(61,403),(62,110),(63,569),(64,994),(65,75),(66,204),(67,433),(68,117),(69,765),(70,119),(71,861),(72,163),(73,16),(74,605),(75,318),(76,218),(77,670),(78,962),(79,393),(80,889),(81,8),(82,262),(83,469),(84,33),(86,329),(87,1)]
]
private def checkLURowAt_6 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) colsList rs (lRows_6.getD (i - 81) []) pivL uCols

private def packedRow_6 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) rs (lRows_6.getD (i - 81) []) packedColumns

private theorem packedRow_sound_6 (i : Nat) (h : packedRow_6 i = true) :
    checkLURowAt_6 i = true := by
  unfold checkLURowAt_6
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

private def checkLRowAt_6 (i : Nat) : Bool :=
  checkLRow i (lRows_6.getD (i - 81) [])

private theorem lChk_6_0 :
    ((List.range 4).all fun off => checkLRowAt_6 (81 + off)) = true := by decide +kernel
private theorem luChk_6_0 :
    ((List.range 4).all fun off => checkLURowAt_6 (81 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_6 81 4 (by decide +kernel)

private theorem lChk_6_1 :
    ((List.range 3).all fun off => checkLRowAt_6 (85 + off)) = true := by decide +kernel
private theorem luChk_6_1 :
    ((List.range 3).all fun off => checkLURowAt_6 (85 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_6 85 3 (by decide +kernel)

theorem lOk_6 (i : Fin 132) (_hlo : 81 ≤ i.val) (_hhi : i.val < 88) :
    checkLRow i.val (lRows_6.getD (i.val - 81) []) = true := by
  change checkLRowAt_6 i.val = true
  by_cases h_0_1 : i.val - 81 < 4
  ·
    have h := List.all_eq_true.mp lChk_6_0 (i.val - 81) (List.mem_range.mpr (by omega))
    rw [show 81 + (i.val - 81) = i.val by omega] at h
    exact h
  ·
    have h := List.all_eq_true.mp lChk_6_1 (i.val - 85) (List.mem_range.mpr (by omega))
    rw [show 85 + (i.val - 85) = i.val by omega] at h
    exact h

theorem luOk_6 (i : Fin 132) (_hlo : 81 ≤ i.val) (_hhi : i.val < 88) (j : Fin 132) :
    dotSparse (lRows_6.getD (i.val - 81) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 4
        (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
        (tagModNat 22 (repSpec (rperm i)).i)
        (tagModNat 4 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_6 i.val = true := by
    by_cases h_0_1 : i.val - 81 < 4
    ·
      have h := List.all_eq_true.mp luChk_6_0 (i.val - 81) (List.mem_range.mpr (by omega))
      rw [show 81 + (i.val - 81) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp luChk_6_1 (i.val - 85) (List.mem_range.mpr (by omega))
      rw [show 85 + (i.val - 85) = i.val by omega] at h
      exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 22 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_6.getD (i.val - 81) []) pivL uCols = true := by
    unfold checkLURowAt_6 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 132) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_6.getD (i.val - 81) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 141 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.lOk_6
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.luOk_6
