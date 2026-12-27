module
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_2 : List (List (Nat × Nat)) := [
  [(0,505),(1,542),(2,1),(3,532),(4,549),(5,38),(6,832),(7,439),(8,637),(9,681),(10,220),(11,827),(12,505),(16,202),(17,716),(18,730),(19,294),(20,409),(21,581),(22,676),(23,453),(24,439),(25,38),(26,673),(27,591),(28,347),(29,474),(30,686),(31,283),(32,453),(33,627),(34,230),(35,117),(36,914),(37,36),(38,355),(39,491),(40,954),(41,254),(42,744),(43,12),(44,1)],
  [(0,8),(1,600),(2,16),(3,360),(4,766),(5,69),(6,130),(7,21),(8,566),(9,348),(10,688),(11,894),(12,76),(13,427),(14,8),(16,660),(17,59),(18,898),(19,945),(20,123),(21,836),(22,593),(23,150),(24,575),(25,518),(26,548),(27,810),(28,142),(29,257),(30,355),(31,214),(32,998),(33,510),(34,409),(35,124),(36,1),(37,217),(38,672),(39,653),(40,880),(41,99),(42,257),(43,966),(44,772),(45,1)],
  [(3,834),(4,56),(5,494),(6,972),(7,702),(8,744),(9,988),(10,732),(11,178),(12,605),(13,496),(14,442),(15,913),(16,908),(17,340),(18,1),(19,868),(20,667),(21,357),(22,340),(25,927),(26,540),(27,654),(28,473),(29,784),(30,420),(31,879),(32,426),(33,688),(34,877),(35,555),(36,848),(37,143),(38,165),(39,558),(40,967),(41,730),(42,425),(43,89),(44,849),(45,493),(46,1)],
  [(16,97),(17,717),(18,731),(19,739),(20,953),(21,971),(22,522),(23,598),(24,765),(25,292),(26,1008),(27,181),(28,340),(29,648),(47,1)],
  [(0,869),(1,852),(2,81),(3,589),(4,538),(5,111),(6,247),(7,869),(8,852),(16,756),(17,439),(18,997),(19,325),(20,919),(21,554),(22,117),(23,415),(24,764),(25,912),(26,138),(27,542),(28,185),(29,53),(30,385),(31,512),(32,131),(33,946),(47,402),(48,1)],
  [(0,505),(1,542),(2,1),(3,506),(4,617),(5,1005),(6,709),(7,505),(8,542),(16,703),(17,723),(18,692),(19,655),(20,690),(21,152),(22,482),(23,1),(24,939),(25,62),(26,368),(27,616),(28,503),(29,68),(30,366),(31,243),(32,612),(33,784),(47,323),(48,420),(49,1)],
  [(0,8),(1,600),(2,16),(3,24),(4,791),(5,945),(6,245),(7,8),(8,600),(16,677),(17,107),(18,665),(19,387),(20,249),(21,827),(22,208),(23,845),(24,156),(25,747),(26,599),(27,284),(28,41),(29,391),(30,811),(31,861),(32,711),(33,436),(47,720),(48,407),(49,742),(50,1)],
  [(16,215),(17,445),(18,862),(19,214),(20,592),(21,496),(22,856),(23,337),(24,73),(25,728),(26,223),(27,704),(28,167),(29,944),(47,9),(48,402),(49,979),(50,110),(51,1)],
  [(0,869),(1,852),(2,81),(3,589),(4,538),(5,111),(6,247),(7,869),(8,852),(16,455),(17,825),(18,1001),(19,429),(20,161),(21,420),(22,667),(23,10),(24,678),(25,78),(26,145),(27,759),(28,747),(29,498),(30,385),(31,512),(32,131),(33,946),(47,484),(48,591),(49,483),(50,234),(51,89),(52,1)],
  [(0,505),(1,542),(2,1),(3,506),(4,617),(5,1005),(6,709),(7,505),(8,542),(16,637),(17,516),(18,101),(19,277),(20,605),(21,457),(22,913),(23,46),(24,662),(25,134),(26,656),(27,745),(28,278),(29,295),(30,366),(31,243),(32,612),(33,784),(47,426),(48,965),(49,213),(50,949),(51,3),(52,359),(53,1)],
  [(16,106),(17,379),(18,997),(20,665),(21,474),(22,615),(23,454),(24,576),(25,485),(26,23),(27,709),(28,62),(29,958),(47,168),(48,659),(49,73),(50,822),(51,432),(52,887),(53,841),(54,1)],
  [(16,198),(17,232),(18,245),(19,58),(20,14),(21,802),(22,667),(23,611),(24,625),(25,945),(26,309),(27,891),(28,513),(29,479),(47,355),(48,286),(49,523),(50,929),(51,658),(52,116),(53,879),(54,897),(55,1)],
  [(0,505),(1,542),(2,1),(3,532),(4,549),(5,38),(6,832),(7,439),(8,637),(9,681),(10,220),(11,827),(12,505),(16,919),(17,700),(18,226),(19,290),(20,560),(21,154),(22,976),(23,355),(24,209),(25,519),(26,461),(27,928),(28,49),(29,664),(30,686),(31,283),(32,453),(33,627),(34,230),(35,117),(36,914),(37,36),(38,355),(39,491),(40,954),(41,254),(42,744),(43,12),(44,1),(47,346),(49,533),(50,194),(51,338),(52,873),(53,301),(54,951),(55,834),(56,1)]
]
private def checkLURowAt_2 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) colsList rs (lRows_2.getD (i - 44) []) pivL uCols

private def packedRow_2 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) rs (lRows_2.getD (i - 44) []) packedColumns

private theorem packedRow_sound_2 (i : Nat) (h : packedRow_2 i = true) :
    checkLURowAt_2 i = true := by
  unfold checkLURowAt_2
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

private def checkLRowAt_2 (i : Nat) : Bool :=
  checkLRow i (lRows_2.getD (i - 44) [])

private theorem lChk_2_0 :
    ((List.range 4).all fun off => checkLRowAt_2 (44 + off)) = true := by decide +kernel
private theorem luChk_2_0 :
    ((List.range 4).all fun off => checkLURowAt_2 (44 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_2 44 4 (by decide +kernel)

private theorem lChk_2_1 :
    ((List.range 4).all fun off => checkLRowAt_2 (48 + off)) = true := by decide +kernel
private theorem luChk_2_1 :
    ((List.range 4).all fun off => checkLURowAt_2 (48 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_2 48 4 (by decide +kernel)

private theorem lChk_2_2 :
    ((List.range 4).all fun off => checkLRowAt_2 (52 + off)) = true := by decide +kernel
private theorem luChk_2_2 :
    ((List.range 4).all fun off => checkLURowAt_2 (52 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_2 52 4 (by decide +kernel)

private theorem lChk_2_3 :
    ((List.range 1).all fun off => checkLRowAt_2 (56 + off)) = true := by decide +kernel
private theorem luChk_2_3 :
    ((List.range 1).all fun off => checkLURowAt_2 (56 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_2 56 1 (by decide +kernel)

theorem lOk_2 (i : Fin 132) (_hlo : 44 ≤ i.val) (_hhi : i.val < 57) :
    checkLRow i.val (lRows_2.getD (i.val - 44) []) = true := by
  change checkLRowAt_2 i.val = true
  by_cases h_0_3 : i.val - 44 < 8
  ·
    by_cases h_0_1 : i.val - 44 < 4
    ·
      have h := List.all_eq_true.mp lChk_2_0 (i.val - 44) (List.mem_range.mpr (by omega))
      rw [show 44 + (i.val - 44) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_2_1 (i.val - 48) (List.mem_range.mpr (by omega))
      rw [show 48 + (i.val - 48) = i.val by omega] at h
      exact h
  ·
    by_cases h_2_3 : i.val - 44 < 12
    ·
      have h := List.all_eq_true.mp lChk_2_2 (i.val - 52) (List.mem_range.mpr (by omega))
      rw [show 52 + (i.val - 52) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_2_3 (i.val - 56) (List.mem_range.mpr (by omega))
      rw [show 56 + (i.val - 56) = i.val by omega] at h
      exact h

theorem luOk_2 (i : Fin 132) (_hlo : 44 ≤ i.val) (_hhi : i.val < 57) (j : Fin 132) :
    dotSparse (lRows_2.getD (i.val - 44) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 4
        (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
        (tagModNat 22 (repSpec (rperm i)).i)
        (tagModNat 4 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_2 i.val = true := by
    by_cases h_0_3 : i.val - 44 < 8
    ·
      by_cases h_0_1 : i.val - 44 < 4
      ·
        have h := List.all_eq_true.mp luChk_2_0 (i.val - 44) (List.mem_range.mpr (by omega))
        rw [show 44 + (i.val - 44) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_2_1 (i.val - 48) (List.mem_range.mpr (by omega))
        rw [show 48 + (i.val - 48) = i.val by omega] at h
        exact h
    ·
      by_cases h_2_3 : i.val - 44 < 12
      ·
        have h := List.all_eq_true.mp luChk_2_2 (i.val - 52) (List.mem_range.mpr (by omega))
        rw [show 52 + (i.val - 52) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_2_3 (i.val - 56) (List.mem_range.mpr (by omega))
        rw [show 56 + (i.val - 56) = i.val by omega] at h
        exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 22 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_2.getD (i.val - 44) []) pivL uCols = true := by
    unfold checkLURowAt_2 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 132) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_2.getD (i.val - 44) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 141 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.lOk_2
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.luOk_2
