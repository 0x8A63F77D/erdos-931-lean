module
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_1 : List (List (Nat × Nat)) := [
  [(0,869),(1,852),(2,81),(3,618),(4,448),(5,656),(6,678),(7,506),(8,726),(9,869),(16,956),(17,60),(18,253),(19,275),(20,576),(21,759),(22,621),(23,658),(24,864),(25,819),(26,384),(27,800),(28,757),(29,807),(30,492),(31,127),(32,1)],
  [(0,787),(1,515),(2,287),(3,343),(4,536),(5,767),(6,925),(7,787),(8,515),(16,836),(17,144),(18,913),(19,633),(20,410),(21,571),(22,548),(23,558),(24,582),(25,964),(26,701),(27,311),(28,659),(29,657),(30,106),(31,120),(32,78),(33,1)],
  [(0,8),(1,600),(2,16),(3,120),(4,928),(5,787),(6,503),(7,751),(8,830),(9,920),(10,8),(16,732),(17,373),(18,702),(19,259),(20,171),(21,543),(22,451),(23,731),(24,189),(25,879),(26,560),(27,336),(28,897),(29,656),(30,72),(31,792),(32,613),(33,678),(34,1)],
  [(3,344),(4,11),(5,884),(6,40),(7,317),(8,60),(9,132),(10,471),(11,675),(12,307),(13,996),(14,122),(15,549),(16,308),(17,698),(18,265),(19,955),(20,843),(21,568),(22,663),(25,634),(26,932),(27,787),(28,747),(29,779),(30,891),(31,440),(32,729),(33,413),(34,491),(35,1)],
  [(3,632),(4,986),(5,115),(6,553),(7,596),(8,304),(9,834),(10,353),(11,851),(12,398),(13,607),(14,914),(15,530),(16,322),(17,731),(18,749),(19,547),(20,435),(21,234),(22,2),(25,40),(26,6),(27,839),(28,253),(29,284),(30,52),(31,239),(32,131),(33,523),(34,757),(35,347),(36,1)],
  [(0,787),(1,515),(2,287),(3,383),(4,725),(5,213),(6,174),(7,492),(8,4),(9,982),(10,189),(11,221),(12,558),(13,787),(16,623),(17,890),(18,204),(19,448),(20,154),(21,260),(22,221),(23,696),(24,856),(25,61),(26,631),(27,1001),(28,535),(29,848),(30,448),(31,373),(32,733),(34,658),(35,149),(36,769),(37,1)],
  [(0,869),(1,852),(2,81),(3,5),(4,402),(5,103),(6,411),(7,327),(8,864),(9,407),(10,329),(11,543),(12,409),(13,658),(14,934),(15,869),(16,868),(17,842),(18,852),(19,483),(20,107),(21,597),(22,45),(23,958),(24,202),(25,836),(26,13),(27,378),(29,341),(30,626),(31,973),(32,870),(33,478),(34,102),(35,732),(36,470),(37,629),(38,1)],
  [(0,869),(1,852),(2,81),(3,869),(4,852),(16,208),(17,735),(18,78),(19,753),(20,618),(21,712),(22,312),(23,904),(24,99),(25,220),(26,891),(27,254),(28,325),(29,34),(30,573),(31,302),(32,117),(33,548),(34,493),(35,981),(36,883),(37,919),(38,109),(39,1)],
  [(3,974),(4,213),(5,626),(6,284),(7,881),(8,606),(9,934),(10,440),(11,641),(12,242),(13,986),(14,50),(15,803),(16,373),(17,282),(18,653),(19,112),(20,403),(21,477),(22,285),(25,340),(26,711),(27,537),(28,211),(29,947),(30,29),(31,947),(32,1002),(33,626),(34,249),(35,946),(36,990),(37,593),(38,792),(39,95),(40,1)],
  [(3,884),(4,715),(5,476),(6,385),(7,799),(8,394),(9,267),(10,263),(11,581),(12,719),(13,886),(14,209),(15,994),(16,753),(17,140),(18,296),(19,511),(20,511),(21,306),(22,139),(25,835),(26,824),(27,719),(28,994),(29,354),(30,148),(31,342),(32,859),(33,1005),(34,742),(35,657),(36,179),(37,732),(38,83),(39,553),(40,201),(41,1)],
  [(3,128),(4,519),(5,367),(6,282),(7,41),(8,48),(9,123),(10,976),(11,864),(12,504),(13,710),(14,456),(15,980),(16,46),(17,525),(18,991),(19,916),(20,404),(21,176),(22,420),(25,259),(26,875),(27,147),(28,849),(29,332),(30,241),(31,847),(32,709),(33,333),(34,35),(35,913),(36,538),(37,864),(38,118),(39,641),(40,617),(41,613),(42,1)],
  [(3,380),(4,248),(5,752),(6,905),(7,403),(8,964),(9,392),(10,561),(11,412),(12,627),(13,241),(14,313),(15,706),(16,749),(17,821),(18,368),(19,864),(20,979),(21,2),(22,792),(25,935),(26,682),(27,347),(28,848),(29,822),(30,258),(31,926),(32,870),(33,480),(34,71),(35,971),(36,122),(37,614),(38,832),(39,162),(40,29),(41,104),(42,930),(43,1)]
]
private def checkLURowAt_1 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) colsList rs (lRows_1.getD (i - 32) []) pivL uCols

private def packedRow_1 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) rs (lRows_1.getD (i - 32) []) packedColumns

private theorem packedRow_sound_1 (i : Nat) (h : packedRow_1 i = true) :
    checkLURowAt_1 i = true := by
  unfold checkLURowAt_1
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

private def checkLRowAt_1 (i : Nat) : Bool :=
  checkLRow i (lRows_1.getD (i - 32) [])

private theorem lChk_1_0 :
    ((List.range 4).all fun off => checkLRowAt_1 (32 + off)) = true := by decide +kernel
private theorem luChk_1_0 :
    ((List.range 4).all fun off => checkLURowAt_1 (32 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_1 32 4 (by decide +kernel)

private theorem lChk_1_1 :
    ((List.range 4).all fun off => checkLRowAt_1 (36 + off)) = true := by decide +kernel
private theorem luChk_1_1 :
    ((List.range 4).all fun off => checkLURowAt_1 (36 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_1 36 4 (by decide +kernel)

private theorem lChk_1_2 :
    ((List.range 4).all fun off => checkLRowAt_1 (40 + off)) = true := by decide +kernel
private theorem luChk_1_2 :
    ((List.range 4).all fun off => checkLURowAt_1 (40 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_1 40 4 (by decide +kernel)

theorem lOk_1 (i : Fin 132) (_hlo : 32 ≤ i.val) (_hhi : i.val < 44) :
    checkLRow i.val (lRows_1.getD (i.val - 32) []) = true := by
  change checkLRowAt_1 i.val = true
  by_cases h_0_2 : i.val - 32 < 8
  ·
    by_cases h_0_1 : i.val - 32 < 4
    ·
      have h := List.all_eq_true.mp lChk_1_0 (i.val - 32) (List.mem_range.mpr (by omega))
      rw [show 32 + (i.val - 32) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_1_1 (i.val - 36) (List.mem_range.mpr (by omega))
      rw [show 36 + (i.val - 36) = i.val by omega] at h
      exact h
  ·
    have h := List.all_eq_true.mp lChk_1_2 (i.val - 40) (List.mem_range.mpr (by omega))
    rw [show 40 + (i.val - 40) = i.val by omega] at h
    exact h

theorem luOk_1 (i : Fin 132) (_hlo : 32 ≤ i.val) (_hhi : i.val < 44) (j : Fin 132) :
    dotSparse (lRows_1.getD (i.val - 32) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 4
        (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
        (tagModNat 22 (repSpec (rperm i)).i)
        (tagModNat 4 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_1 i.val = true := by
    by_cases h_0_2 : i.val - 32 < 8
    ·
      by_cases h_0_1 : i.val - 32 < 4
      ·
        have h := List.all_eq_true.mp luChk_1_0 (i.val - 32) (List.mem_range.mpr (by omega))
        rw [show 32 + (i.val - 32) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_1_1 (i.val - 36) (List.mem_range.mpr (by omega))
        rw [show 36 + (i.val - 36) = i.val by omega] at h
        exact h
    ·
      have h := List.all_eq_true.mp luChk_1_2 (i.val - 40) (List.mem_range.mpr (by omega))
      rw [show 40 + (i.val - 40) = i.val by omega] at h
      exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 22 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_1.getD (i.val - 32) []) pivL uCols = true := by
    unfold checkLURowAt_1 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 132) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_1.getD (i.val - 32) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 141 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.lOk_1
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.luOk_1
