module
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_1 : List (List (Nat × Nat)) := [
  [(29,588),(30,1),(31,639),(32,1)],
  [(29,1007),(31,125),(32,5),(33,1)],
  [(29,327),(30,1),(31,808),(32,304),(33,341),(34,1)],
  [(29,334),(30,1),(32,593),(33,675),(34,1),(35,1)],
  [(0,1),(1,10),(2,15),(3,7),(4,1),(29,355),(30,977),(31,741),(32,574),(33,710),(34,977),(35,40),(36,1)],
  [(29,676),(31,693),(32,797),(33,508),(35,403),(36,368),(37,1)],
  [(29,572),(30,1),(31,742),(32,568),(33,197),(34,491),(35,341),(36,170),(37,777),(38,1)],
  [(0,1),(29,874),(30,977),(31,323),(32,730),(33,567),(34,432),(35,430),(36,669),(37,464),(38,977),(39,1)],
  [(29,143),(30,1),(31,543),(32,175),(33,603),(34,491),(35,668),(36,110),(37,951),(38,1),(39,782),(40,1)],
  [(29,149),(31,182),(32,904),(33,393),(35,531),(36,533),(37,177),(39,892),(40,497),(41,1)],
  [(29,1002),(30,1),(31,120),(32,241),(33,591),(34,514),(35,36),(36,574),(37,12),(38,881),(39,317),(40,157),(41,325),(42,1)],
  [(29,755),(30,1),(31,355),(32,470),(33,800),(34,514),(35,496),(36,78),(37,3),(38,881),(39,379),(40,617),(41,667),(42,1),(43,1)],
  [(0,1),(1,15),(2,35),(3,28),(4,9),(5,113),(6,1),(29,14),(30,977),(31,883),(32,849),(33,692),(34,705),(35,237),(36,107),(37,985),(38,60),(39,257),(40,196),(41,582),(42,977),(43,40),(44,1)],
  [(29,562),(31,974),(32,600),(33,835),(35,984),(36,603),(37,310),(39,893),(40,852),(41,128),(43,584),(44,132),(45,1)],
  [(29,946),(30,1),(31,5),(32,635),(33,138),(34,757),(35,159),(36,727),(37,450),(38,525),(39,92),(40,803),(41,316),(42,929),(43,685),(45,34),(46,1)],
  [(29,741),(30,1),(31,66),(32,754),(33,69),(34,757),(35,754),(36,738),(37,617),(38,525),(39,495),(40,948),(41,158),(42,929),(43,544),(44,421),(45,17),(46,1),(47,1)],
  [(0,1),(1,21),(2,70),(3,84),(4,45),(5,898),(6,333),(7,1),(29,126),(30,977),(31,184),(32,768),(33,95),(34,1001),(36,886),(37,109),(38,353),(39,534),(40,424),(41,510),(42,542),(43,423),(44,505),(45,272),(46,977),(47,56),(48,1)],
  [(29,577),(31,375),(32,211),(33,566),(35,634),(36,643),(37,658),(39,207),(40,396),(41,690),(43,374),(44,337),(45,16),(47,754),(48,299),(49,1)],
  [(29,286),(31,260),(32,175),(33,215),(35,631),(36,870),(39,899),(40,688),(41,199),(43,162),(44,558),(45,182),(47,91),(48,312),(49,59),(50,1)],
  [(29,403),(31,1001),(32,217),(33,280),(35,664),(36,222),(37,693),(39,222),(40,24),(43,957),(44,976),(45,458),(47,690),(48,897),(49,184),(50,279),(51,1)],
  [(29,949),(31,628),(32,153),(33,966),(35,768),(36,183),(37,601),(39,935),(40,154),(41,917),(43,586),(44,2),(45,470),(47,223),(48,242),(49,842),(50,940),(51,69),(52,1)],
  [(29,588),(31,416),(32,145),(33,441),(35,945),(36,892),(37,439),(39,868),(40,140),(41,361),(43,554),(44,475),(45,862),(47,802),(48,1003),(49,240),(50,935),(51,567),(52,408),(53,1)],
  [(29,929),(31,879),(32,869),(33,58),(35,564),(36,771),(37,465),(39,821),(40,307),(41,890),(43,596),(44,812),(45,494),(47,730),(48,755),(49,731),(50,96),(51,280),(52,304),(53,716),(54,1)],
  [(29,880),(31,111),(32,159),(33,778),(35,248),(36,579),(37,736),(39,24),(40,663),(41,943),(43,801),(44,350),(45,614),(47,815),(48,791),(49,311),(50,536),(51,458),(52,441),(53,683),(54,834),(55,1)],
  [(29,108),(30,1),(31,511),(32,371),(33,726),(34,597),(35,513),(36,569),(37,340),(38,804),(39,166),(40,895),(41,664),(42,895),(43,828),(44,442),(45,1001),(46,525),(47,759),(48,911),(49,197),(50,6),(51,432),(52,249),(53,312),(54,15),(55,976),(56,1)],
  [(0,1),(1,1),(29,145),(30,977),(31,726),(32,473),(33,517),(34,67),(35,885),(36,860),(37,307),(38,506),(39,43),(40,77),(41,534),(42,621),(43,275),(44,55),(45,881),(46,353),(47,796),(48,110),(49,98),(50,830),(51,110),(52,402),(54,328),(56,977),(57,1)],
  [(29,432),(30,1),(31,908),(32,281),(33,443),(34,597),(35,375),(36,441),(37,351),(38,804),(39,802),(40,500),(41,319),(42,895),(43,635),(44,202),(45,993),(46,525),(47,330),(48,461),(49,967),(50,533),(51,772),(52,796),(53,450),(54,562),(55,287),(56,1),(57,637),(58,1)],
  [(0,1),(1,21),(2,70),(3,84),(4,45),(5,898),(6,333),(7,1),(9,272),(10,489),(11,952),(12,996),(13,217),(14,214),(15,920),(16,560),(17,669),(18,625),(19,245),(20,780),(21,482),(22,907),(23,452),(24,594),(25,257),(26,851),(27,1000),(28,309),(29,466),(30,775),(31,633),(32,153),(33,873),(34,15),(35,976),(36,815),(37,886),(38,446),(39,242),(40,167),(41,416),(42,40),(43,938),(44,636),(45,528),(46,790),(47,81),(48,424),(49,529),(50,123),(51,910),(52,175),(53,568),(54,728),(55,21),(56,896),(57,944),(58,819),(59,1)],
  [(32,700),(33,757),(34,69),(35,642),(36,726),(37,465),(38,837),(39,142),(40,641),(41,416),(42,209),(43,396),(44,711),(45,372),(46,94),(47,876),(48,240),(49,750),(50,625),(51,162),(52,572),(53,727),(54,483),(55,123),(56,848),(57,173),(58,253),(59,875),(60,1)],
  [(32,770),(33,267),(34,981),(35,21),(36,65),(37,590),(38,599),(39,400),(40,49),(41,352),(42,863),(43,594),(44,580),(45,983),(46,586),(47,550),(48,168),(49,46),(50,545),(51,423),(52,219),(53,929),(54,986),(55,844),(56,382),(57,254),(58,532),(59,514),(60,731),(61,1)],
  [(1,760),(2,821),(3,25),(4,888),(5,857),(6,787),(7,14),(8,291),(9,165),(10,882),(11,668),(12,549),(13,205),(14,160),(15,336),(16,121),(17,667),(18,375),(19,1004),(20,271),(21,579),(22,856),(23,942),(24,19),(25,817),(26,199),(27,348),(28,649),(29,16),(30,588),(31,510),(32,701),(33,946),(34,824),(35,676),(36,327),(37,398),(39,469),(40,253),(41,554),(42,392),(43,372),(44,242),(46,644),(47,861),(48,575),(49,533),(50,866),(51,397),(52,268),(53,816),(54,84),(55,470),(56,255),(57,953),(58,640),(59,390),(60,779),(61,135),(62,1)],
  [(29,45),(30,1),(31,117),(32,910),(33,237),(34,106),(35,30),(36,217),(38,279),(39,43),(40,760),(41,867),(42,68),(43,63),(44,226),(45,149),(46,445),(47,813),(48,277),(49,685),(50,607),(51,239),(52,195),(53,590),(54,511),(55,58),(56,449),(57,406),(58,124),(59,818),(60,688),(61,101),(62,835),(63,1)]
]
private def checkLURowAt_1 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 108) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 24 rs.i) (tagModNat 3 rs.j) colsList rs (lRows_1.getD (i - 32) []) pivL uCols

private def packedRow_1 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 108) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 24 rs.i) (tagModNat 3 rs.j) rs (lRows_1.getD (i - 32) []) packedColumns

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

theorem lOk_1 (i : Fin 108) (_hlo : 32 ≤ i.val) (_hhi : i.val < 64) :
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

theorem luOk_1 (i : Fin 108) (_hlo : 32 ≤ i.val) (_hhi : i.val < 64) (j : Fin 108) :
    dotSparse (lRows_1.getD (i.val - 32) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 24 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 24 (repSpec (rperm i)).i)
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
      (intMod1009 (labelZ 24 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 24 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_1.getD (i.val - 32) []) pivL uCols = true := by
    unfold checkLURowAt_1 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 108) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_1.getD (i.val - 32) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 120 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J.lOk_1
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J.luOk_1
