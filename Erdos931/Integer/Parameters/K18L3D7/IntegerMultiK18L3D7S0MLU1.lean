module
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S0MUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_1 : List (List (Nat × Nat)) := [
  [(28,202),(29,665),(30,240),(31,793),(32,1)],
  [(28,606),(29,321),(30,448),(31,673),(32,405),(33,1)],
  [(28,608),(29,598),(30,425),(31,704),(32,893),(33,278),(34,1)],
  [(28,3),(29,622),(30,775),(31,35),(32,715),(33,174),(34,15),(35,1)],
  [(28,407),(29,761),(30,274),(31,224),(32,780),(33,742),(34,119),(35,17),(36,1)],
  [(37,1)],
  [(37,204),(38,1)],
  [(37,202),(38,29),(39,1)],
  [(37,405),(38,902),(39,195),(40,1)],
  [(37,606),(38,672),(39,143),(40,173),(41,1)],
  [(37,809),(38,639),(39,344),(40,578),(41,16),(42,1)],
  [(37,608),(38,117),(39,382),(40,269),(41,39),(42,931),(43,1)],
  [(37,3),(38,131),(39,49),(40,150),(41,842),(42,294),(43,474),(44,1)],
  [(37,407),(38,432),(39,990),(40,531),(41,468),(42,109),(43,988),(44,883),(45,1)],
  [(2,296),(3,583),(4,87),(5,315),(6,708),(7,60),(8,61),(9,399),(11,228),(12,867),(13,658),(14,301),(15,392),(16,878),(17,684),(18,831),(19,219),(20,710),(21,928),(22,720),(23,67),(24,362),(25,792),(26,955),(27,768),(28,178),(29,818),(30,177),(31,778),(32,658),(33,401),(34,701),(35,860),(36,109),(46,1)],
  [(2,133),(3,279),(4,547),(5,554),(6,659),(7,586),(8,24),(9,769),(11,635),(12,941),(13,443),(14,471),(15,543),(16,861),(17,896),(18,469),(19,517),(20,563),(21,301),(22,912),(23,623),(24,324),(25,196),(26,537),(27,771),(28,270),(29,878),(30,824),(31,840),(32,726),(33,835),(34,111),(35,817),(36,154),(37,96),(38,448),(39,172),(40,110),(41,750),(42,715),(43,859),(44,86),(45,205),(46,455),(47,1)],
  [(10,1),(48,1)],
  [(10,1),(48,807),(49,1)],
  [(10,1),(48,404),(49,1008),(50,1)],
  [(10,1),(48,809),(49,6),(50,989),(51,1)],
  [(10,1),(48,810),(49,21),(50,904),(51,9),(52,1)],
  [(10,1),(48,4),(49,50),(50,659),(51,45),(52,789),(53,1)],
  [(10,1),(48,409),(49,99),(50,85),(51,165),(52,90),(53,13),(54,1)],
  [(10,1),(48,7),(49,175),(50,927),(51,495),(52,454),(53,91),(54,318),(55,1)],
  [(2,351),(3,797),(4,427),(5,711),(6,935),(7,712),(8,253),(9,497),(11,355),(12,248),(13,343),(14,597),(15,97),(16,243),(17,56),(18,723),(19,726),(20,701),(21,416),(22,114),(23,204),(24,545),(25,529),(26,950),(27,727),(28,572),(29,724),(30,206),(31,210),(32,686),(33,461),(34,280),(35,961),(36,543),(37,96),(38,448),(39,172),(40,110),(41,750),(42,715),(43,859),(44,86),(45,205),(46,366),(47,1),(48,445),(49,470),(50,608),(51,885),(52,807),(53,820),(54,655),(55,791),(56,1)],
  [(2,980),(3,115),(4,686),(5,35),(6,427),(7,23),(8,747),(9,720),(11,194),(12,449),(13,684),(14,902),(15,507),(16,19),(17,495),(18,61),(19,658),(20,949),(21,899),(22,967),(23,142),(24,118),(25,615),(26,540),(27,910),(28,653),(29,811),(30,575),(31,794),(32,944),(33,298),(34,238),(35,975),(36,510),(46,611),(48,946),(49,662),(50,624),(51,259),(52,70),(53,896),(54,515),(55,151),(56,247),(57,1)],
  [(2,405),(3,778),(4,499),(5,641),(6,16),(7,941),(8,704),(9,479),(11,37),(12,249),(13,92),(14,946),(15,986),(16,15),(17,499),(18,466),(19,407),(20,574),(21,136),(22,772),(23,470),(24,506),(25,844),(26,943),(27,918),(28,522),(29,642),(30,885),(31,864),(32,791),(33,605),(34,951),(35,131),(36,502),(46,646),(48,427),(49,800),(50,764),(51,824),(52,95),(53,86),(54,162),(55,795),(56,102),(57,263),(58,1)],
  [(2,701),(3,108),(4,188),(5,998),(6,673),(7,627),(8,140),(9,62),(11,70),(12,110),(13,226),(14,3),(15,495),(16,735),(17,137),(18,979),(19,123),(20,152),(21,615),(22,510),(23,582),(24,441),(25,460),(26,650),(27,49),(28,71),(29,578),(30,421),(31,913),(32,628),(33,241),(34,355),(35,670),(36,40),(37,96),(38,27),(39,858),(41,671),(42,42),(43,359),(44,846),(45,75),(46,958),(47,494),(48,826),(49,962),(50,227),(51,416),(52,876),(53,921),(54,535),(55,823),(56,237),(57,99),(59,1)],
  [(2,994),(3,457),(4,131),(5,51),(6,261),(7,152),(8,385),(9,57),(11,527),(12,765),(13,465),(14,548),(15,136),(16,350),(17,208),(18,447),(19,752),(20,969),(21,546),(22,13),(23,136),(24,696),(25,124),(26,655),(27,154),(28,36),(29,427),(30,235),(31,999),(32,820),(33,668),(34,1005),(35,183),(36,139),(37,96),(38,989),(39,363),(40,84),(41,294),(42,874),(43,40),(44,225),(45,403),(46,810),(47,28),(48,273),(49,925),(50,505),(51,196),(52,772),(53,667),(54,881),(55,194),(56,181),(57,714),(58,348),(59,264),(60,1)],
  [(2,818),(3,918),(4,423),(5,181),(6,738),(7,967),(8,990),(9,555),(12,28),(13,335),(14,847),(15,209),(16,388),(17,87),(18,502),(19,642),(20,103),(21,683),(22,839),(23,848),(24,648),(25,864),(26,971),(27,268),(29,899),(30,872),(31,305),(32,64),(33,652),(34,492),(35,490),(36,828),(38,99),(39,606),(40,903),(41,644),(42,712),(43,862),(44,473),(45,157),(46,429),(47,60),(48,21),(49,150),(50,775),(51,687),(52,40),(53,63),(54,685),(55,716),(56,564),(57,812),(58,760),(59,246),(60,903),(61,1)],
  [(2,621),(3,634),(4,132),(5,851),(6,494),(7,934),(8,635),(9,65),(11,635),(12,133),(13,897),(14,820),(15,94),(16,109),(17,450),(18,881),(19,323),(20,19),(21,203),(22,316),(23,325),(24,938),(25,562),(26,838),(27,889),(28,270),(29,649),(30,862),(31,985),(32,157),(33,817),(34,341),(35,672),(36,10),(37,96),(38,27),(39,858),(41,671),(42,42),(43,359),(44,846),(45,75),(46,744),(47,494),(48,474),(49,262),(50,266),(51,386),(52,77),(53,862),(54,499),(55,936),(56,410),(57,554),(59,1),(62,1)],
  [(2,977),(3,235),(4,414),(5,916),(6,355),(7,257),(8,485),(9,727),(11,96),(12,237),(13,975),(14,791),(15,513),(16,148),(17,13),(18,91),(19,47),(20,1004),(21,825),(22,380),(23,17),(24,87),(25,520),(26,208),(27,776),(28,9),(29,359),(30,311),(31,502),(32,205),(33,167),(34,1008),(35,298),(36,287),(37,96),(38,989),(39,363),(40,84),(41,294),(42,874),(43,40),(44,225),(45,403),(46,707),(47,28),(48,147),(49,706),(50,531),(51,476),(52,481),(53,812),(54,592),(55,729),(56,120),(57,357),(58,174),(59,264),(60,1),(62,557),(63,1)]
]
private def checkLURowAt_1 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 171) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 18 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 18 rs.i) (tagModNat 3 rs.j) colsList rs (lRows_1.getD (i - 32) []) pivL uCols

private def packedRow_1 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 171) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 18 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 18 rs.i) (tagModNat 3 rs.j) rs (lRows_1.getD (i - 32) []) packedColumns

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

theorem lOk_1 (i : Fin 171) (_hlo : 32 ≤ i.val) (_hhi : i.val < 64) :
    checkLRow i.val (lRows_1.getD (i.val - 32) []) = true := by
  change checkLRowAt_1 i.val = true
  by_cases h_0 : i.val - 32 < 8
  ·
    have h := List.all_eq_true.mp lChk_1_0 (i.val - 32) (List.mem_range.mpr (by omega))
    rw [show 32 + (i.val - 32) = i.val by omega] at h
    exact h
  ·
    by_cases h_1 : i.val - 32 < 16
    ·
      have h := List.all_eq_true.mp lChk_1_1 (i.val - 40) (List.mem_range.mpr (by omega))
      rw [show 40 + (i.val - 40) = i.val by omega] at h
      exact h
    ·
      by_cases h_2 : i.val - 32 < 24
      ·
        have h := List.all_eq_true.mp lChk_1_2 (i.val - 48) (List.mem_range.mpr (by omega))
        rw [show 48 + (i.val - 48) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp lChk_1_3 (i.val - 56) (List.mem_range.mpr (by omega))
        rw [show 56 + (i.val - 56) = i.val by omega] at h
        exact h

theorem luOk_1 (i : Fin 171) (_hlo : 32 ≤ i.val) (_hhi : i.val < 64) (j : Fin 171) :
    dotSparse (lRows_1.getD (i.val - 32) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 18 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 18 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_1 i.val = true := by
    by_cases h_0 : i.val - 32 < 8
    ·
      have h := List.all_eq_true.mp luChk_1_0 (i.val - 32) (List.mem_range.mpr (by omega))
      rw [show 32 + (i.val - 32) = i.val by omega] at h
      exact h
    ·
      by_cases h_1 : i.val - 32 < 16
      ·
        have h := List.all_eq_true.mp luChk_1_1 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
      ·
        by_cases h_2 : i.val - 32 < 24
        ·
          have h := List.all_eq_true.mp luChk_1_2 (i.val - 48) (List.mem_range.mpr (by omega))
          rw [show 48 + (i.val - 48) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp luChk_1_3 (i.val - 56) (List.mem_range.mpr (by omega))
          rw [show 56 + (i.val - 56) = i.val by omega] at h
          exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 18 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 18 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_1.getD (i.val - 32) []) pivL uCols = true := by
    unfold checkLURowAt_1 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 171) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_1.getD (i.val - 32) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 172 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M.lOk_1
#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M.luOk_1
