module
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_3 : List (List (Nat × Nat)) := [
  [(0,8),(1,600),(2,16),(3,440),(4,712),(5,608),(6,195),(7,970),(8,102),(9,806),(10,493),(11,115),(12,8),(16,260),(17,982),(18,593),(19,572),(20,309),(21,637),(22,257),(23,243),(24,850),(25,100),(26,216),(27,956),(28,299),(29,154),(30,886),(31,492),(32,185),(33,951),(34,653),(35,863),(36,498),(37,576),(38,635),(39,793),(40,129),(41,28),(42,805),(43,192),(44,16),(47,866),(48,968),(49,897),(50,465),(51,725),(52,506),(53,869),(54,858),(55,629),(56,952),(57,1)],
  [(0,869),(1,852),(2,81),(3,372),(4,446),(5,459),(6,176),(7,178),(8,387),(9,21),(10,958),(11,510),(12,869),(16,260),(17,594),(18,979),(19,417),(20,211),(21,864),(22,813),(23,169),(24,382),(25,141),(27,669),(28,425),(29,169),(30,71),(31,725),(32,369),(33,337),(34,468),(35,396),(36,377),(37,898),(38,503),(39,420),(40,590),(41,394),(42,733),(43,972),(44,81),(47,6),(48,955),(49,659),(50,19),(51,218),(52,253),(53,890),(54,973),(55,400),(56,202),(57,138),(58,1)],
  [(0,869),(1,852),(2,81),(3,372),(4,446),(5,459),(6,176),(7,178),(8,387),(9,21),(10,958),(11,510),(12,869),(16,824),(17,307),(18,839),(19,417),(20,806),(21,190),(22,699),(23,42),(24,259),(25,673),(26,975),(27,270),(28,3),(29,382),(30,71),(31,725),(32,369),(33,337),(34,468),(35,396),(36,377),(37,898),(38,503),(39,420),(40,590),(41,394),(42,733),(43,972),(44,81),(47,928),(48,490),(49,801),(50,725),(51,470),(52,444),(53,398),(54,486),(55,646),(56,457),(57,317),(58,464),(59,1)],
  [(0,787),(1,515),(2,287),(3,907),(4,73),(5,281),(6,798),(7,830),(8,138),(9,336),(10,193),(11,88),(12,787),(16,657),(17,701),(18,640),(19,618),(20,85),(21,488),(22,448),(23,185),(24,994),(25,955),(26,943),(27,452),(28,339),(29,993),(30,127),(31,501),(32,859),(33,347),(34,425),(35,282),(36,987),(37,242),(38,985),(39,666),(40,359),(41,250),(42,629),(43,417),(44,287),(47,444),(48,590),(49,394),(50,702),(51,687),(52,181),(53,727),(54,363),(55,438),(56,356),(57,379),(58,93),(59,248),(60,1)],
  [(16,531),(17,20),(18,35),(19,810),(20,211),(21,510),(22,583),(23,595),(24,452),(25,920),(26,687),(27,13),(28,458),(29,419),(47,991),(48,330),(49,145),(50,787),(51,761),(53,235),(54,451),(55,901),(56,456),(57,423),(58,306),(59,905),(60,658),(61,1)],
  [(0,505),(1,542),(2,1),(3,512),(4,58),(5,869),(6,599),(7,110),(8,178),(9,562),(10,505),(16,467),(17,602),(18,502),(19,924),(20,706),(21,37),(22,280),(23,941),(24,644),(25,560),(26,646),(27,325),(28,454),(29,458),(30,509),(31,554),(32,732),(33,673),(34,946),(47,842),(48,588),(49,417),(50,913),(51,918),(52,682),(53,531),(54,741),(55,361),(56,469),(57,917),(58,647),(59,444),(60,505),(61,72),(62,1)],
  [(0,505),(1,542),(2,1),(3,515),(4,283),(5,729),(6,189),(7,817),(8,735),(9,675),(10,320),(11,529),(12,176),(13,505),(16,332),(17,142),(18,936),(19,291),(20,483),(21,339),(22,158),(23,173),(24,356),(25,333),(26,174),(27,735),(28,104),(29,312),(30,100),(31,831),(32,551),(34,273),(35,781),(36,523),(37,784),(47,559),(48,644),(49,807),(50,933),(51,740),(52,455),(53,978),(54,198),(55,258),(56,449),(57,467),(58,625),(59,278),(61,192),(62,593),(63,1)],
  [(0,869),(1,852),(2,81),(3,869),(4,852),(16,619),(17,950),(18,185),(19,867),(20,302),(21,874),(22,16),(23,889),(24,412),(25,761),(26,778),(27,855),(28,11),(29,250),(30,573),(31,302),(32,117),(33,548),(34,493),(35,981),(36,883),(37,919),(38,109),(39,1),(47,789),(48,374),(49,680),(50,363),(51,350),(52,462),(53,841),(54,243),(55,815),(56,122),(57,980),(58,242),(59,697),(60,119),(61,755),(62,588),(63,785),(64,1)],
  [(0,869),(1,852),(2,81),(3,927),(4,672),(5,858),(6,573),(7,479),(8,775),(9,44),(10,869),(16,704),(17,223),(18,946),(19,266),(20,392),(21,104),(22,83),(23,398),(24,230),(25,417),(26,587),(27,85),(28,638),(29,783),(30,869),(31,478),(32,770),(33,27),(34,951),(47,913),(48,793),(49,246),(50,873),(51,684),(52,33),(53,595),(54,287),(55,461),(56,37),(57,643),(58,584),(59,640),(60,453),(61,580),(62,56),(63,77),(64,941),(65,1)]
]
private def checkLURowAt_3 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) colsList rs (lRows_3.getD (i - 57) []) pivL uCols

private def packedRow_3 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) rs (lRows_3.getD (i - 57) []) packedColumns

private theorem packedRow_sound_3 (i : Nat) (h : packedRow_3 i = true) :
    checkLURowAt_3 i = true := by
  unfold checkLURowAt_3
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

private def checkLRowAt_3 (i : Nat) : Bool :=
  checkLRow i (lRows_3.getD (i - 57) [])

private theorem lChk_3_0 :
    ((List.range 4).all fun off => checkLRowAt_3 (57 + off)) = true := by decide +kernel
private theorem luChk_3_0 :
    ((List.range 4).all fun off => checkLURowAt_3 (57 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_3 57 4 (by decide +kernel)

private theorem lChk_3_1 :
    ((List.range 4).all fun off => checkLRowAt_3 (61 + off)) = true := by decide +kernel
private theorem luChk_3_1 :
    ((List.range 4).all fun off => checkLURowAt_3 (61 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_3 61 4 (by decide +kernel)

private theorem lChk_3_2 :
    ((List.range 1).all fun off => checkLRowAt_3 (65 + off)) = true := by decide +kernel
private theorem luChk_3_2 :
    ((List.range 1).all fun off => checkLURowAt_3 (65 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_3 65 1 (by decide +kernel)

theorem lOk_3 (i : Fin 132) (_hlo : 57 ≤ i.val) (_hhi : i.val < 66) :
    checkLRow i.val (lRows_3.getD (i.val - 57) []) = true := by
  change checkLRowAt_3 i.val = true
  by_cases h_0_2 : i.val - 57 < 8
  ·
    by_cases h_0_1 : i.val - 57 < 4
    ·
      have h := List.all_eq_true.mp lChk_3_0 (i.val - 57) (List.mem_range.mpr (by omega))
      rw [show 57 + (i.val - 57) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_3_1 (i.val - 61) (List.mem_range.mpr (by omega))
      rw [show 61 + (i.val - 61) = i.val by omega] at h
      exact h
  ·
    have h := List.all_eq_true.mp lChk_3_2 (i.val - 65) (List.mem_range.mpr (by omega))
    rw [show 65 + (i.val - 65) = i.val by omega] at h
    exact h

theorem luOk_3 (i : Fin 132) (_hlo : 57 ≤ i.val) (_hhi : i.val < 66) (j : Fin 132) :
    dotSparse (lRows_3.getD (i.val - 57) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 4
        (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
        (tagModNat 22 (repSpec (rperm i)).i)
        (tagModNat 4 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_3 i.val = true := by
    by_cases h_0_2 : i.val - 57 < 8
    ·
      by_cases h_0_1 : i.val - 57 < 4
      ·
        have h := List.all_eq_true.mp luChk_3_0 (i.val - 57) (List.mem_range.mpr (by omega))
        rw [show 57 + (i.val - 57) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_3_1 (i.val - 61) (List.mem_range.mpr (by omega))
        rw [show 61 + (i.val - 61) = i.val by omega] at h
        exact h
    ·
      have h := List.all_eq_true.mp luChk_3_2 (i.val - 65) (List.mem_range.mpr (by omega))
      rw [show 65 + (i.val - 65) = i.val by omega] at h
      exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 22 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_3.getD (i.val - 57) []) pivL uCols = true := by
    unfold checkLURowAt_3 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 132) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_3.getD (i.val - 57) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 141 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.lOk_3
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.luOk_3
