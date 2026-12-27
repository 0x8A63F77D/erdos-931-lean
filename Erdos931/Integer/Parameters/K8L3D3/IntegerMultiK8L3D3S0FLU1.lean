module
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_1 : List (List (Nat × Nat)) := [
  [(0,105),(2,113),(3,168),(4,974),(9,896),(10,534),(14,721),(21,567),(32,1)],
  [(0,417),(2,74),(3,869),(4,870),(9,75),(10,464),(14,626),(21,1000),(32,1006),(33,1)],
  [(0,36),(2,500),(3,663),(4,997),(9,928),(10,629),(14,454),(21,938),(32,403),(33,226),(34,1)],
  [(2,572),(3,625),(4,253),(8,1008),(9,925),(10,213),(12,725),(13,360),(14,961),(15,813),(16,689),(17,379),(19,221),(20,608),(21,963),(22,14),(23,167),(24,45),(25,113),(26,411),(27,147),(29,180),(30,5),(31,672),(35,1)],
  [(0,764),(2,409),(3,617),(4,418),(9,909),(10,328),(14,436),(21,283),(32,21),(33,624),(34,612),(36,1)],
  [(2,443),(3,222),(4,206),(37,1)],
  [(2,865),(3,3),(4,630),(37,450),(38,1)],
  [(0,625),(1,473),(2,913),(3,1003),(4,758),(5,192),(6,519),(7,432),(8,144),(9,810),(10,235),(12,473),(14,506),(18,274),(21,484),(22,192),(25,519),(28,370),(32,824),(33,429),(34,370),(36,615),(37,461),(38,753),(39,1)],
  [(2,949),(3,758),(4,767),(37,185),(38,900),(40,1)],
  [(0,849),(1,90),(2,969),(3,502),(4,484),(5,348),(6,942),(7,105),(8,35),(9,323),(10,947),(11,348),(12,90),(14,284),(15,116),(18,808),(21,433),(22,348),(25,942),(28,30),(32,994),(36,832),(37,268),(38,661),(39,900),(40,512),(41,1)],
  [(2,977),(3,337),(4,140),(37,370),(38,548),(40,128),(42,1)],
  [(2,977),(3,337),(4,140),(37,906),(38,450),(40,1),(42,522),(43,1)],
  [(2,469),(3,90),(4,991),(7,199),(8,437),(9,259),(10,972),(12,5),(13,840),(14,841),(18,675),(19,731),(20,471),(21,635),(22,241),(23,128),(24,378),(25,960),(26,849),(27,32),(28,374),(29,337),(30,142),(31,268),(44,1)],
  [(2,755),(3,715),(4,866),(7,314),(8,867),(9,216),(10,834),(12,80),(13,323),(14,339),(18,355),(19,803),(20,741),(21,35),(22,964),(23,512),(24,503),(25,960),(26,849),(27,32),(28,748),(29,674),(30,284),(31,536),(44,1),(45,1)],
  [(2,927),(3,659),(4,383),(7,525),(8,821),(9,670),(10,753),(12,341),(13,225),(14,979),(18,410),(19,529),(20,668),(21,985),(22,210),(23,35),(24,668),(28,160),(29,938),(30,36),(31,429),(45,919),(46,1)],
  [(2,922),(3,432),(4,196),(7,147),(8,201),(9,460),(10,261),(12,799),(13,834),(14,995),(18,663),(19,304),(20,453),(21,360),(22,968),(23,134),(24,939),(28,160),(29,76),(30,596),(31,461),(45,984),(46,169),(47,1)],
  [(2,437),(3,633),(4,205),(7,806),(8,699),(9,508),(10,807),(12,951),(13,230),(14,363),(18,199),(19,601),(20,556),(21,338),(22,200),(23,703),(24,140),(28,160),(29,801),(30,618),(31,80),(45,10),(46,672),(47,1007),(48,1)],
  [(2,382),(3,74),(4,64),(8,968),(9,863),(10,59),(12,128),(13,421),(14,773),(15,606),(16,657),(17,579),(19,37),(20,89),(21,404),(22,222),(23,809),(24,127),(25,858),(26,536),(27,709),(29,588),(30,297),(31,552),(35,842),(44,283),(45,8),(46,210),(47,12),(48,1000),(49,1)],
  [(2,286),(3,577),(4,90),(37,404),(38,469),(40,673),(42,291),(43,75),(50,1)],
  [(2,251),(3,646),(4,538),(37,50),(38,327),(40,338),(42,992),(43,710),(50,999),(51,1)],
  [(2,556),(3,704),(4,375),(37,631),(38,369),(40,675),(42,40),(43,339),(50,974),(51,7),(52,1)],
  [(2,315),(3,557),(4,1002),(40,673),(42,901),(43,131),(45,518),(46,353),(50,250),(51,328),(52,209),(53,1)],
  [(2,648),(3,707),(4,392),(37,1006),(42,266),(43,126),(54,1)],
  [(2,506),(3,788),(4,4),(37,403),(42,585),(43,949),(54,908),(55,1)],
  [(2,8),(3,511),(4,695),(37,21),(42,508),(43,671),(54,487),(55,834),(56,1)],
  [(2,672),(3,210),(4,556),(37,763),(38,668),(40,338),(42,648),(43,780),(50,999),(51,1),(54,435),(57,1)],
  [(2,1),(3,694),(4,175),(37,14),(38,1),(42,831),(43,61),(54,668),(57,793),(58,1)],
  [(2,672),(3,210),(4,556),(37,100),(38,374),(40,886),(42,809),(43,579),(50,738),(51,128),(54,82),(57,192),(58,963),(59,1)],
  [(2,18),(3,375),(4,48),(37,555),(38,739),(40,673),(42,709),(43,184),(50,1),(54,866),(55,421),(57,89),(58,644),(59,894),(60,1)],
  [(2,874),(3,719),(4,649),(37,162),(38,1),(42,149),(43,101),(54,27),(55,739),(57,744),(58,1004),(59,565),(60,938),(61,1)],
  [(2,18),(3,375),(4,48),(37,808),(38,882),(40,379),(42,100),(43,605),(50,128),(54,597),(55,84),(57,944),(58,890),(59,751),(60,192),(61,798),(62,1)],
  [(2,984),(3,295),(4,729),(37,686),(38,1),(42,356),(43,890),(54,101),(55,1),(56,369),(57,622),(58,493),(59,166),(60,700),(61,165),(62,956),(63,1)]
]
private def checkLURowAt_1 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 156) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 8 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 8 rs.i) (tagModNat 3 rs.j) colsList rs (lRows_1.getD (i - 32) []) pivL uCols

private def packedRow_1 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 156) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 8 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 8 rs.i) (tagModNat 3 rs.j) rs (lRows_1.getD (i - 32) []) packedColumns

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

theorem lOk_1 (i : Fin 156) (_hlo : 32 ≤ i.val) (_hhi : i.val < 64) :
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

theorem luOk_1 (i : Fin 156) (_hlo : 32 ≤ i.val) (_hhi : i.val < 64) (j : Fin 156) :
    dotSparse (lRows_1.getD (i.val - 32) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 7
        (intMod1009 (labelZ 8 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 8 (repSpec (rperm i)).i)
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
      (intMod1009 (labelZ 8 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 8 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_1.getD (i.val - 32) []) pivL uCols = true := by
    unfold checkLURowAt_1 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 156) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_1.getD (i.val - 32) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 162 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F

#print axioms Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F.lOk_1
#print axioms Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F.luOk_1
