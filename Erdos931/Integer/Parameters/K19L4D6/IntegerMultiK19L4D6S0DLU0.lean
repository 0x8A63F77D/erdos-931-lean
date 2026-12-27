module
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_0 : List (List (Nat × Nat)) := [
  [(0,1)],
  [(0,81),(1,1)],
  [(1,218),(2,1)],
  [(1,506),(2,766),(3,1)],
  [(1,436),(2,2),(3,436),(4,1)],
  [(1,3),(2,523),(3,5),(4,243),(5,1)],
  [(1,872),(2,4),(3,324),(4,40),(5,162),(6,1)],
  [(1,518),(2,840),(3,369),(4,225),(5,266),(6,446),(7,1)],
  [(1,654),(2,3),(3,735),(4,9),(5,27),(6,410),(7,893),(8,1)],
  [(1,81),(2,5),(3,648),(4,125),(5,567),(6,37),(7,628),(8,278),(9,1)],
  [(1,299),(2,6),(3,125),(4,315),(5,503),(6,21),(7,583),(8,609),(9,444),(10,1)],
  [(1,517),(2,7),(3,200),(4,686),(5,375),(6,758),(7,805),(8,917),(9,667),(10,333),(11,1)],
  [(1,509),(2,280),(3,15),(4,169),(5,511),(6,748),(7,64),(8,243),(12,1)],
  [(1,6),(2,37),(3,34),(4,639),(5,25),(6,243),(12,6),(13,1)],
  [(1,512),(2,803),(3,65),(4,105),(5,577),(6,919),(7,245),(8,960),(9,243),(12,21),(13,978),(14,1)],
  [(1,9),(2,560),(3,111),(4,870),(5,175),(6,58),(7,409),(8,673),(9,938),(10,243),(12,56),(13,184),(14,58),(15,1)],
  [(1,515),(2,317),(3,175),(4,213),(5,371),(6,556),(7,878),(8,851),(9,641),(10,199),(11,243),(12,126),(13,821),(14,893),(15,787),(16,1)],
  [(1,953),(2,9),(3,861),(4,412),(5,366),(6,579),(7,818),(12,459),(13,812),(14,913),(15,887),(16,61),(17,1)],
  [(1,735),(2,8),(3,300),(4,335),(5,750),(6,168),(7,700),(8,462),(9,1007),(10,740),(11,298),(12,84),(13,248),(14,471),(15,198),(16,104),(17,95),(18,1)],
  [(1,12),(2,74),(3,260),(4,685),(5,714),(6,464),(7,588),(8,267),(9,523),(10,218),(11,775),(12,484),(13,463),(14,397),(15,679),(16,489),(17,412),(18,294),(19,1)],
  [(0,6),(3,981),(4,509),(5,80),(6,205),(7,951),(8,505),(12,256),(13,931),(14,46),(15,926),(16,205),(17,719),(18,300),(19,223),(20,1)],
  [(0,1),(3,995),(4,67),(5,541),(6,933),(7,33),(8,99),(9,829),(10,308),(11,254),(12,86),(13,121),(14,182),(15,360),(16,254),(17,138),(18,865),(19,643),(20,171),(21,1)],
  [(0,128),(3,545),(4,320),(5,806),(6,8),(12,862),(13,934),(14,402),(15,476),(16,348),(17,292),(18,417),(19,985),(20,675),(21,566),(22,1)],
  [(0,2),(3,709),(5,813),(12,241),(13,929),(14,511),(15,605),(16,439),(17,998),(18,688),(19,131),(20,592),(21,103),(22,502),(23,1)],
  [(0,81),(1,1),(3,509),(4,138),(5,537),(6,588),(7,901),(8,736),(9,667),(10,87),(11,235),(12,260),(13,800),(14,493),(15,262),(16,729),(17,422),(18,229),(19,449),(20,138),(21,860),(22,459),(23,148),(24,1)],
  [(0,852),(1,160),(3,491),(4,502),(5,712),(6,867),(7,835),(8,842),(9,787),(12,473),(13,434),(14,803),(15,364),(16,919),(17,484),(18,183),(19,795),(20,928),(21,577),(22,557),(23,618),(24,126),(25,1)],
  [(0,417),(1,192),(3,574),(4,700),(5,699),(6,383),(7,735),(8,8),(9,314),(10,787),(12,891),(13,376),(14,503),(15,415),(16,714),(17,608),(18,220),(19,994),(20,126),(21,125),(22,268),(23,412),(24,375),(25,951),(26,1)],
  [(0,324),(1,4),(3,6),(4,869),(5,379),(12,700),(13,18),(14,433),(15,280),(16,1002),(17,433),(18,871),(19,711),(20,626),(21,302),(22,484),(23,168),(24,131),(25,117),(26,755),(27,1)],
  [(0,1),(3,858),(4,263),(5,326),(6,812),(7,991),(8,2),(9,543),(10,235),(11,797),(12,820),(13,764),(14,790),(15,796),(16,102),(17,485),(18,487),(19,449),(20,208),(21,878),(22,851),(23,284),(24,954),(25,733),(26,895),(27,185),(28,1)],
  [(0,1),(3,872),(4,181),(5,713),(6,114),(7,834),(8,419),(9,181),(10,242),(11,655),(12,695),(13,893),(14,698),(15,607),(16,568),(17,808),(18,302),(19,218),(20,66),(21,967),(22,677),(23,74),(24,330),(25,458),(26,847),(27,581),(28,956),(29,1)],
  [(0,287),(1,16),(3,384),(4,523),(5,1000),(6,696),(7,882),(8,905),(9,280),(10,327),(11,658),(12,917),(13,2),(14,500),(15,554),(16,134),(17,323),(18,961),(19,304),(20,482),(21,92),(22,777),(23,147),(24,797),(25,528),(26,669),(27,844),(28,717),(29,604),(30,1)],
  [(0,1),(3,883),(4,150),(5,203),(6,709),(7,336),(8,269),(9,576),(10,19),(11,640),(12,348),(13,303),(14,366),(15,681),(16,176),(17,227),(18,344),(19,477),(20,312),(21,229),(22,786),(23,761),(24,723),(25,877),(26,939),(27,829),(28,652),(29,253),(30,59),(31,1)]
]
private def checkLURowAt_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 110) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 19 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 19 rs.i) (tagModNat 4 rs.j) colsList rs (lRows_0.getD (i - 0) []) pivL uCols

private def packedRow_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 110) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 19 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 19 rs.i) (tagModNat 4 rs.j) rs (lRows_0.getD (i - 0) []) packedColumns

private theorem packedRow_sound_0 (i : Nat) (h : packedRow_0 i = true) :
    checkLURowAt_0 i = true := by
  unfold checkLURowAt_0
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

private def checkLRowAt_0 (i : Nat) : Bool :=
  checkLRow i (lRows_0.getD (i - 0) [])

private theorem lChk_0_0 :
    ((List.range 8).all fun off => checkLRowAt_0 (0 + off)) = true := by decide +kernel
private theorem luChk_0_0 :
    ((List.range 8).all fun off => checkLURowAt_0 (0 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_0 0 8 (by decide +kernel)

private theorem lChk_0_1 :
    ((List.range 8).all fun off => checkLRowAt_0 (8 + off)) = true := by decide +kernel
private theorem luChk_0_1 :
    ((List.range 8).all fun off => checkLURowAt_0 (8 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_0 8 8 (by decide +kernel)

private theorem lChk_0_2 :
    ((List.range 8).all fun off => checkLRowAt_0 (16 + off)) = true := by decide +kernel
private theorem luChk_0_2 :
    ((List.range 8).all fun off => checkLURowAt_0 (16 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_0 16 8 (by decide +kernel)

private theorem lChk_0_3 :
    ((List.range 8).all fun off => checkLRowAt_0 (24 + off)) = true := by decide +kernel
private theorem luChk_0_3 :
    ((List.range 8).all fun off => checkLURowAt_0 (24 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_0 24 8 (by decide +kernel)

theorem lOk_0 (i : Fin 110) (_hlo : 0 ≤ i.val) (_hhi : i.val < 32) :
    checkLRow i.val (lRows_0.getD (i.val - 0) []) = true := by
  change checkLRowAt_0 i.val = true
  by_cases h_0_3 : i.val - 0 < 16
  ·
    by_cases h_0_1 : i.val - 0 < 8
    ·
      have h := List.all_eq_true.mp lChk_0_0 (i.val - 0) (List.mem_range.mpr (by omega))
      rw [show 0 + (i.val - 0) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_0_1 (i.val - 8) (List.mem_range.mpr (by omega))
      rw [show 8 + (i.val - 8) = i.val by omega] at h
      exact h
  ·
    by_cases h_2_3 : i.val - 0 < 24
    ·
      have h := List.all_eq_true.mp lChk_0_2 (i.val - 16) (List.mem_range.mpr (by omega))
      rw [show 16 + (i.val - 16) = i.val by omega] at h
      exact h
    ·
      have h := List.all_eq_true.mp lChk_0_3 (i.val - 24) (List.mem_range.mpr (by omega))
      rw [show 24 + (i.val - 24) = i.val by omega] at h
      exact h

theorem luOk_0 (i : Fin 110) (_hlo : 0 ≤ i.val) (_hhi : i.val < 32) (j : Fin 110) :
    dotSparse (lRows_0.getD (i.val - 0) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 4
        (intMod1009 (labelZ 19 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
        (tagModNat 19 (repSpec (rperm i)).i)
        (tagModNat 4 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_0 i.val = true := by
    by_cases h_0_3 : i.val - 0 < 16
    ·
      by_cases h_0_1 : i.val - 0 < 8
      ·
        have h := List.all_eq_true.mp luChk_0_0 (i.val - 0) (List.mem_range.mpr (by omega))
        rw [show 0 + (i.val - 0) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_0_1 (i.val - 8) (List.mem_range.mpr (by omega))
        rw [show 8 + (i.val - 8) = i.val by omega] at h
        exact h
    ·
      by_cases h_2_3 : i.val - 0 < 24
      ·
        have h := List.all_eq_true.mp luChk_0_2 (i.val - 16) (List.mem_range.mpr (by omega))
        rw [show 16 + (i.val - 16) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp luChk_0_3 (i.val - 24) (List.mem_range.mpr (by omega))
        rw [show 24 + (i.val - 24) = i.val by omega] at h
        exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 19 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 19 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_0.getD (i.val - 0) []) pivL uCols = true := by
    unfold checkLURowAt_0 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 110) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_0.getD (i.val - 0) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 117 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D

#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D.lOk_0
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D.luOk_0
