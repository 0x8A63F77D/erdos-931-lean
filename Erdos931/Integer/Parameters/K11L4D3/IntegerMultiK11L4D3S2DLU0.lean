module
public import Erdos931.Integer.Parameters.K11L4D3.IntegerMultiK11L4D3S2DBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK11L4D3.Sys2_D
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_0 : List (List (Nat × Nat)) := [
  [(0,1)],
  [(0,81),(1,1)],
  [(1,218),(2,1)],
  [(1,506),(2,766),(3,1)],
  [(1,436),(2,2),(3,436),(4,1)],
  [(1,654),(2,3),(3,735),(4,9),(5,1)],
  [(1,872),(2,4),(3,324),(4,40),(5,347),(6,1)],
  [(1,81),(2,5),(3,648),(4,125),(5,731),(6,517),(7,1)],
  [(1,3),(2,523),(3,5),(4,243),(8,1)],
  [(1,6),(2,37),(3,34),(4,639),(5,574),(6,243),(8,10),(9,1)],
  [(1,509),(2,280),(3,15),(4,169),(5,243),(8,4),(9,841),(10,1)],
  [(1,512),(2,803),(3,65),(4,105),(5,49),(6,515),(7,243),(8,20),(9,508),(10,33),(11,1)],
  [(0,1),(3,872),(4,181),(5,207),(6,835),(7,870),(8,554),(9,804),(10,169),(12,1)],
  [(0,8),(3,980),(4,20),(5,678),(6,505),(8,600),(9,30),(10,431),(11,414),(12,918),(13,1)],
  [(0,162),(1,2),(3,253),(8,268),(9,731),(10,639),(11,464),(12,910),(14,1)],
  [(0,81),(1,1),(3,893),(4,411),(5,298),(6,625),(7,858),(8,113),(9,943),(10,648),(11,666),(12,109),(13,59),(14,430),(15,1)],
  [(0,324),(1,4),(3,6),(4,869),(8,379),(9,453),(10,969),(11,69),(12,57),(13,73),(14,631),(15,435),(16,1)],
  [(0,1),(3,218),(4,295),(5,583),(6,506),(7,242),(8,10),(9,569),(10,434),(11,964),(12,740),(13,4),(14,44),(15,1006),(16,148),(17,1)],
  [(0,10),(3,842),(4,567),(5,870),(6,763),(7,505),(8,779),(9,248),(10,455),(11,125),(12,952),(13,58),(14,364),(15,96),(16,434),(17,1001),(18,1)],
  [(0,1),(3,858),(4,263),(5,253),(6,644),(7,498),(8,127),(9,586),(10,553),(11,673),(12,240),(13,194),(14,754),(15,438),(16,742),(17,769),(18,264),(19,1)],
  [(10,513),(11,15),(20,1)],
  [(0,64),(3,951),(4,8),(8,382),(9,949),(10,991),(11,691),(12,86),(13,712),(14,598),(15,497),(16,922),(20,791),(21,1)],
  [(0,139),(1,64),(3,96),(4,787),(8,10),(9,185),(10,39),(11,45),(12,912),(13,159),(14,6),(15,906),(16,16),(20,261),(21,724),(22,1)],
  [(0,324),(1,4),(3,6),(4,869),(8,379),(9,453),(10,758),(11,631),(12,57),(13,73),(14,631),(15,435),(16,1),(20,154),(21,181),(22,295),(23,1)],
  [(10,330),(11,775),(20,964),(21,60),(22,462),(23,260),(24,1)],
  [(0,4),(3,627),(4,505),(8,150),(9,753),(10,718),(11,152),(12,636),(13,549),(14,668),(15,977),(16,436),(20,558),(21,530),(22,915),(23,889),(24,401),(25,1)],
  [(0,4),(3,627),(4,505),(8,150),(9,753),(10,895),(11,895),(12,636),(13,549),(14,668),(15,977),(16,436),(20,584),(21,456),(22,705),(23,116),(24,147),(25,1006),(26,1)],
  [(10,495),(11,974),(20,726),(21,8),(22,968),(23,29),(24,676),(25,655),(26,83),(27,1)],
  [(0,486),(1,6),(3,777),(4,758),(5,869),(8,176),(9,317),(10,782),(11,987),(12,885),(13,889),(14,465),(15,961),(16,59),(17,261),(18,571),(19,178),(20,806),(22,318),(23,844),(24,42),(25,712),(26,540),(27,901),(28,1)],
  [(0,96),(3,561),(4,72),(5,8),(8,55),(9,10),(10,273),(11,322),(12,698),(13,350),(14,914),(15,140),(16,921),(17,500),(18,773),(19,658),(20,376),(21,101),(22,11),(23,561),(24,480),(25,729),(26,685),(27,42),(28,351),(29,1)],
  [(0,32),(3,245),(8,900),(9,979),(10,813),(11,134),(12,541),(14,922),(20,843),(21,331),(22,326),(23,516),(24,199),(25,482),(26,751),(27,100),(28,151),(29,997),(30,1)],
  [(0,486),(1,6),(3,777),(4,758),(5,869),(8,176),(9,317),(10,947),(11,50),(12,885),(13,889),(14,465),(15,961),(16,59),(17,261),(18,571),(19,178),(20,18),(21,170),(22,1004),(23,935),(24,7),(25,136),(26,74),(27,607),(28,79),(29,766),(30,971),(31,1)]
]
private def checkLURowAt_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 62) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 11 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 11 rs.i) (tagModNat 4 rs.j) colsList rs (lRows_0.getD (i - 0) []) pivL uCols

private def packedRow_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 62) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 11 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 11 rs.i) (tagModNat 4 rs.j) rs (lRows_0.getD (i - 0) []) packedColumns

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

theorem lOk_0 (i : Fin 62) (_hlo : 0 ≤ i.val) (_hhi : i.val < 32) :
    checkLRow i.val (lRows_0.getD (i.val - 0) []) = true := by
  change checkLRowAt_0 i.val = true
  by_cases h_0 : i.val - 0 < 8
  ·
    have h := List.all_eq_true.mp lChk_0_0 (i.val - 0) (List.mem_range.mpr (by omega))
    rw [show 0 + (i.val - 0) = i.val by omega] at h
    exact h
  ·
    by_cases h_1 : i.val - 0 < 16
    ·
      have h := List.all_eq_true.mp lChk_0_1 (i.val - 8) (List.mem_range.mpr (by omega))
      rw [show 8 + (i.val - 8) = i.val by omega] at h
      exact h
    ·
      by_cases h_2 : i.val - 0 < 24
      ·
        have h := List.all_eq_true.mp lChk_0_2 (i.val - 16) (List.mem_range.mpr (by omega))
        rw [show 16 + (i.val - 16) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp lChk_0_3 (i.val - 24) (List.mem_range.mpr (by omega))
        rw [show 24 + (i.val - 24) = i.val by omega] at h
        exact h

theorem luOk_0 (i : Fin 62) (_hlo : 0 ≤ i.val) (_hhi : i.val < 32) (j : Fin 62) :
    dotSparse (lRows_0.getD (i.val - 0) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 4
        (intMod1009 (labelZ 11 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
        (tagModNat 11 (repSpec (rperm i)).i)
        (tagModNat 4 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_0 i.val = true := by
    by_cases h_0 : i.val - 0 < 8
    ·
      have h := List.all_eq_true.mp luChk_0_0 (i.val - 0) (List.mem_range.mpr (by omega))
      rw [show 0 + (i.val - 0) = i.val by omega] at h
      exact h
    ·
      by_cases h_1 : i.val - 0 < 16
      ·
        have h := List.all_eq_true.mp luChk_0_1 (i.val - 8) (List.mem_range.mpr (by omega))
        rw [show 8 + (i.val - 8) = i.val by omega] at h
        exact h
      ·
        by_cases h_2 : i.val - 0 < 24
        ·
          have h := List.all_eq_true.mp luChk_0_2 (i.val - 16) (List.mem_range.mpr (by omega))
          rw [show 16 + (i.val - 16) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp luChk_0_3 (i.val - 24) (List.mem_range.mpr (by omega))
          rw [show 24 + (i.val - 24) = i.val by omega] at h
          exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 11 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 11 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_0.getD (i.val - 0) []) pivL uCols = true := by
    unfold checkLURowAt_0 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 62) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_0.getD (i.val - 0) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 66 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK11L4D3.Sys2_D

#print axioms Conjectures.Erdos.P931.IntegerMultiK11L4D3.Sys2_D.lOk_0
#print axioms Conjectures.Erdos.P931.IntegerMultiK11L4D3.Sys2_D.luOk_0
