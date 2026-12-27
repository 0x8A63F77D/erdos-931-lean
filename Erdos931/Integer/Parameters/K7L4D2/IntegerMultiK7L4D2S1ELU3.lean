module
public import Erdos931.Integer.Parameters.K7L4D2.IntegerMultiK7L4D2S1EBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_3 : List (List (Nat × Nat)) := [
  [(0,968),(1,417),(2,121),(3,935),(9,284),(10,617),(11,23),(15,103),(16,484),(17,417),(18,287),(21,889),(22,739),(23,964),(24,753),(28,411),(30,327),(33,448),(34,768),(60,199),(61,322),(62,649),(63,99),(64,30),(65,727),(66,279),(67,151),(68,60),(69,388),(70,45),(71,984),(72,194),(73,875),(74,447),(75,436),(76,81),(77,248),(78,912),(79,171),(80,38),(81,644),(82,1001),(87,610),(88,196),(89,696),(90,995),(91,32),(92,528),(93,355),(94,889),(95,576),(96,1)],
  [(0,968),(1,376),(2,121),(3,47),(9,471),(10,644),(11,802),(15,271),(16,441),(17,480),(18,520),(21,938),(22,227),(23,604),(24,318),(28,337),(30,84),(33,958),(34,272),(60,7),(61,204),(62,900),(63,532),(64,681),(65,970),(66,565),(67,129),(68,353),(69,168),(70,517),(71,946),(72,248),(73,998),(74,865),(75,549),(76,925),(77,41),(79,521),(80,588),(81,672),(82,840),(87,242),(88,827),(89,619),(90,531),(91,11),(92,961),(93,313),(94,569),(95,283),(96,434),(97,1)]
]
private def checkLURowAt_3 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 98) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 7 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 7 rs.i) (tagModNat 4 rs.j) colsList rs (lRows_3.getD (i - 96) []) pivL uCols

private def packedRow_3 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 98) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 7 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 7 rs.i) (tagModNat 4 rs.j) rs (lRows_3.getD (i - 96) []) packedColumns

private theorem packedRow_sound_3 (i : Nat) (h : packedRow_3 i = true) :
    checkLURowAt_3 i = true := by
  unfold checkLURowAt_3
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

private def checkLRowAt_3 (i : Nat) : Bool :=
  checkLRow i (lRows_3.getD (i - 96) [])

private theorem lChk_3_0 :
    ((List.range 2).all fun off => checkLRowAt_3 (96 + off)) = true := by decide +kernel
private theorem luChk_3_0 :
    ((List.range 2).all fun off => checkLURowAt_3 (96 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_3 96 2 (by decide +kernel)

theorem lOk_3 (i : Fin 98) (_hlo : 96 ≤ i.val) (_hhi : i.val < 98) :
    checkLRow i.val (lRows_3.getD (i.val - 96) []) = true := by
  change checkLRowAt_3 i.val = true
  have h := List.all_eq_true.mp lChk_3_0 (i.val - 96) (List.mem_range.mpr (by omega))
  rw [show 96 + (i.val - 96) = i.val by omega] at h
  exact h

theorem luOk_3 (i : Fin 98) (_hlo : 96 ≤ i.val) (_hhi : i.val < 98) (j : Fin 98) :
    dotSparse (lRows_3.getD (i.val - 96) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 7 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
        (tagModNat 7 (repSpec (rperm i)).i)
        (tagModNat 4 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_3 i.val = true := by
    have h := List.all_eq_true.mp luChk_3_0 (i.val - 96) (List.mem_range.mpr (by omega))
    rw [show 96 + (i.val - 96) = i.val by omega] at h
    exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 7 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 7 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_3.getD (i.val - 96) []) pivL uCols = true := by
    unfold checkLURowAt_3 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 98) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_3.getD (i.val - 96) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 108 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E

#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E.lOk_3
#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E.luOk_3
