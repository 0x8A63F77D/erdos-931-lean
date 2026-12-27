module
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S0MUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_6 : List (List (Nat × Nat)) := [
  [(6,453),(7,373),(8,638),(9,353),(18,666),(19,512),(62,572),(63,487),(64,884),(65,713),(66,281),(67,523),(68,442),(69,910),(70,560),(71,662),(72,20),(73,754),(74,750),(75,461),(76,110),(77,951),(78,419),(79,876),(80,83),(81,742),(82,192),(83,324),(84,691),(85,108),(86,742),(87,611),(88,235),(89,847),(95,313),(97,700),(99,169),(101,614),(103,594),(106,469),(107,325),(115,121),(116,406),(117,912),(118,111),(119,289),(120,19),(121,302),(122,624),(123,596),(124,556),(125,44),(126,736),(127,573),(128,103),(129,541),(130,482),(131,815),(132,146),(133,312),(134,77),(135,645),(136,15),(138,710),(139,393),(140,931),(141,77),(142,108),(143,583),(144,634),(145,836),(146,145),(147,124),(148,3),(149,68),(150,454),(151,668),(152,470),(153,959),(154,603),(155,166),(156,327),(157,593),(158,126),(159,246),(160,96),(161,506),(163,9),(164,410),(165,400),(166,121),(167,967),(168,830),(169,239),(170,1)]
]
private def checkLURowAt_6 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 171) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 18 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 18 rs.i) (tagModNat 3 rs.j) colsList rs (lRows_6.getD (i - 170) []) pivL uCols

private def packedRow_6 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 171) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 18 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 18 rs.i) (tagModNat 3 rs.j) rs (lRows_6.getD (i - 170) []) packedColumns

private theorem packedRow_sound_6 (i : Nat) (h : packedRow_6 i = true) :
    checkLURowAt_6 i = true := by
  unfold checkLURowAt_6
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

private def checkLRowAt_6 (i : Nat) : Bool :=
  checkLRow i (lRows_6.getD (i - 170) [])

private theorem lChk_6_0 :
    ((List.range 1).all fun off => checkLRowAt_6 (170 + off)) = true := by decide +kernel
private theorem luChk_6_0 :
    ((List.range 1).all fun off => checkLURowAt_6 (170 + off)) = true :=
  IntegerLUFast.chunk packedRow_sound_6 170 1 (by decide +kernel)

theorem lOk_6 (i : Fin 171) (_hlo : 170 ≤ i.val) (_hhi : i.val < 171) :
    checkLRow i.val (lRows_6.getD (i.val - 170) []) = true := by
  change checkLRowAt_6 i.val = true
  have h := List.all_eq_true.mp lChk_6_0 (i.val - 170) (List.mem_range.mpr (by omega))
  rw [show 170 + (i.val - 170) = i.val by omega] at h
  exact h

theorem luOk_6 (i : Fin 171) (_hlo : 170 ≤ i.val) (_hhi : i.val < 171) (j : Fin 171) :
    dotSparse (lRows_6.getD (i.val - 170) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 18 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 18 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
        (repSpec (rperm i)) (cols (pivot (Sum.inl j))) := by
  have hrow' : checkLURowAt_6 i.val = true := by
    have h := List.all_eq_true.mp luChk_6_0 (i.val - 170) (List.mem_range.mpr (by omega))
    rw [show 170 + (i.val - 170) = i.val by omega] at h
    exact h
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 18 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 18 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_6.getD (i.val - 170) []) pivL uCols = true := by
    unfold checkLURowAt_6 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 171) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_6.getD (i.val - 170) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 172 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M.lOk_6
#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M.luOk_6
