module
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_0 : List (List (Nat × Nat)) := [
  [(0,1)],
  [(0,243),(1,1)],
  [(0,505),(1,542),(2,1)],
  [(0,1),(3,1)],
  [(0,243),(1,1),(3,243),(4,1)],
  [(0,1),(3,28),(5,1)],
  [(0,243),(1,1),(3,750),(4,28),(5,243),(6,1)],
  [(0,1),(3,3),(5,1001),(7,1)],
  [(0,243),(1,1),(3,729),(4,3),(5,74),(6,1001),(7,243),(8,1)],
  [(0,1),(3,10),(5,889),(7,818),(9,1)],
  [(0,1),(3,15),(5,729),(7,220),(9,115),(10,1)],
  [(0,1),(3,6),(5,969),(7,408),(9,833),(10,561),(11,1)],
  [(0,1),(3,55),(5,76),(7,878),(9,353),(10,440),(11,645),(12,1)],
  [(0,1),(3,21),(5,449),(7,625),(9,341),(10,640),(11,49),(12,352),(13,1)],
  [(0,1),(3,45),(5,387),(7,381),(9,548),(10,86),(11,364),(12,514),(13,684),(14,1)],
  [(0,1),(3,36),(5,338),(7,740),(9,307),(10,149),(11,479),(12,725),(13,298),(14,469),(15,1)],
  [(0,243),(1,1),(3,412),(4,10),(5,101),(6,889),(7,1),(8,818),(9,243),(16,1)],
  [(0,243),(1,1),(3,618),(4,15),(5,572),(6,729),(7,992),(8,220),(9,702),(10,243),(16,705),(17,1)],
  [(0,243),(1,1),(3,449),(4,6),(5,370),(6,969),(7,262),(8,408),(9,619),(10,108),(11,243),(16,986),(17,525),(18,1)],
  [(0,243),(1,1),(3,58),(4,21),(5,135),(6,449),(7,525),(8,625),(9,125),(10,134),(11,808),(12,780),(13,243),(16,881),(17,375),(18,981),(19,1)],
  [(0,243),(1,1),(3,676),(4,36),(5,405),(6,338),(7,218),(8,740),(9,944),(10,892),(11,362),(12,609),(13,775),(14,959),(15,243),(16,932),(17,71),(18,463),(19,859),(20,1)],
  [(0,243),(1,1),(3,845),(4,45),(5,204),(6,387),(7,764),(8,381),(9,985),(10,718),(11,669),(12,795),(13,736),(14,243),(16,30),(17,345),(18,164),(19,742),(20,288),(21,1)],
  [(0,243),(1,1),(3,248),(4,55),(5,306),(6,76),(7,455),(8,878),(9,14),(10,975),(11,340),(12,243),(16,57),(17,878),(18,645),(19,650),(20,155),(21,882),(22,1)],
  [(0,869),(1,852),(2,81),(16,990),(17,505),(18,801),(19,832),(21,283),(22,83),(23,1)],
  [(0,787),(1,515),(2,287),(16,163),(17,394),(18,331),(19,543),(20,351),(21,33),(22,832),(23,144),(24,1)],
  [(16,622),(17,674),(18,348),(19,767),(20,287),(21,847),(22,55),(23,345),(24,967),(25,1)],
  [(0,505),(1,542),(2,1),(16,429),(17,387),(18,107),(19,894),(20,845),(21,709),(22,258),(23,494),(24,911),(25,389),(26,1)],
  [(0,8),(1,600),(2,16),(16,206),(17,207),(18,550),(19,267),(20,300),(21,933),(22,203),(23,799),(24,686),(25,285),(26,366),(27,1)],
  [(0,869),(1,852),(2,81),(16,547),(17,437),(18,491),(19,342),(20,59),(21,722),(22,576),(23,411),(24,120),(25,684),(26,578),(27,822),(28,1)],
  [(16,68),(17,901),(18,576),(19,943),(20,382),(21,94),(22,436),(23,78),(24,723),(25,756),(26,234),(27,346),(28,843),(29,1)],
  [(0,869),(1,852),(2,81),(3,169),(4,67),(5,555),(6,226),(7,393),(8,520),(9,424),(10,162),(11,869),(16,169),(17,276),(18,873),(19,462),(20,466),(21,809),(22,616),(23,856),(24,320),(25,140),(26,886),(27,592),(28,24),(29,913),(30,1)],
  [(3,764),(4,482),(5,230),(6,330),(7,730),(8,170),(9,981),(10,649),(11,2),(12,219),(13,781),(14,799),(15,992),(16,867),(18,817),(19,540),(20,636),(21,883),(22,571),(25,935),(26,120),(27,489),(28,852),(29,76),(30,726),(31,1)]
]
private def checkLURowAt_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) colsList rs (lRows_0.getD (i - 0) []) pivL uCols

private def packedRow_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 132) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) rs (lRows_0.getD (i - 0) []) packedColumns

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

theorem lOk_0 (i : Fin 132) (_hlo : 0 ≤ i.val) (_hhi : i.val < 32) :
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

theorem luOk_0 (i : Fin 132) (_hlo : 0 ≤ i.val) (_hhi : i.val < 32) (j : Fin 132) :
    dotSparse (lRows_0.getD (i.val - 0) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 4
        (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
        (tagModNat 22 (repSpec (rperm i)).i)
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
      (intMod1009 (labelZ 22 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 22 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_0.getD (i.val - 0) []) pivL uCols = true := by
    unfold checkLURowAt_0 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 132) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_0.getD (i.val - 0) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 141 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.lOk_0
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.luOk_0
