module
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_0 : List (List (Nat × Nat)) := [
  [(0,1)],
  [(0,1),(1,1)],
  [(0,1),(1,3),(2,1)],
  [(0,1),(1,6),(2,5),(3,1)],
  [(0,1),(1,10),(2,15),(3,7),(4,1)],
  [(0,1),(1,55),(2,495),(3,707),(4,985),(5,1)],
  [(0,1),(1,15),(2,35),(3,28),(4,9),(5,113),(6,1)],
  [(0,1),(1,21),(2,70),(3,84),(4,45),(5,898),(6,333),(7,1)],
  [(0,1),(1,28),(2,126),(3,210),(4,165),(5,403),(6,933),(7,40),(8,1)],
  [(0,1),(1,36),(2,210),(3,462),(4,495),(5,715),(6,992),(7,496),(8,459),(9,1)],
  [(0,1),(1,45),(2,330),(3,924),(4,278),(5,888),(6,472),(7,668),(8,605),(9,761),(10,1)],
  [(0,1),(1,66),(2,715),(3,985),(4,381),(5,970),(6,151),(7,16),(8,435),(9,285),(10,613),(11,1)],
  [(9,547),(10,57),(11,514),(12,1)],
  [(9,239),(10,462),(11,917),(12,660),(13,1)],
  [(9,940),(10,398),(11,656),(12,729),(13,259),(14,1)],
  [(9,632),(10,218),(11,782),(12,839),(13,16),(14,799),(15,1)],
  [(9,101),(10,144),(11,1004),(12,71),(13,655),(14,712),(15,738),(16,1)],
  [(9,494),(10,737),(11,138),(12,389),(13,655),(14,788),(15,915),(16,49),(17,1)],
  [(9,409),(10,523),(11,177),(12,991),(13,629),(14,817),(15,334),(16,583),(17,813),(18,1)],
  [(9,717),(10,41),(11,880),(12,140),(13,458),(14,186),(15,861),(16,675),(17,963),(18,183),(19,1)],
  [(9,16),(10,69),(11,146),(12,343),(13,321),(14,354),(15,471),(17,842),(18,718),(19,334),(20,1)],
  [(9,855),(10,258),(11,690),(12,851),(13,776),(14,670),(15,177),(16,368),(17,111),(18,604),(19,802),(20,369),(21,1)],
  [(9,324),(11,322),(12,614),(13,477),(14,623),(15,654),(16,340),(17,36),(18,849),(19,910),(20,372),(21,844),(22,1)],
  [(9,802),(10,61),(11,71),(12,273),(13,752),(14,338),(15,347),(16,928),(17,340),(18,194),(19,13),(20,416),(21,984),(22,741),(23,1)],
  [(1,758),(2,968),(3,925),(4,9),(5,239),(6,314),(7,895),(8,483),(9,291),(10,631),(11,190),(12,39),(13,243),(14,345),(15,611),(16,807),(17,769),(18,829),(19,30),(20,731),(21,630),(22,17),(23,220),(24,1)],
  [(1,258),(2,588),(3,238),(4,433),(5,72),(6,878),(7,460),(8,622),(9,926),(10,342),(11,91),(12,44),(13,213),(15,188),(16,547),(17,72),(18,816),(19,557),(20,295),(21,263),(22,473),(23,785),(24,330),(25,1)],
  [(1,254),(2,802),(3,985),(4,946),(5,124),(6,763),(7,982),(8,560),(9,41),(10,260),(11,919),(12,769),(13,514),(14,300),(15,771),(16,686),(17,953),(18,800),(19,912),(20,618),(21,116),(22,408),(23,350),(24,551),(25,136),(26,1)],
  [(1,759),(2,890),(3,838),(4,850),(5,167),(6,882),(7,577),(8,853),(9,1001),(10,147),(12,104),(13,533),(14,572),(15,985),(16,336),(17,920),(18,983),(19,702),(20,967),(21,125),(22,176),(23,915),(24,642),(25,755),(27,1)],
  [(0,1),(1,1),(9,231),(10,992),(11,500),(12,518),(13,922),(14,401),(15,75),(16,150),(17,469),(18,131),(19,916),(20,472),(21,737),(22,472),(23,631),(24,66),(25,243),(26,141),(27,497),(28,1)],
  [(29,1)],
  [(29,334),(30,1)],
  [(0,1),(1,6),(2,5),(3,1),(29,341),(30,977),(31,1)]
]
private def checkLURowAt_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 108) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 24 rs.i) (tagModNat 3 rs.j) colsList rs (lRows_0.getD (i - 0) []) pivL uCols

private def packedRow_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 108) ⟨0,0,0,0,0,0,0⟩
  IntegerLUFast.checkRow (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 24 rs.i) (tagModNat 3 rs.j) rs (lRows_0.getD (i - 0) []) packedColumns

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

theorem lOk_0 (i : Fin 108) (_hlo : 0 ≤ i.val) (_hhi : i.val < 32) :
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

theorem luOk_0 (i : Fin 108) (_hlo : 0 ≤ i.val) (_hhi : i.val < 32) (j : Fin 108) :
    dotSparse (lRows_0.getD (i.val - 0) []) (uCols.getD j.val []) % 1009 =
      scaledEntrySpecNat 5
        (intMod1009 (labelZ 24 (repSpec (rperm i)).i))
        (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
        (tagModNat 24 (repSpec (rperm i)).i)
        (tagModNat 3 (repSpec (rperm i)).j)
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
      (intMod1009 (labelZ 24 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 24 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows_0.getD (i.val - 0) []) pivL uCols = true := by
    unfold checkLURowAt_0 at hrow'
    have hri : repSpecsList.getD (rpermL.getD i.val 108) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_0.getD (i.val - 0) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 120 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J.lOk_0
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J.luOk_0
