module
public import Erdos931.Integer.Parameters.K24L3D9.IntegerMultiK24L3D9S1PUCols

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys1_P
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def lRows_1 : List (List (Nat × Nat)) := [
  [(26,610),(27,676),(28,618),(29,517),(30,84),(31,872),(32,1)],
  [(26,407),(27,761),(28,274),(29,224),(30,376),(31,212),(32,2),(33,1)],
  [(26,811),(27,694),(28,546),(29,268),(30,722),(31,3),(32,758),(33,568),(34,1)],
  [(26,206),(27,100),(28,890),(29,992),(30,110),(31,756),(32,619),(33,433),(34,680),(35,1)],
  [(26,606),(27,321),(28,448),(29,673),(30,40),(31,707),(32,645),(33,951),(34,964),(35,637),(36,1)],
  [(26,202),(27,665),(28,240),(29,793),(30,461),(31,278),(32,838),(33,720),(34,336),(35,818),(36,777),(37,1)],
  [(13,1),(38,1)],
  [(13,1),(38,507),(39,1)],
  [(13,1),(38,509),(39,206),(40,1)],
  [(13,1),(38,504),(39,202),(40,72),(41,1)],
  [(13,1),(38,537),(39,273),(40,975),(41,765),(42,1)],
  [(13,1),(38,7),(39,213),(40,6),(41,42),(42,825),(43,1)],
  [(13,1),(38,10),(39,24),(40,598),(41,330),(42,779),(43,74),(44,1)],
  [(13,1),(38,518),(39,45),(40,131),(41,476),(42,326),(43,784),(44,437),(45,1)],
  [(13,1),(38,522),(39,77),(40,642),(41,969),(42,318),(43,468),(44,397),(45,706),(46,1)],
  [(13,1),(38,22),(39,325),(40,286),(41,897),(42,831),(43,393),(44,885),(45,207),(46,920),(47,1)],
  [(13,1),(38,27),(39,389),(40,546),(41,92),(42,802),(43,551),(44,557),(45,898),(46,157),(47,58),(48,1)],
  [(1,259),(2,210),(3,330),(4,604),(5,286),(6,60),(7,142),(8,369),(9,435),(10,160),(11,911),(12,790),(15,942),(16,785),(17,870),(18,123),(19,908),(20,270),(21,33),(22,549),(23,738),(24,824),(25,435),(26,600),(27,830),(28,710),(29,185),(30,450),(31,726),(32,119),(33,579),(34,769),(35,974),(36,134),(37,784),(38,448),(39,254),(40,315),(41,949),(42,673),(43,109),(44,899),(46,567),(47,953),(48,686),(49,1)],
  [(1,639),(2,540),(3,195),(4,338),(5,212),(6,882),(7,696),(8,560),(9,770),(10,377),(11,882),(12,513),(15,706),(16,754),(17,864),(18,64),(19,555),(20,587),(21,292),(22,435),(23,318),(24,143),(25,911),(26,4),(27,341),(28,663),(29,968),(30,65),(31,105),(32,996),(33,429),(34,762),(35,647),(36,197),(37,410),(38,75),(39,520),(40,338),(41,309),(42,984),(43,119),(44,305),(45,450),(46,422),(47,139),(48,530),(49,74),(50,1)],
  [(0,631),(1,197),(2,402),(6,915),(7,70),(8,648),(9,188),(10,993),(11,317),(12,958),(13,96),(14,360),(15,631),(23,925),(24,878),(25,802),(26,400),(27,92),(28,339),(29,1007),(30,769),(31,803),(32,166),(33,348),(34,270),(35,214),(36,1003),(37,56),(51,1)],
  [(0,253),(1,394),(2,804),(6,211),(7,766),(8,864),(9,587),(10,315),(11,759),(12,941),(13,192),(14,720),(15,253),(23,897),(24,498),(25,733),(26,800),(27,184),(28,678),(29,1005),(30,529),(31,597),(32,332),(33,696),(34,540),(35,428),(36,997),(37,411),(51,561),(52,1)],
  [(6,158),(7,241),(8,420),(9,645),(10,491),(11,613),(12,854),(23,995),(24,527),(25,43),(37,804),(53,1)],
  [(14,1),(54,1)],
  [(14,1),(54,251),(55,1)],
  [(14,1),(54,231),(55,268),(56,1)],
  [(14,1),(54,690),(55,859),(56,610),(57,1)],
  [(14,1),(54,532),(55,509),(56,632),(57,556),(58,1)],
  [(14,1),(54,372),(55,34),(56,257),(57,539),(58,683),(59,1)],
  [(14,1),(54,562),(55,481),(56,832),(57,730),(58,132),(59,506),(60,1)],
  [(14,1),(54,345),(55,949),(56,16),(57,971),(58,689),(59,410),(60,338),(61,1)],
  [(14,1),(54,809),(55,220),(56,583),(57,694),(58,363),(59,816),(60,368),(61,880),(62,1)],
  [(14,1),(54,560),(55,694),(56,781),(57,612),(58,254),(59,379),(60,200),(61,191),(62,357),(63,1)]
]
private def checkLURowAt_1 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 228) ⟨0,0,0,0,0,0,0⟩
  checkLUSparseRowAux (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 24 rs.i) (tagModNat 3 rs.j) colsList rs (lRows_1.getD (i - 32) []) pivL uCols

private def packedRow_1 (i : Nat) : Bool :=
  let rs := repSpecsList.getD (rpermL.getD i 228) ⟨0,0,0,0,0,0,0⟩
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

theorem lOk_1 (i : Fin 228) (_hlo : 32 ≤ i.val) (_hhi : i.val < 64) :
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

theorem luOk_1 (i : Fin 228) (_hlo : 32 ≤ i.val) (_hhi : i.val < 64) (j : Fin 228) :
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
    have hri : repSpecsList.getD (rpermL.getD i.val 228) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) := rfl
    simpa only [hri] using hrow'
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows_1.getD (i.val - 32) []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [hds]
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 229 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]; rfl

end
end Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys1_P

#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys1_P.lOk_1
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys1_P.luOk_1
