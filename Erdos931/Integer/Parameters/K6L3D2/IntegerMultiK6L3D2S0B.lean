module
public import Erdos931.Integer.Parameters.K6L3D2.IntegerMultiK6L3D2S0BLU0
public import Erdos931.Integer.Parameters.K6L3D2.IntegerMultiK6L3D2S0BLU1
public import Erdos931.Integer.Parameters.K6L3D2.IntegerMultiK6L3D2S0BLU2
public import Erdos931.Integer.Parameters.K6L3D2.IntegerMultiK6L3D2S0BLU3
public import Erdos931.Integer.Parameters.K6L3D2.IntegerMultiK6L3D2S0BLU4
public import Erdos931.Integer.Parameters.K6L3D2.IntegerMultiK6L3D2S0BLU5
public import Erdos931.Integer.Parameters.K6L3D2.IntegerMultiK6L3D2S0BKer0
public import Erdos931.Integer.Parameters.K6L3D2.IntegerMultiK6L3D2S0BKer1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def lRowsCombined : List (List (Nat × Nat)) := (List.range 132).map fun i =>
  if i < 96 then
    if i < 64 then
      if i < 32 then
        lRows_0.getD (i - 0) []
      else
        lRows_1.getD (i - 32) []
    else
      lRows_2.getD (i - 64) []
  else
    if i < 130 then
      if i < 116 then
        lRows_3.getD (i - 96) []
      else
        lRows_4.getD (i - 116) []
    else
      lRows_5.getD (i - 130) []

private theorem lRowsCombined_getD (i : Fin 132) :
    lRowsCombined.getD i.val [] =
      if i.val < 96 then
        if i.val < 64 then
          if i.val < 32 then
            lRows_0.getD (i.val - 0) []
          else
            lRows_1.getD (i.val - 32) []
        else
          lRows_2.getD (i.val - 64) []
      else
        if i.val < 130 then
          if i.val < 116 then
            lRows_3.getD (i.val - 96) []
          else
            lRows_4.getD (i.val - 116) []
        else
          lRows_5.getD (i.val - 130) [] := by
  unfold lRowsCombined
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact i.isLt)]
  simp [List.getElem_map, List.getElem_range]

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 132) (Fin 139) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 8
      (intMod1009 (labelZ 6 (repSpec r).i)) (intMod1009 (labelZ 3 (repSpec r).j))
      (tagModNat 6 (repSpec r).i) (tagModNat 3 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRowsCombined uCols
  · intro i
    rw [lRowsCombined_getD i]
    by_cases h_0_5 : i.val < 96
    · rw [ite_eq_left h_0_5]
      by_cases h_0_2 : i.val < 64
      · rw [ite_eq_left h_0_2]
        by_cases h_0_1 : i.val < 32
        · rw [ite_eq_left h_0_1]
          exact lOk_0 i (by omega) (by omega)
        · rw [ite_eq_right h_0_1]
          exact lOk_1 i (by omega) (by omega)
      · rw [ite_eq_right h_0_2]
        exact lOk_2 i (by omega) (by omega)
    · rw [ite_eq_right h_0_5]
      by_cases h_3_5 : i.val < 130
      · rw [ite_eq_left h_3_5]
        by_cases h_3_4 : i.val < 116
        · rw [ite_eq_left h_3_4]
          exact lOk_3 i (by omega) (by omega)
        · rw [ite_eq_right h_3_4]
          exact lOk_4 i (by omega) (by omega)
      · rw [ite_eq_right h_3_5]
        exact lOk_5 i (by omega) (by omega)
  · exact uCols_ok
  · intro i j
    rw [lRowsCombined_getD i, ← ZMod.natCast_mod]
    by_cases h_0_5 : i.val < 96
    · rw [ite_eq_left h_0_5]
      by_cases h_0_2 : i.val < 64
      · rw [ite_eq_left h_0_2]
        by_cases h_0_1 : i.val < 32
        · rw [ite_eq_left h_0_1]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_0 i (by omega) (by omega) j)
        · rw [ite_eq_right h_0_1]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_1 i (by omega) (by omega) j)
      · rw [ite_eq_right h_0_2]
        exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_2 i (by omega) (by omega) j)
    · rw [ite_eq_right h_0_5]
      by_cases h_3_5 : i.val < 130
      · rw [ite_eq_left h_3_5]
        by_cases h_3_4 : i.val < 116
        · rw [ite_eq_left h_3_4]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_3 i (by omega) (by omega) j)
        · rw [ite_eq_right h_3_4]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_4 i (by omega) (by omega) j)
      · rw [ite_eq_right h_3_5]
        exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_5 i (by omega) (by omega) j)

def system : MonomialSystem 6 3 2 1009 where
  n := 8
  N := 139
  R := 132
  free := 7
  A := 2
  B := 2
  hn := by decide
  hA := by decide
  hB := by decide
  cols := cols
  U := rowMatrix
  comb := comb
  cover := exactCover_ok
  pivot := pivot
  pivot_nonzero := pivot_nonzero_ok
  W := 16
  hw := checkWeightLeN_sound 6 3 2 (16) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -16
  hi := 8
  exponent_bounds := checkExpBoundsN_sound 3 (-16) (8) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)


def poly1 : List Nat := [0, 0, 322, 0, 702, 0, 997, 0, 244, 0, 959, 0, 306, 0, 428, 0, 933, 0, 50, 0, 304, 0, 237, 0, 314]
def poly1Rev : List Nat := [314, 0, 237, 0, 304, 0, 50, 0, 933, 0, 428, 0, 306, 0, 959, 0, 244, 0, 997, 0, 702, 0, 322, 0, 0]
private theorem poly1_acc : topAccumN 3 2 colsList (-16) kernel1List topNat (List.replicate 25 0) = poly1 := by decide +kernel
theorem poly1_rev : poly1.reverse = poly1Rev := by decide +kernel
theorem value1_formula (a b : ZMod 1009) : system.value kernel1 a b = evalHomogFrom poly1 0 24 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel1List poly1 poly1_acc a b

def poly2 : List Nat := [256, 0, 564, 0, 610, 0, 809, 0, 432, 0, 538, 0, 811, 0, 238, 0, 476, 0, 832, 0, 101, 0, 856, 0, 998]
def poly2Rev : List Nat := [998, 0, 856, 0, 101, 0, 832, 0, 476, 0, 238, 0, 811, 0, 538, 0, 432, 0, 809, 0, 610, 0, 564, 0, 256]
private theorem poly2_acc : topAccumN 3 2 colsList (-16) kernel2List topNat (List.replicate 25 0) = poly2 := by decide +kernel
theorem poly2_rev : poly2.reverse = poly2Rev := by decide +kernel
theorem value2_formula (a b : ZMod 1009) : system.value kernel2 a b = evalHomogFrom poly2 0 24 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel2List poly2 poly2_acc a b

def poly0 : List Nat := [0, 0, 370, 0, 107, 0, 861, 0, 200, 0, 525, 0, 45, 0, 639, 0, 863, 0, 679, 0, 123, 0, 750, 0, 845]
def poly0Rev : List Nat := [845, 0, 750, 0, 123, 0, 679, 0, 863, 0, 639, 0, 45, 0, 525, 0, 200, 0, 861, 0, 107, 0, 370, 0, 0]
private theorem poly0_acc : topAccumN 3 2 colsList (-16) kernel0List topNat (List.replicate 25 0) = poly0 := by decide +kernel
theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 24 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b

end
end Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B

#print axioms Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B.value1_formula
#print axioms Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B.value2_formula
#print axioms Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B.value0_formula
