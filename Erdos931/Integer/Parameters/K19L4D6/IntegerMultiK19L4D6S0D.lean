module
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DLU0
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DLU1
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DLU2
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DLU3
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DLU4
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DLU5
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DLU6
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DLU7
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DLU8
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DKer0
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DKer1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def lRowsCombined : List (List (Nat × Nat)) := (List.range 110).map fun i =>
  if i < 81 then
    if i < 61 then
      if i < 49 then
        if i < 32 then
          lRows_0.getD (i - 0) []
        else
          lRows_1.getD (i - 32) []
      else
        lRows_2.getD (i - 49) []
    else
      if i < 72 then
        lRows_3.getD (i - 61) []
      else
        lRows_4.getD (i - 72) []
  else
    if i < 96 then
      if i < 88 then
        lRows_5.getD (i - 81) []
      else
        lRows_6.getD (i - 88) []
    else
      if i < 103 then
        lRows_7.getD (i - 96) []
      else
        lRows_8.getD (i - 103) []

private theorem lRowsCombined_getD (i : Fin 110) :
    lRowsCombined.getD i.val [] =
      if i.val < 81 then
        if i.val < 61 then
          if i.val < 49 then
            if i.val < 32 then
              lRows_0.getD (i.val - 0) []
            else
              lRows_1.getD (i.val - 32) []
          else
            lRows_2.getD (i.val - 49) []
        else
          if i.val < 72 then
            lRows_3.getD (i.val - 61) []
          else
            lRows_4.getD (i.val - 72) []
      else
        if i.val < 96 then
          if i.val < 88 then
            lRows_5.getD (i.val - 81) []
          else
            lRows_6.getD (i.val - 88) []
        else
          if i.val < 103 then
            lRows_7.getD (i.val - 96) []
          else
            lRows_8.getD (i.val - 103) [] := by
  unfold lRowsCombined
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact i.isLt)]
  simp [List.getElem_map, List.getElem_range]

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 110) (Fin 117) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 4
      (intMod1009 (labelZ 19 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
      (tagModNat 19 (repSpec r).i) (tagModNat 4 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRowsCombined uCols
  · intro i
    rw [lRowsCombined_getD i]
    by_cases h_0_8 : i.val < 81
    · rw [ite_eq_left h_0_8]
      by_cases h_0_4 : i.val < 61
      · rw [ite_eq_left h_0_4]
        by_cases h_0_2 : i.val < 49
        · rw [ite_eq_left h_0_2]
          by_cases h_0_1 : i.val < 32
          · rw [ite_eq_left h_0_1]
            exact lOk_0 i (by omega) (by omega)
          · rw [ite_eq_right h_0_1]
            exact lOk_1 i (by omega) (by omega)
        · rw [ite_eq_right h_0_2]
          exact lOk_2 i (by omega) (by omega)
      · rw [ite_eq_right h_0_4]
        by_cases h_3_4 : i.val < 72
        · rw [ite_eq_left h_3_4]
          exact lOk_3 i (by omega) (by omega)
        · rw [ite_eq_right h_3_4]
          exact lOk_4 i (by omega) (by omega)
    · rw [ite_eq_right h_0_8]
      by_cases h_5_8 : i.val < 96
      · rw [ite_eq_left h_5_8]
        by_cases h_5_6 : i.val < 88
        · rw [ite_eq_left h_5_6]
          exact lOk_5 i (by omega) (by omega)
        · rw [ite_eq_right h_5_6]
          exact lOk_6 i (by omega) (by omega)
      · rw [ite_eq_right h_5_8]
        by_cases h_7_8 : i.val < 103
        · rw [ite_eq_left h_7_8]
          exact lOk_7 i (by omega) (by omega)
        · rw [ite_eq_right h_7_8]
          exact lOk_8 i (by omega) (by omega)
  · exact uCols_ok
  · intro i j
    rw [lRowsCombined_getD i, ← ZMod.natCast_mod]
    by_cases h_0_8 : i.val < 81
    · rw [ite_eq_left h_0_8]
      by_cases h_0_4 : i.val < 61
      · rw [ite_eq_left h_0_4]
        by_cases h_0_2 : i.val < 49
        · rw [ite_eq_left h_0_2]
          by_cases h_0_1 : i.val < 32
          · rw [ite_eq_left h_0_1]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_0 i (by omega) (by omega) j)
          · rw [ite_eq_right h_0_1]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_1 i (by omega) (by omega) j)
        · rw [ite_eq_right h_0_2]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_2 i (by omega) (by omega) j)
      · rw [ite_eq_right h_0_4]
        by_cases h_3_4 : i.val < 72
        · rw [ite_eq_left h_3_4]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_3 i (by omega) (by omega) j)
        · rw [ite_eq_right h_3_4]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_4 i (by omega) (by omega) j)
    · rw [ite_eq_right h_0_8]
      by_cases h_5_8 : i.val < 96
      · rw [ite_eq_left h_5_8]
        by_cases h_5_6 : i.val < 88
        · rw [ite_eq_left h_5_6]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_5 i (by omega) (by omega) j)
        · rw [ite_eq_right h_5_6]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_6 i (by omega) (by omega) j)
      · rw [ite_eq_right h_5_8]
        by_cases h_7_8 : i.val < 103
        · rw [ite_eq_left h_7_8]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_7 i (by omega) (by omega) j)
        · rw [ite_eq_right h_7_8]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_8 i (by omega) (by omega) j)

def system : MonomialSystem 19 4 6 1009 where
  n := 4
  N := 117
  R := 110
  free := 7
  A := 1
  B := 1
  hn := by decide
  hA := by decide
  hB := by decide
  cols := cols
  U := rowMatrix
  comb := comb
  cover := exactCover_ok
  pivot := pivot
  pivot_nonzero := pivot_nonzero_ok
  W := 29
  hw := checkWeightLeN_sound 19 4 6 (29) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -12
  hi := 4
  exponent_bounds := checkExpBoundsN_sound 4 (-12) (4) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)


def poly3 : List Nat := [287, 0, 0, 0, 933, 0, 727, 0, 0, 0, 929, 0, 550, 0, 0, 0, 0]
def poly3Rev : List Nat := [0, 0, 0, 0, 550, 0, 929, 0, 0, 0, 727, 0, 933, 0, 0, 0, 287]
private theorem poly3_acc : topAccumN 4 6 colsList (-12) kernel3List topNat (List.replicate 17 0) = poly3 := by decide +kernel
theorem poly3_rev : poly3.reverse = poly3Rev := by decide +kernel
theorem value3_formula (a b : ZMod 1009) : system.value kernel3 a b = evalHomogFrom poly3 0 16 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel3List poly3 poly3_acc a b

def poly4 : List Nat := [0, 0, 11, 0, 315, 0, 202, 0, 794, 0, 529, 0, 718, 0, 562, 0, 709]
def poly4Rev : List Nat := [709, 0, 562, 0, 718, 0, 529, 0, 794, 0, 202, 0, 315, 0, 11, 0, 0]
private theorem poly4_acc : topAccumN 4 6 colsList (-12) kernel4List topNat (List.replicate 17 0) = poly4 := by decide +kernel
theorem poly4_rev : poly4.reverse = poly4Rev := by decide +kernel
theorem value4_formula (a b : ZMod 1009) : system.value kernel4 a b = evalHomogFrom poly4 0 16 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel4List poly4 poly4_acc a b

end
end Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D

#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D.value3_formula
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D.value4_formula
