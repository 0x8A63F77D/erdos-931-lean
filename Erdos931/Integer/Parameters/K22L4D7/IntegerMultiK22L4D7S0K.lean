module
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KLU0
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KLU1
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KLU2
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KLU3
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KLU4
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KLU5
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KLU6
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KLU7
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KLU8
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KLU9
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KLU10
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KLU11
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KLU12
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KLU13
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KLU14
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KKer0
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KKer1
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KKer2

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def lRowsCombined : List (List (Nat × Nat)) := (List.range 132).map fun i =>
  if i < 95 then
    if i < 66 then
      if i < 44 then
        if i < 32 then
          lRows_0.getD (i - 0) []
        else
          lRows_1.getD (i - 32) []
      else
        if i < 57 then
          lRows_2.getD (i - 44) []
        else
          lRows_3.getD (i - 57) []
    else
      if i < 81 then
        if i < 75 then
          lRows_4.getD (i - 66) []
        else
          lRows_5.getD (i - 75) []
      else
        if i < 88 then
          lRows_6.getD (i - 81) []
        else
          lRows_7.getD (i - 88) []
  else
    if i < 118 then
      if i < 107 then
        if i < 101 then
          lRows_8.getD (i - 95) []
        else
          lRows_9.getD (i - 101) []
      else
        if i < 112 then
          lRows_10.getD (i - 107) []
        else
          lRows_11.getD (i - 112) []
    else
      if i < 129 then
        if i < 123 then
          lRows_12.getD (i - 118) []
        else
          lRows_13.getD (i - 123) []
      else
        lRows_14.getD (i - 129) []

private theorem lRowsCombined_getD (i : Fin 132) :
    lRowsCombined.getD i.val [] =
      if i.val < 95 then
        if i.val < 66 then
          if i.val < 44 then
            if i.val < 32 then
              lRows_0.getD (i.val - 0) []
            else
              lRows_1.getD (i.val - 32) []
          else
            if i.val < 57 then
              lRows_2.getD (i.val - 44) []
            else
              lRows_3.getD (i.val - 57) []
        else
          if i.val < 81 then
            if i.val < 75 then
              lRows_4.getD (i.val - 66) []
            else
              lRows_5.getD (i.val - 75) []
          else
            if i.val < 88 then
              lRows_6.getD (i.val - 81) []
            else
              lRows_7.getD (i.val - 88) []
      else
        if i.val < 118 then
          if i.val < 107 then
            if i.val < 101 then
              lRows_8.getD (i.val - 95) []
            else
              lRows_9.getD (i.val - 101) []
          else
            if i.val < 112 then
              lRows_10.getD (i.val - 107) []
            else
              lRows_11.getD (i.val - 112) []
        else
          if i.val < 129 then
            if i.val < 123 then
              lRows_12.getD (i.val - 118) []
            else
              lRows_13.getD (i.val - 123) []
          else
            lRows_14.getD (i.val - 129) [] := by
  unfold lRowsCombined
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact i.isLt)]
  simp [List.getElem_map, List.getElem_range]

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 132) (Fin 141) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 4
      (intMod1009 (labelZ 22 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
      (tagModNat 22 (repSpec r).i) (tagModNat 4 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRowsCombined uCols
  · intro i
    rw [lRowsCombined_getD i]
    by_cases h_0_14 : i.val < 95
    · rw [ite_eq_left h_0_14]
      by_cases h_0_7 : i.val < 66
      · rw [ite_eq_left h_0_7]
        by_cases h_0_3 : i.val < 44
        · rw [ite_eq_left h_0_3]
          by_cases h_0_1 : i.val < 32
          · rw [ite_eq_left h_0_1]
            exact lOk_0 i (by omega) (by omega)
          · rw [ite_eq_right h_0_1]
            exact lOk_1 i (by omega) (by omega)
        · rw [ite_eq_right h_0_3]
          by_cases h_2_3 : i.val < 57
          · rw [ite_eq_left h_2_3]
            exact lOk_2 i (by omega) (by omega)
          · rw [ite_eq_right h_2_3]
            exact lOk_3 i (by omega) (by omega)
      · rw [ite_eq_right h_0_7]
        by_cases h_4_7 : i.val < 81
        · rw [ite_eq_left h_4_7]
          by_cases h_4_5 : i.val < 75
          · rw [ite_eq_left h_4_5]
            exact lOk_4 i (by omega) (by omega)
          · rw [ite_eq_right h_4_5]
            exact lOk_5 i (by omega) (by omega)
        · rw [ite_eq_right h_4_7]
          by_cases h_6_7 : i.val < 88
          · rw [ite_eq_left h_6_7]
            exact lOk_6 i (by omega) (by omega)
          · rw [ite_eq_right h_6_7]
            exact lOk_7 i (by omega) (by omega)
    · rw [ite_eq_right h_0_14]
      by_cases h_8_14 : i.val < 118
      · rw [ite_eq_left h_8_14]
        by_cases h_8_11 : i.val < 107
        · rw [ite_eq_left h_8_11]
          by_cases h_8_9 : i.val < 101
          · rw [ite_eq_left h_8_9]
            exact lOk_8 i (by omega) (by omega)
          · rw [ite_eq_right h_8_9]
            exact lOk_9 i (by omega) (by omega)
        · rw [ite_eq_right h_8_11]
          by_cases h_10_11 : i.val < 112
          · rw [ite_eq_left h_10_11]
            exact lOk_10 i (by omega) (by omega)
          · rw [ite_eq_right h_10_11]
            exact lOk_11 i (by omega) (by omega)
      · rw [ite_eq_right h_8_14]
        by_cases h_12_14 : i.val < 129
        · rw [ite_eq_left h_12_14]
          by_cases h_12_13 : i.val < 123
          · rw [ite_eq_left h_12_13]
            exact lOk_12 i (by omega) (by omega)
          · rw [ite_eq_right h_12_13]
            exact lOk_13 i (by omega) (by omega)
        · rw [ite_eq_right h_12_14]
          exact lOk_14 i (by omega) (by omega)
  · exact uCols_ok
  · intro i j
    rw [lRowsCombined_getD i, ← ZMod.natCast_mod]
    by_cases h_0_14 : i.val < 95
    · rw [ite_eq_left h_0_14]
      by_cases h_0_7 : i.val < 66
      · rw [ite_eq_left h_0_7]
        by_cases h_0_3 : i.val < 44
        · rw [ite_eq_left h_0_3]
          by_cases h_0_1 : i.val < 32
          · rw [ite_eq_left h_0_1]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_0 i (by omega) (by omega) j)
          · rw [ite_eq_right h_0_1]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_1 i (by omega) (by omega) j)
        · rw [ite_eq_right h_0_3]
          by_cases h_2_3 : i.val < 57
          · rw [ite_eq_left h_2_3]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_2 i (by omega) (by omega) j)
          · rw [ite_eq_right h_2_3]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_3 i (by omega) (by omega) j)
      · rw [ite_eq_right h_0_7]
        by_cases h_4_7 : i.val < 81
        · rw [ite_eq_left h_4_7]
          by_cases h_4_5 : i.val < 75
          · rw [ite_eq_left h_4_5]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_4 i (by omega) (by omega) j)
          · rw [ite_eq_right h_4_5]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_5 i (by omega) (by omega) j)
        · rw [ite_eq_right h_4_7]
          by_cases h_6_7 : i.val < 88
          · rw [ite_eq_left h_6_7]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_6 i (by omega) (by omega) j)
          · rw [ite_eq_right h_6_7]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_7 i (by omega) (by omega) j)
    · rw [ite_eq_right h_0_14]
      by_cases h_8_14 : i.val < 118
      · rw [ite_eq_left h_8_14]
        by_cases h_8_11 : i.val < 107
        · rw [ite_eq_left h_8_11]
          by_cases h_8_9 : i.val < 101
          · rw [ite_eq_left h_8_9]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_8 i (by omega) (by omega) j)
          · rw [ite_eq_right h_8_9]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_9 i (by omega) (by omega) j)
        · rw [ite_eq_right h_8_11]
          by_cases h_10_11 : i.val < 112
          · rw [ite_eq_left h_10_11]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_10 i (by omega) (by omega) j)
          · rw [ite_eq_right h_10_11]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_11 i (by omega) (by omega) j)
      · rw [ite_eq_right h_8_14]
        by_cases h_12_14 : i.val < 129
        · rw [ite_eq_left h_12_14]
          by_cases h_12_13 : i.val < 123
          · rw [ite_eq_left h_12_13]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_12 i (by omega) (by omega) j)
          · rw [ite_eq_right h_12_13]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_13 i (by omega) (by omega) j)
        · rw [ite_eq_right h_12_14]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_14 i (by omega) (by omega) j)

def system : MonomialSystem 22 4 7 1009 where
  n := 4
  N := 141
  R := 132
  free := 9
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
  W := 34
  hw := checkWeightLeN_sound 22 4 7 (34) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -12
  hi := 4
  exponent_bounds := checkExpBoundsN_sound 4 (-12) (4) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)


def poly4 : List Nat := [383, 0, 0, 0, 552, 0, 463, 0, 0, 0, 457, 0, 909, 0, 0, 0, 0]
def poly4Rev : List Nat := [0, 0, 0, 0, 909, 0, 457, 0, 0, 0, 463, 0, 552, 0, 0, 0, 383]
private theorem poly4_acc : topAccumN 4 7 colsList (-12) kernel4List topNat (List.replicate 17 0) = poly4 := by decide +kernel
theorem poly4_rev : poly4.reverse = poly4Rev := by decide +kernel
theorem value4_formula (a b : ZMod 1009) : system.value kernel4 a b = evalHomogFrom poly4 0 16 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel4List poly4 poly4_acc a b

def poly5 : List Nat := [0, 0, 503, 0, 6, 0, 120, 0, 312, 0, 243, 0, 235, 0, 985, 0, 484]
def poly5Rev : List Nat := [484, 0, 985, 0, 235, 0, 243, 0, 312, 0, 120, 0, 6, 0, 503, 0, 0]
private theorem poly5_acc : topAccumN 4 7 colsList (-12) kernel5List topNat (List.replicate 17 0) = poly5 := by decide +kernel
theorem poly5_rev : poly5.reverse = poly5Rev := by decide +kernel
theorem value5_formula (a b : ZMod 1009) : system.value kernel5 a b = evalHomogFrom poly5 0 16 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel5List poly5 poly5_acc a b

end
end Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.value4_formula
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.value5_formula
