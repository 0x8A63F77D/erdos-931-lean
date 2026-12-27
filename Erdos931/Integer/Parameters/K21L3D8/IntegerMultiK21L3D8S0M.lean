module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU0
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU1
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU2
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU3
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU4
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU5
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU6
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU7
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU8
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU9
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU10
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU11
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU12
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU13
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MLU14
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MKer0
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MKer1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def lRowsCombined : List (List (Nat × Nat)) := (List.range 195).map fun i =>
  if i < 151 then
    if i < 103 then
      if i < 64 then
        if i < 32 then
          lRows_0.getD (i - 0) []
        else
          lRows_1.getD (i - 32) []
      else
        if i < 85 then
          lRows_2.getD (i - 64) []
        else
          lRows_3.getD (i - 85) []
    else
      if i < 129 then
        if i < 116 then
          lRows_4.getD (i - 103) []
        else
          lRows_5.getD (i - 116) []
      else
        if i < 142 then
          lRows_6.getD (i - 129) []
        else
          lRows_7.getD (i - 142) []
  else
    if i < 177 then
      if i < 163 then
        if i < 157 then
          lRows_8.getD (i - 151) []
        else
          lRows_9.getD (i - 157) []
      else
        if i < 170 then
          lRows_10.getD (i - 163) []
        else
          lRows_11.getD (i - 170) []
    else
      if i < 190 then
        if i < 183 then
          lRows_12.getD (i - 177) []
        else
          lRows_13.getD (i - 183) []
      else
        lRows_14.getD (i - 190) []

private theorem lRowsCombined_getD (i : Fin 195) :
    lRowsCombined.getD i.val [] =
      if i.val < 151 then
        if i.val < 103 then
          if i.val < 64 then
            if i.val < 32 then
              lRows_0.getD (i.val - 0) []
            else
              lRows_1.getD (i.val - 32) []
          else
            if i.val < 85 then
              lRows_2.getD (i.val - 64) []
            else
              lRows_3.getD (i.val - 85) []
        else
          if i.val < 129 then
            if i.val < 116 then
              lRows_4.getD (i.val - 103) []
            else
              lRows_5.getD (i.val - 116) []
          else
            if i.val < 142 then
              lRows_6.getD (i.val - 129) []
            else
              lRows_7.getD (i.val - 142) []
      else
        if i.val < 177 then
          if i.val < 163 then
            if i.val < 157 then
              lRows_8.getD (i.val - 151) []
            else
              lRows_9.getD (i.val - 157) []
          else
            if i.val < 170 then
              lRows_10.getD (i.val - 163) []
            else
              lRows_11.getD (i.val - 170) []
        else
          if i.val < 190 then
            if i.val < 183 then
              lRows_12.getD (i.val - 177) []
            else
              lRows_13.getD (i.val - 183) []
          else
            lRows_14.getD (i.val - 190) [] := by
  unfold lRowsCombined
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact i.isLt)]
  simp [List.getElem_map, List.getElem_range]

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 195) (Fin 200) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 5
      (intMod1009 (labelZ 21 (repSpec r).i)) (intMod1009 (labelZ 3 (repSpec r).j))
      (tagModNat 21 (repSpec r).i) (tagModNat 3 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRowsCombined uCols
  · intro i
    rw [lRowsCombined_getD i]
    by_cases h_0_14 : i.val < 151
    · rw [ite_eq_left h_0_14]
      by_cases h_0_7 : i.val < 103
      · rw [ite_eq_left h_0_7]
        by_cases h_0_3 : i.val < 64
        · rw [ite_eq_left h_0_3]
          by_cases h_0_1 : i.val < 32
          · rw [ite_eq_left h_0_1]
            exact lOk_0 i (by omega) (by omega)
          · rw [ite_eq_right h_0_1]
            exact lOk_1 i (by omega) (by omega)
        · rw [ite_eq_right h_0_3]
          by_cases h_2_3 : i.val < 85
          · rw [ite_eq_left h_2_3]
            exact lOk_2 i (by omega) (by omega)
          · rw [ite_eq_right h_2_3]
            exact lOk_3 i (by omega) (by omega)
      · rw [ite_eq_right h_0_7]
        by_cases h_4_7 : i.val < 129
        · rw [ite_eq_left h_4_7]
          by_cases h_4_5 : i.val < 116
          · rw [ite_eq_left h_4_5]
            exact lOk_4 i (by omega) (by omega)
          · rw [ite_eq_right h_4_5]
            exact lOk_5 i (by omega) (by omega)
        · rw [ite_eq_right h_4_7]
          by_cases h_6_7 : i.val < 142
          · rw [ite_eq_left h_6_7]
            exact lOk_6 i (by omega) (by omega)
          · rw [ite_eq_right h_6_7]
            exact lOk_7 i (by omega) (by omega)
    · rw [ite_eq_right h_0_14]
      by_cases h_8_14 : i.val < 177
      · rw [ite_eq_left h_8_14]
        by_cases h_8_11 : i.val < 163
        · rw [ite_eq_left h_8_11]
          by_cases h_8_9 : i.val < 157
          · rw [ite_eq_left h_8_9]
            exact lOk_8 i (by omega) (by omega)
          · rw [ite_eq_right h_8_9]
            exact lOk_9 i (by omega) (by omega)
        · rw [ite_eq_right h_8_11]
          by_cases h_10_11 : i.val < 170
          · rw [ite_eq_left h_10_11]
            exact lOk_10 i (by omega) (by omega)
          · rw [ite_eq_right h_10_11]
            exact lOk_11 i (by omega) (by omega)
      · rw [ite_eq_right h_8_14]
        by_cases h_12_14 : i.val < 190
        · rw [ite_eq_left h_12_14]
          by_cases h_12_13 : i.val < 183
          · rw [ite_eq_left h_12_13]
            exact lOk_12 i (by omega) (by omega)
          · rw [ite_eq_right h_12_13]
            exact lOk_13 i (by omega) (by omega)
        · rw [ite_eq_right h_12_14]
          exact lOk_14 i (by omega) (by omega)
  · exact uCols_ok
  · intro i j
    rw [lRowsCombined_getD i, ← ZMod.natCast_mod]
    by_cases h_0_14 : i.val < 151
    · rw [ite_eq_left h_0_14]
      by_cases h_0_7 : i.val < 103
      · rw [ite_eq_left h_0_7]
        by_cases h_0_3 : i.val < 64
        · rw [ite_eq_left h_0_3]
          by_cases h_0_1 : i.val < 32
          · rw [ite_eq_left h_0_1]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_0 i (by omega) (by omega) j)
          · rw [ite_eq_right h_0_1]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_1 i (by omega) (by omega) j)
        · rw [ite_eq_right h_0_3]
          by_cases h_2_3 : i.val < 85
          · rw [ite_eq_left h_2_3]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_2 i (by omega) (by omega) j)
          · rw [ite_eq_right h_2_3]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_3 i (by omega) (by omega) j)
      · rw [ite_eq_right h_0_7]
        by_cases h_4_7 : i.val < 129
        · rw [ite_eq_left h_4_7]
          by_cases h_4_5 : i.val < 116
          · rw [ite_eq_left h_4_5]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_4 i (by omega) (by omega) j)
          · rw [ite_eq_right h_4_5]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_5 i (by omega) (by omega) j)
        · rw [ite_eq_right h_4_7]
          by_cases h_6_7 : i.val < 142
          · rw [ite_eq_left h_6_7]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_6 i (by omega) (by omega) j)
          · rw [ite_eq_right h_6_7]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_7 i (by omega) (by omega) j)
    · rw [ite_eq_right h_0_14]
      by_cases h_8_14 : i.val < 177
      · rw [ite_eq_left h_8_14]
        by_cases h_8_11 : i.val < 163
        · rw [ite_eq_left h_8_11]
          by_cases h_8_9 : i.val < 157
          · rw [ite_eq_left h_8_9]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_8 i (by omega) (by omega) j)
          · rw [ite_eq_right h_8_9]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_9 i (by omega) (by omega) j)
        · rw [ite_eq_right h_8_11]
          by_cases h_10_11 : i.val < 170
          · rw [ite_eq_left h_10_11]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_10 i (by omega) (by omega) j)
          · rw [ite_eq_right h_10_11]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_11 i (by omega) (by omega) j)
      · rw [ite_eq_right h_8_14]
        by_cases h_12_14 : i.val < 190
        · rw [ite_eq_left h_12_14]
          by_cases h_12_13 : i.val < 183
          · rw [ite_eq_left h_12_13]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_12 i (by omega) (by omega) j)
          · rw [ite_eq_right h_12_13]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_13 i (by omega) (by omega) j)
        · rw [ite_eq_right h_12_14]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_14 i (by omega) (by omega) j)

def system : MonomialSystem 21 3 8 1009 where
  n := 5
  N := 200
  R := 195
  free := 5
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
  W := 55
  hw := checkWeightLeN_sound 21 3 8 (55) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -9
  hi := 5
  exponent_bounds := checkExpBoundsN_sound 3 (-9) (5) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)


def poly0 : List Nat := [480, 0, 952, 0, 868, 0, 286, 0, 480, 0, 328, 0, 325, 0, 0]
def poly0Rev : List Nat := [0, 0, 325, 0, 328, 0, 480, 0, 286, 0, 868, 0, 952, 0, 480]
private theorem poly0_acc : topAccumN 3 8 colsList (-9) kernel0List topNat (List.replicate 15 0) = poly0 := by decide +kernel
theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 14 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b

def poly1 : List Nat := [0, 0, 914, 0, 631, 0, 16, 0, 975, 0, 657, 0, 707, 0, 818]
def poly1Rev : List Nat := [818, 0, 707, 0, 657, 0, 975, 0, 16, 0, 631, 0, 914, 0, 0]
private theorem poly1_acc : topAccumN 3 8 colsList (-9) kernel1List topNat (List.replicate 15 0) = poly1 := by decide +kernel
theorem poly1_rev : poly1.reverse = poly1Rev := by decide +kernel
theorem value1_formula (a b : ZMod 1009) : system.value kernel1 a b = evalHomogFrom poly1 0 14 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel1List poly1 poly1_acc a b

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.value1_formula
