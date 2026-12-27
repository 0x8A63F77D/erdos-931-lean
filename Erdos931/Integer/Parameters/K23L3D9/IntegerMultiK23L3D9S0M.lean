module
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU0
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU1
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU2
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU3
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU4
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU5
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU6
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU7
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU8
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU9
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU10
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU11
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU12
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU13
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU14
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU15
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU16
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU17
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU18
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MLU19
public import Erdos931.Integer.Parameters.K23L3D9.IntegerMultiK23L3D9S0MKer0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def lRowsCombined : List (List (Nat × Nat)) := (List.range 214).map fun i =>
  if i < 162 then
    if i < 115 then
      if i < 85 then
        if i < 64 then
          if i < 32 then
            lRows_0.getD (i - 0) []
          else
            lRows_1.getD (i - 32) []
        else
          lRows_2.getD (i - 64) []
      else
        if i < 99 then
          lRows_3.getD (i - 85) []
        else
          lRows_4.getD (i - 99) []
    else
      if i < 147 then
        if i < 133 then
          if i < 125 then
            lRows_5.getD (i - 115) []
          else
            lRows_6.getD (i - 125) []
        else
          lRows_7.getD (i - 133) []
      else
        if i < 155 then
          lRows_8.getD (i - 147) []
        else
          lRows_9.getD (i - 155) []
  else
    if i < 191 then
      if i < 180 then
        if i < 175 then
          if i < 169 then
            lRows_10.getD (i - 162) []
          else
            lRows_11.getD (i - 169) []
        else
          lRows_12.getD (i - 175) []
      else
        if i < 186 then
          lRows_13.getD (i - 180) []
        else
          lRows_14.getD (i - 186) []
    else
      if i < 205 then
        if i < 201 then
          if i < 196 then
            lRows_15.getD (i - 191) []
          else
            lRows_16.getD (i - 196) []
        else
          lRows_17.getD (i - 201) []
      else
        if i < 210 then
          lRows_18.getD (i - 205) []
        else
          lRows_19.getD (i - 210) []

private theorem lRowsCombined_getD (i : Fin 214) :
    lRowsCombined.getD i.val [] =
      if i.val < 162 then
        if i.val < 115 then
          if i.val < 85 then
            if i.val < 64 then
              if i.val < 32 then
                lRows_0.getD (i.val - 0) []
              else
                lRows_1.getD (i.val - 32) []
            else
              lRows_2.getD (i.val - 64) []
          else
            if i.val < 99 then
              lRows_3.getD (i.val - 85) []
            else
              lRows_4.getD (i.val - 99) []
        else
          if i.val < 147 then
            if i.val < 133 then
              if i.val < 125 then
                lRows_5.getD (i.val - 115) []
              else
                lRows_6.getD (i.val - 125) []
            else
              lRows_7.getD (i.val - 133) []
          else
            if i.val < 155 then
              lRows_8.getD (i.val - 147) []
            else
              lRows_9.getD (i.val - 155) []
      else
        if i.val < 191 then
          if i.val < 180 then
            if i.val < 175 then
              if i.val < 169 then
                lRows_10.getD (i.val - 162) []
              else
                lRows_11.getD (i.val - 169) []
            else
              lRows_12.getD (i.val - 175) []
          else
            if i.val < 186 then
              lRows_13.getD (i.val - 180) []
            else
              lRows_14.getD (i.val - 186) []
        else
          if i.val < 205 then
            if i.val < 201 then
              if i.val < 196 then
                lRows_15.getD (i.val - 191) []
              else
                lRows_16.getD (i.val - 196) []
            else
              lRows_17.getD (i.val - 201) []
          else
            if i.val < 210 then
              lRows_18.getD (i.val - 205) []
            else
              lRows_19.getD (i.val - 210) [] := by
  unfold lRowsCombined
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact i.isLt)]
  simp [List.getElem_map, List.getElem_range]

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 214) (Fin 218) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 5
      (intMod1009 (labelZ 23 (repSpec r).i)) (intMod1009 (labelZ 3 (repSpec r).j))
      (tagModNat 23 (repSpec r).i) (tagModNat 3 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRowsCombined uCols
  · intro i
    rw [lRowsCombined_getD i]
    by_cases h_0_19 : i.val < 162
    · rw [ite_eq_left h_0_19]
      by_cases h_0_9 : i.val < 115
      · rw [ite_eq_left h_0_9]
        by_cases h_0_4 : i.val < 85
        · rw [ite_eq_left h_0_4]
          by_cases h_0_2 : i.val < 64
          · rw [ite_eq_left h_0_2]
            by_cases h_0_1 : i.val < 32
            · rw [ite_eq_left h_0_1]
              exact lOk_0 i (by omega) (by omega)
            · rw [ite_eq_right h_0_1]
              exact lOk_1 i (by omega) (by omega)
          · rw [ite_eq_right h_0_2]
            exact lOk_2 i (by omega) (by omega)
        · rw [ite_eq_right h_0_4]
          by_cases h_3_4 : i.val < 99
          · rw [ite_eq_left h_3_4]
            exact lOk_3 i (by omega) (by omega)
          · rw [ite_eq_right h_3_4]
            exact lOk_4 i (by omega) (by omega)
      · rw [ite_eq_right h_0_9]
        by_cases h_5_9 : i.val < 147
        · rw [ite_eq_left h_5_9]
          by_cases h_5_7 : i.val < 133
          · rw [ite_eq_left h_5_7]
            by_cases h_5_6 : i.val < 125
            · rw [ite_eq_left h_5_6]
              exact lOk_5 i (by omega) (by omega)
            · rw [ite_eq_right h_5_6]
              exact lOk_6 i (by omega) (by omega)
          · rw [ite_eq_right h_5_7]
            exact lOk_7 i (by omega) (by omega)
        · rw [ite_eq_right h_5_9]
          by_cases h_8_9 : i.val < 155
          · rw [ite_eq_left h_8_9]
            exact lOk_8 i (by omega) (by omega)
          · rw [ite_eq_right h_8_9]
            exact lOk_9 i (by omega) (by omega)
    · rw [ite_eq_right h_0_19]
      by_cases h_10_19 : i.val < 191
      · rw [ite_eq_left h_10_19]
        by_cases h_10_14 : i.val < 180
        · rw [ite_eq_left h_10_14]
          by_cases h_10_12 : i.val < 175
          · rw [ite_eq_left h_10_12]
            by_cases h_10_11 : i.val < 169
            · rw [ite_eq_left h_10_11]
              exact lOk_10 i (by omega) (by omega)
            · rw [ite_eq_right h_10_11]
              exact lOk_11 i (by omega) (by omega)
          · rw [ite_eq_right h_10_12]
            exact lOk_12 i (by omega) (by omega)
        · rw [ite_eq_right h_10_14]
          by_cases h_13_14 : i.val < 186
          · rw [ite_eq_left h_13_14]
            exact lOk_13 i (by omega) (by omega)
          · rw [ite_eq_right h_13_14]
            exact lOk_14 i (by omega) (by omega)
      · rw [ite_eq_right h_10_19]
        by_cases h_15_19 : i.val < 205
        · rw [ite_eq_left h_15_19]
          by_cases h_15_17 : i.val < 201
          · rw [ite_eq_left h_15_17]
            by_cases h_15_16 : i.val < 196
            · rw [ite_eq_left h_15_16]
              exact lOk_15 i (by omega) (by omega)
            · rw [ite_eq_right h_15_16]
              exact lOk_16 i (by omega) (by omega)
          · rw [ite_eq_right h_15_17]
            exact lOk_17 i (by omega) (by omega)
        · rw [ite_eq_right h_15_19]
          by_cases h_18_19 : i.val < 210
          · rw [ite_eq_left h_18_19]
            exact lOk_18 i (by omega) (by omega)
          · rw [ite_eq_right h_18_19]
            exact lOk_19 i (by omega) (by omega)
  · exact uCols_ok
  · intro i j
    rw [lRowsCombined_getD i, ← ZMod.natCast_mod]
    by_cases h_0_19 : i.val < 162
    · rw [ite_eq_left h_0_19]
      by_cases h_0_9 : i.val < 115
      · rw [ite_eq_left h_0_9]
        by_cases h_0_4 : i.val < 85
        · rw [ite_eq_left h_0_4]
          by_cases h_0_2 : i.val < 64
          · rw [ite_eq_left h_0_2]
            by_cases h_0_1 : i.val < 32
            · rw [ite_eq_left h_0_1]
              exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_0 i (by omega) (by omega) j)
            · rw [ite_eq_right h_0_1]
              exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_1 i (by omega) (by omega) j)
          · rw [ite_eq_right h_0_2]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_2 i (by omega) (by omega) j)
        · rw [ite_eq_right h_0_4]
          by_cases h_3_4 : i.val < 99
          · rw [ite_eq_left h_3_4]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_3 i (by omega) (by omega) j)
          · rw [ite_eq_right h_3_4]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_4 i (by omega) (by omega) j)
      · rw [ite_eq_right h_0_9]
        by_cases h_5_9 : i.val < 147
        · rw [ite_eq_left h_5_9]
          by_cases h_5_7 : i.val < 133
          · rw [ite_eq_left h_5_7]
            by_cases h_5_6 : i.val < 125
            · rw [ite_eq_left h_5_6]
              exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_5 i (by omega) (by omega) j)
            · rw [ite_eq_right h_5_6]
              exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_6 i (by omega) (by omega) j)
          · rw [ite_eq_right h_5_7]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_7 i (by omega) (by omega) j)
        · rw [ite_eq_right h_5_9]
          by_cases h_8_9 : i.val < 155
          · rw [ite_eq_left h_8_9]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_8 i (by omega) (by omega) j)
          · rw [ite_eq_right h_8_9]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_9 i (by omega) (by omega) j)
    · rw [ite_eq_right h_0_19]
      by_cases h_10_19 : i.val < 191
      · rw [ite_eq_left h_10_19]
        by_cases h_10_14 : i.val < 180
        · rw [ite_eq_left h_10_14]
          by_cases h_10_12 : i.val < 175
          · rw [ite_eq_left h_10_12]
            by_cases h_10_11 : i.val < 169
            · rw [ite_eq_left h_10_11]
              exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_10 i (by omega) (by omega) j)
            · rw [ite_eq_right h_10_11]
              exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_11 i (by omega) (by omega) j)
          · rw [ite_eq_right h_10_12]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_12 i (by omega) (by omega) j)
        · rw [ite_eq_right h_10_14]
          by_cases h_13_14 : i.val < 186
          · rw [ite_eq_left h_13_14]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_13 i (by omega) (by omega) j)
          · rw [ite_eq_right h_13_14]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_14 i (by omega) (by omega) j)
      · rw [ite_eq_right h_10_19]
        by_cases h_15_19 : i.val < 205
        · rw [ite_eq_left h_15_19]
          by_cases h_15_17 : i.val < 201
          · rw [ite_eq_left h_15_17]
            by_cases h_15_16 : i.val < 196
            · rw [ite_eq_left h_15_16]
              exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_15 i (by omega) (by omega) j)
            · rw [ite_eq_right h_15_16]
              exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_16 i (by omega) (by omega) j)
          · rw [ite_eq_right h_15_17]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_17 i (by omega) (by omega) j)
        · rw [ite_eq_right h_15_19]
          by_cases h_18_19 : i.val < 210
          · rw [ite_eq_left h_18_19]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_18 i (by omega) (by omega) j)
          · rw [ite_eq_right h_18_19]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_19 i (by omega) (by omega) j)

def system : MonomialSystem 23 3 9 1009 where
  n := 5
  N := 218
  R := 214
  free := 4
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
  W := 60
  hw := checkWeightLeN_sound 23 3 9 (60) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -9
  hi := 5
  exponent_bounds := checkExpBoundsN_sound 3 (-9) (5) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)


def poly3 : List Nat := [0, 0, 389, 0, 331, 0, 266, 0, 237, 0, 721, 0, 388, 0, 136]
def poly3Rev : List Nat := [136, 0, 388, 0, 721, 0, 237, 0, 266, 0, 331, 0, 389, 0, 0]
private theorem poly3_acc : topAccumN 3 9 colsList (-9) kernel3List topNat (List.replicate 15 0) = poly3 := by decide +kernel
theorem poly3_rev : poly3.reverse = poly3Rev := by decide +kernel
theorem value3_formula (a b : ZMod 1009) : system.value kernel3 a b = evalHomogFrom poly3 0 14 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel3List poly3 poly3_acc a b

def poly0 : List Nat := [527, 0, 428, 0, 523, 0, 162, 0, 376, 0, 202, 0, 0, 0, 0]
def poly0Rev : List Nat := [0, 0, 0, 0, 202, 0, 376, 0, 162, 0, 523, 0, 428, 0, 527]
private theorem poly0_acc : topAccumN 3 9 colsList (-9) kernel0List topNat (List.replicate 15 0) = poly0 := by decide +kernel
theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 14 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b

def poly1 : List Nat := [0, 0, 841, 0, 788, 0, 34, 0, 666, 0, 987, 0, 891, 0, 754]
def poly1Rev : List Nat := [754, 0, 891, 0, 987, 0, 666, 0, 34, 0, 788, 0, 841, 0, 0]
private theorem poly1_acc : topAccumN 3 9 colsList (-9) kernel1List topNat (List.replicate 15 0) = poly1 := by decide +kernel
theorem poly1_rev : poly1.reverse = poly1Rev := by decide +kernel
theorem value1_formula (a b : ZMod 1009) : system.value kernel1 a b = evalHomogFrom poly1 0 14 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel1List poly1 poly1_acc a b

end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.value3_formula
#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.value1_formula
