module
public import Erdos931.Integer.Parameters.K24L3D9.IntegerMultiK24L3D9S1PLU0
public import Erdos931.Integer.Parameters.K24L3D9.IntegerMultiK24L3D9S1PLU1
public import Erdos931.Integer.Parameters.K24L3D9.IntegerMultiK24L3D9S1PLU2
public import Erdos931.Integer.Parameters.K24L3D9.IntegerMultiK24L3D9S1PLU3
public import Erdos931.Integer.Parameters.K24L3D9.IntegerMultiK24L3D9S1PLU4
public import Erdos931.Integer.Parameters.K24L3D9.IntegerMultiK24L3D9S1PLU5
public import Erdos931.Integer.Parameters.K24L3D9.IntegerMultiK24L3D9S1PLU6
public import Erdos931.Integer.Parameters.K24L3D9.IntegerMultiK24L3D9S1PLU7
public import Erdos931.Integer.Parameters.K24L3D9.IntegerMultiK24L3D9S1PLU8
public import Erdos931.Integer.Parameters.K24L3D9.IntegerMultiK24L3D9S1PLU9
public import Erdos931.Integer.Parameters.K24L3D9.IntegerMultiK24L3D9S1PLU10
public import Erdos931.Integer.Parameters.K24L3D9.IntegerMultiK24L3D9S1PKer0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys1_P
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def lRowsCombined : List (List (Nat × Nat)) := (List.range 228).map fun i =>
  if i < 170 then
    if i < 96 then
      if i < 64 then
        if i < 32 then
          lRows_0.getD (i - 0) []
        else
          lRows_1.getD (i - 32) []
      else
        lRows_2.getD (i - 64) []
    else
      if i < 150 then
        if i < 122 then
          lRows_3.getD (i - 96) []
        else
          lRows_4.getD (i - 122) []
      else
        lRows_5.getD (i - 150) []
  else
    if i < 213 then
      if i < 199 then
        if i < 186 then
          lRows_6.getD (i - 170) []
        else
          lRows_7.getD (i - 186) []
      else
        lRows_8.getD (i - 199) []
    else
      if i < 225 then
        lRows_9.getD (i - 213) []
      else
        lRows_10.getD (i - 225) []

private theorem lRowsCombined_getD (i : Fin 228) :
    lRowsCombined.getD i.val [] =
      if i.val < 170 then
        if i.val < 96 then
          if i.val < 64 then
            if i.val < 32 then
              lRows_0.getD (i.val - 0) []
            else
              lRows_1.getD (i.val - 32) []
          else
            lRows_2.getD (i.val - 64) []
        else
          if i.val < 150 then
            if i.val < 122 then
              lRows_3.getD (i.val - 96) []
            else
              lRows_4.getD (i.val - 122) []
          else
            lRows_5.getD (i.val - 150) []
      else
        if i.val < 213 then
          if i.val < 199 then
            if i.val < 186 then
              lRows_6.getD (i.val - 170) []
            else
              lRows_7.getD (i.val - 186) []
          else
            lRows_8.getD (i.val - 199) []
        else
          if i.val < 225 then
            lRows_9.getD (i.val - 213) []
          else
            lRows_10.getD (i.val - 225) [] := by
  unfold lRowsCombined
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact i.isLt)]
  simp [List.getElem_map, List.getElem_range]

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 228) (Fin 229) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 5
      (intMod1009 (labelZ 24 (repSpec r).i)) (intMod1009 (labelZ 3 (repSpec r).j))
      (tagModNat 24 (repSpec r).i) (tagModNat 3 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRowsCombined uCols
  · intro i
    rw [lRowsCombined_getD i]
    by_cases h_0_10 : i.val < 170
    · rw [ite_eq_left h_0_10]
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
        by_cases h_3_5 : i.val < 150
        · rw [ite_eq_left h_3_5]
          by_cases h_3_4 : i.val < 122
          · rw [ite_eq_left h_3_4]
            exact lOk_3 i (by omega) (by omega)
          · rw [ite_eq_right h_3_4]
            exact lOk_4 i (by omega) (by omega)
        · rw [ite_eq_right h_3_5]
          exact lOk_5 i (by omega) (by omega)
    · rw [ite_eq_right h_0_10]
      by_cases h_6_10 : i.val < 213
      · rw [ite_eq_left h_6_10]
        by_cases h_6_8 : i.val < 199
        · rw [ite_eq_left h_6_8]
          by_cases h_6_7 : i.val < 186
          · rw [ite_eq_left h_6_7]
            exact lOk_6 i (by omega) (by omega)
          · rw [ite_eq_right h_6_7]
            exact lOk_7 i (by omega) (by omega)
        · rw [ite_eq_right h_6_8]
          exact lOk_8 i (by omega) (by omega)
      · rw [ite_eq_right h_6_10]
        by_cases h_9_10 : i.val < 225
        · rw [ite_eq_left h_9_10]
          exact lOk_9 i (by omega) (by omega)
        · rw [ite_eq_right h_9_10]
          exact lOk_10 i (by omega) (by omega)
  · exact uCols_ok
  · intro i j
    rw [lRowsCombined_getD i, ← ZMod.natCast_mod]
    by_cases h_0_10 : i.val < 170
    · rw [ite_eq_left h_0_10]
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
        by_cases h_3_5 : i.val < 150
        · rw [ite_eq_left h_3_5]
          by_cases h_3_4 : i.val < 122
          · rw [ite_eq_left h_3_4]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_3 i (by omega) (by omega) j)
          · rw [ite_eq_right h_3_4]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_4 i (by omega) (by omega) j)
        · rw [ite_eq_right h_3_5]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_5 i (by omega) (by omega) j)
    · rw [ite_eq_right h_0_10]
      by_cases h_6_10 : i.val < 213
      · rw [ite_eq_left h_6_10]
        by_cases h_6_8 : i.val < 199
        · rw [ite_eq_left h_6_8]
          by_cases h_6_7 : i.val < 186
          · rw [ite_eq_left h_6_7]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_6 i (by omega) (by omega) j)
          · rw [ite_eq_right h_6_7]
            exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_7 i (by omega) (by omega) j)
        · rw [ite_eq_right h_6_8]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_8 i (by omega) (by omega) j)
      · rw [ite_eq_right h_6_10]
        by_cases h_9_10 : i.val < 225
        · rw [ite_eq_left h_9_10]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_9 i (by omega) (by omega) j)
        · rw [ite_eq_right h_9_10]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_10 i (by omega) (by omega) j)

def system : MonomialSystem 24 3 9 1009 where
  n := 5
  N := 229
  R := 228
  free := 1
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
  W := 63
  hw := checkWeightLeN_sound 24 3 9 (63) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -9
  hi := 7
  exponent_bounds := checkExpBoundsN_sound 3 (-9) (7) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)


def poly0 : List Nat := [518, 0, 234, 0, 559, 0, 350, 0, 608, 0, 19, 0, 388, 0, 46, 0, 957]
def poly0Rev : List Nat := [957, 0, 46, 0, 388, 0, 19, 0, 608, 0, 350, 0, 559, 0, 234, 0, 518]
private theorem poly0_acc : topAccumN 3 9 colsList (-9) kernel0List topNat (List.replicate 17 0) = poly0 := by decide +kernel
theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 16 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b

end
end Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys1_P

#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys1_P.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys1_P.value0_formula
