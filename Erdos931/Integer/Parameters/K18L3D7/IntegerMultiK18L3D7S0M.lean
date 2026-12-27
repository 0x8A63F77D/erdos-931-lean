module
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S0MLU0
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S0MLU1
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S0MLU2
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S0MLU3
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S0MLU4
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S0MLU5
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S0MLU6
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S0MKer0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def lRowsCombined : List (List (Nat × Nat)) := (List.range 171).map fun i =>
  if i < 128 then
    if i < 64 then
      if i < 32 then
        lRows_0.getD (i - 0) []
      else
        lRows_1.getD (i - 32) []
    else
      if i < 96 then
        lRows_2.getD (i - 64) []
      else
        lRows_3.getD (i - 96) []
  else
    if i < 170 then
      if i < 151 then
        lRows_4.getD (i - 128) []
      else
        lRows_5.getD (i - 151) []
    else
      lRows_6.getD (i - 170) []

private theorem lRowsCombined_getD (i : Fin 171) :
    lRowsCombined.getD i.val [] =
      if i.val < 128 then
        if i.val < 64 then
          if i.val < 32 then
            lRows_0.getD (i.val - 0) []
          else
            lRows_1.getD (i.val - 32) []
        else
          if i.val < 96 then
            lRows_2.getD (i.val - 64) []
          else
            lRows_3.getD (i.val - 96) []
      else
        if i.val < 170 then
          if i.val < 151 then
            lRows_4.getD (i.val - 128) []
          else
            lRows_5.getD (i.val - 151) []
        else
          lRows_6.getD (i.val - 170) [] := by
  unfold lRowsCombined
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact i.isLt)]
  simp [List.getElem_map, List.getElem_range]

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 171) (Fin 172) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 5
      (intMod1009 (labelZ 18 (repSpec r).i)) (intMod1009 (labelZ 3 (repSpec r).j))
      (tagModNat 18 (repSpec r).i) (tagModNat 3 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRowsCombined uCols
  · intro i
    rw [lRowsCombined_getD i]
    by_cases h_0_6 : i.val < 128
    · rw [ite_eq_left h_0_6]
      by_cases h_0_3 : i.val < 64
      · rw [ite_eq_left h_0_3]
        by_cases h_0_1 : i.val < 32
        · rw [ite_eq_left h_0_1]
          exact lOk_0 i (by omega) (by omega)
        · rw [ite_eq_right h_0_1]
          exact lOk_1 i (by omega) (by omega)
      · rw [ite_eq_right h_0_3]
        by_cases h_2_3 : i.val < 96
        · rw [ite_eq_left h_2_3]
          exact lOk_2 i (by omega) (by omega)
        · rw [ite_eq_right h_2_3]
          exact lOk_3 i (by omega) (by omega)
    · rw [ite_eq_right h_0_6]
      by_cases h_4_6 : i.val < 170
      · rw [ite_eq_left h_4_6]
        by_cases h_4_5 : i.val < 151
        · rw [ite_eq_left h_4_5]
          exact lOk_4 i (by omega) (by omega)
        · rw [ite_eq_right h_4_5]
          exact lOk_5 i (by omega) (by omega)
      · rw [ite_eq_right h_4_6]
        exact lOk_6 i (by omega) (by omega)
  · exact uCols_ok
  · intro i j
    rw [lRowsCombined_getD i, ← ZMod.natCast_mod]
    by_cases h_0_6 : i.val < 128
    · rw [ite_eq_left h_0_6]
      by_cases h_0_3 : i.val < 64
      · rw [ite_eq_left h_0_3]
        by_cases h_0_1 : i.val < 32
        · rw [ite_eq_left h_0_1]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_0 i (by omega) (by omega) j)
        · rw [ite_eq_right h_0_1]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_1 i (by omega) (by omega) j)
      · rw [ite_eq_right h_0_3]
        by_cases h_2_3 : i.val < 96
        · rw [ite_eq_left h_2_3]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_2 i (by omega) (by omega) j)
        · rw [ite_eq_right h_2_3]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_3 i (by omega) (by omega) j)
    · rw [ite_eq_right h_0_6]
      by_cases h_4_6 : i.val < 170
      · rw [ite_eq_left h_4_6]
        by_cases h_4_5 : i.val < 151
        · rw [ite_eq_left h_4_5]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_4 i (by omega) (by omega) j)
        · rw [ite_eq_right h_4_5]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_5 i (by omega) (by omega) j)
      · rw [ite_eq_right h_4_6]
        exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_6 i (by omega) (by omega) j)

def system : MonomialSystem 18 3 7 1009 where
  n := 5
  N := 172
  R := 171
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
  W := 46
  hw := checkWeightLeN_sound 18 3 7 (46) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -9
  hi := 5
  exponent_bounds := checkExpBoundsN_sound 3 (-9) (5) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)


def poly0 : List Nat := [994, 0, 713, 0, 252, 0, 201, 0, 267, 0, 87, 0, 637, 0, 732]
def poly0Rev : List Nat := [732, 0, 637, 0, 87, 0, 267, 0, 201, 0, 252, 0, 713, 0, 994]
private theorem poly0_acc : topAccumN 3 7 colsList (-9) kernel0List topNat (List.replicate 15 0) = poly0 := by decide +kernel
theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 14 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b

end
end Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M.value0_formula
