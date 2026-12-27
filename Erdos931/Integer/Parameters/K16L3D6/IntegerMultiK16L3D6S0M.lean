module
public import Erdos931.Integer.Parameters.K16L3D6.IntegerMultiK16L3D6S0MLU0
public import Erdos931.Integer.Parameters.K16L3D6.IntegerMultiK16L3D6S0MLU1
public import Erdos931.Integer.Parameters.K16L3D6.IntegerMultiK16L3D6S0MLU2
public import Erdos931.Integer.Parameters.K16L3D6.IntegerMultiK16L3D6S0MLU3
public import Erdos931.Integer.Parameters.K16L3D6.IntegerMultiK16L3D6S0MLU4
public import Erdos931.Integer.Parameters.K16L3D6.IntegerMultiK16L3D6S0MLU5
public import Erdos931.Integer.Parameters.K16L3D6.IntegerMultiK16L3D6S0MLU6
public import Erdos931.Integer.Parameters.K16L3D6.IntegerMultiK16L3D6S0MLU7
public import Erdos931.Integer.Parameters.K16L3D6.IntegerMultiK16L3D6S0MKer0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK16L3D6.Sys0_M
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def lRowsCombined : List (List (Nat × Nat)) := (List.range 152).map fun i =>
  if i < 102 then
    if i < 64 then
      if i < 32 then
        lRows_0.getD (i - 0) []
      else
        lRows_1.getD (i - 32) []
    else
      if i < 82 then
        lRows_2.getD (i - 64) []
      else
        lRows_3.getD (i - 82) []
  else
    if i < 130 then
      if i < 118 then
        lRows_4.getD (i - 102) []
      else
        lRows_5.getD (i - 118) []
    else
      if i < 142 then
        lRows_6.getD (i - 130) []
      else
        lRows_7.getD (i - 142) []

private theorem lRowsCombined_getD (i : Fin 152) :
    lRowsCombined.getD i.val [] =
      if i.val < 102 then
        if i.val < 64 then
          if i.val < 32 then
            lRows_0.getD (i.val - 0) []
          else
            lRows_1.getD (i.val - 32) []
        else
          if i.val < 82 then
            lRows_2.getD (i.val - 64) []
          else
            lRows_3.getD (i.val - 82) []
      else
        if i.val < 130 then
          if i.val < 118 then
            lRows_4.getD (i.val - 102) []
          else
            lRows_5.getD (i.val - 118) []
        else
          if i.val < 142 then
            lRows_6.getD (i.val - 130) []
          else
            lRows_7.getD (i.val - 142) [] := by
  unfold lRowsCombined
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact i.isLt)]
  simp [List.getElem_map, List.getElem_range]

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 152) (Fin 154) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 5
      (intMod1009 (labelZ 16 (repSpec r).i)) (intMod1009 (labelZ 3 (repSpec r).j))
      (tagModNat 16 (repSpec r).i) (tagModNat 3 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRowsCombined uCols
  · intro i
    rw [lRowsCombined_getD i]
    by_cases h_0_7 : i.val < 102
    · rw [ite_eq_left h_0_7]
      by_cases h_0_3 : i.val < 64
      · rw [ite_eq_left h_0_3]
        by_cases h_0_1 : i.val < 32
        · rw [ite_eq_left h_0_1]
          exact lOk_0 i (by omega) (by omega)
        · rw [ite_eq_right h_0_1]
          exact lOk_1 i (by omega) (by omega)
      · rw [ite_eq_right h_0_3]
        by_cases h_2_3 : i.val < 82
        · rw [ite_eq_left h_2_3]
          exact lOk_2 i (by omega) (by omega)
        · rw [ite_eq_right h_2_3]
          exact lOk_3 i (by omega) (by omega)
    · rw [ite_eq_right h_0_7]
      by_cases h_4_7 : i.val < 130
      · rw [ite_eq_left h_4_7]
        by_cases h_4_5 : i.val < 118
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
  · exact uCols_ok
  · intro i j
    rw [lRowsCombined_getD i, ← ZMod.natCast_mod]
    by_cases h_0_7 : i.val < 102
    · rw [ite_eq_left h_0_7]
      by_cases h_0_3 : i.val < 64
      · rw [ite_eq_left h_0_3]
        by_cases h_0_1 : i.val < 32
        · rw [ite_eq_left h_0_1]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_0 i (by omega) (by omega) j)
        · rw [ite_eq_right h_0_1]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_1 i (by omega) (by omega) j)
      · rw [ite_eq_right h_0_3]
        by_cases h_2_3 : i.val < 82
        · rw [ite_eq_left h_2_3]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_2 i (by omega) (by omega) j)
        · rw [ite_eq_right h_2_3]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_3 i (by omega) (by omega) j)
    · rw [ite_eq_right h_0_7]
      by_cases h_4_7 : i.val < 130
      · rw [ite_eq_left h_4_7]
        by_cases h_4_5 : i.val < 118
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

def system : MonomialSystem 16 3 6 1009 where
  n := 5
  N := 154
  R := 152
  free := 2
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
  W := 41
  hw := checkWeightLeN_sound 16 3 6 (41) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -9
  hi := 5
  exponent_bounds := checkExpBoundsN_sound 3 (-9) (5) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)


def poly0 : List Nat := [339, 0, 471, 0, 750, 0, 867, 0, 1000, 0, 311, 0, 608, 0, 811]
def poly0Rev : List Nat := [811, 0, 608, 0, 311, 0, 1000, 0, 867, 0, 750, 0, 471, 0, 339]
private theorem poly0_acc : topAccumN 3 6 colsList (-9) kernel0List topNat (List.replicate 15 0) = poly0 := by decide +kernel
theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 14 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b

end
end Conjectures.Erdos.P931.IntegerMultiK16L3D6.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK16L3D6.Sys0_M.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK16L3D6.Sys0_M.value0_formula
