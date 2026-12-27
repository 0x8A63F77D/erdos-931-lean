module
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JLU0
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JLU1
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JLU2
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JLU3
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JLU4
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JLU5
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JKer0
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JKer1
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JKer2

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def lRowsCombined : List (List (Nat × Nat)) := (List.range 108).map fun i =>
  if i < 77 then
    if i < 64 then
      if i < 32 then
        lRows_0.getD (i - 0) []
      else
        lRows_1.getD (i - 32) []
    else
      lRows_2.getD (i - 64) []
  else
    if i < 99 then
      if i < 89 then
        lRows_3.getD (i - 77) []
      else
        lRows_4.getD (i - 89) []
    else
      lRows_5.getD (i - 99) []

private theorem lRowsCombined_getD (i : Fin 108) :
    lRowsCombined.getD i.val [] =
      if i.val < 77 then
        if i.val < 64 then
          if i.val < 32 then
            lRows_0.getD (i.val - 0) []
          else
            lRows_1.getD (i.val - 32) []
        else
          lRows_2.getD (i.val - 64) []
      else
        if i.val < 99 then
          if i.val < 89 then
            lRows_3.getD (i.val - 77) []
          else
            lRows_4.getD (i.val - 89) []
        else
          lRows_5.getD (i.val - 99) [] := by
  unfold lRowsCombined
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact i.isLt)]
  simp [List.getElem_map, List.getElem_range]

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 108) (Fin 120) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 5
      (intMod1009 (labelZ 24 (repSpec r).i)) (intMod1009 (labelZ 3 (repSpec r).j))
      (tagModNat 24 (repSpec r).i) (tagModNat 3 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRowsCombined uCols
  · intro i
    rw [lRowsCombined_getD i]
    by_cases h_0_5 : i.val < 77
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
      by_cases h_3_5 : i.val < 99
      · rw [ite_eq_left h_3_5]
        by_cases h_3_4 : i.val < 89
        · rw [ite_eq_left h_3_4]
          exact lOk_3 i (by omega) (by omega)
        · rw [ite_eq_right h_3_4]
          exact lOk_4 i (by omega) (by omega)
      · rw [ite_eq_right h_3_5]
        exact lOk_5 i (by omega) (by omega)
  · exact uCols_ok
  · intro i j
    rw [lRowsCombined_getD i, ← ZMod.natCast_mod]
    by_cases h_0_5 : i.val < 77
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
      by_cases h_3_5 : i.val < 99
      · rw [ite_eq_left h_3_5]
        by_cases h_3_4 : i.val < 89
        · rw [ite_eq_left h_3_4]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_3 i (by omega) (by omega) j)
        · rw [ite_eq_right h_3_4]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_4 i (by omega) (by omega) j)
      · rw [ite_eq_right h_3_5]
        exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_5 i (by omega) (by omega) j)

def system : MonomialSystem 24 3 10 1009 where
  n := 5
  N := 120
  R := 108
  free := 12
  A := 2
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
  W := 36
  hw := checkWeightLeN_sound 24 3 10 (36) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -10
  hi := 2
  exponent_bounds := checkExpBoundsN_sound 3 (-10) (2) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)


def poly10 : List Nat := [109, 0, 370, 0, 376, 0, 598, 0, 356, 0, 193, 0, 71]
def poly10Rev : List Nat := [71, 0, 193, 0, 356, 0, 598, 0, 376, 0, 370, 0, 109]
private theorem poly10_acc : topAccumN 3 10 colsList (-10) kernel10List topNat (List.replicate 13 0) = poly10 := by decide +kernel
theorem poly10_rev : poly10.reverse = poly10Rev := by decide +kernel
theorem value10_formula (a b : ZMod 1009) : system.value kernel10 a b = evalHomogFrom poly10 0 12 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel10List poly10 poly10_acc a b

def poly0 : List Nat := [0, 0, 690, 0, 89, 0, 558, 0, 81, 0, 749, 0, 802]
def poly0Rev : List Nat := [802, 0, 749, 0, 81, 0, 558, 0, 89, 0, 690, 0, 0]
private theorem poly0_acc : topAccumN 3 10 colsList (-10) kernel0List topNat (List.replicate 13 0) = poly0 := by decide +kernel
theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 12 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b

end
end Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J.value10_formula
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J.value0_formula
