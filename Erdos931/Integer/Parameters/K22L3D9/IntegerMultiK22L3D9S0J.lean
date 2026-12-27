module
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JLU0
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JLU1
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JLU2
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JLU3
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JLU4
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JKer0
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JKer1
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JKer2

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def lRowsCombined : List (List (Nat × Nat)) := (List.range 99).map fun i =>
  if i < 77 then
    if i < 62 then
      if i < 32 then
        lRows_0.getD (i - 0) []
      else
        lRows_1.getD (i - 32) []
    else
      lRows_2.getD (i - 62) []
  else
    if i < 89 then
      lRows_3.getD (i - 77) []
    else
      lRows_4.getD (i - 89) []

private theorem lRowsCombined_getD (i : Fin 99) :
    lRowsCombined.getD i.val [] =
      if i.val < 77 then
        if i.val < 62 then
          if i.val < 32 then
            lRows_0.getD (i.val - 0) []
          else
            lRows_1.getD (i.val - 32) []
        else
          lRows_2.getD (i.val - 62) []
      else
        if i.val < 89 then
          lRows_3.getD (i.val - 77) []
        else
          lRows_4.getD (i.val - 89) [] := by
  unfold lRowsCombined
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact i.isLt)]
  simp [List.getElem_map, List.getElem_range]

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 99) (Fin 114) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 5
      (intMod1009 (labelZ 22 (repSpec r).i)) (intMod1009 (labelZ 3 (repSpec r).j))
      (tagModNat 22 (repSpec r).i) (tagModNat 3 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRowsCombined uCols
  · intro i
    rw [lRowsCombined_getD i]
    by_cases h_0_4 : i.val < 77
    · rw [ite_eq_left h_0_4]
      by_cases h_0_2 : i.val < 62
      · rw [ite_eq_left h_0_2]
        by_cases h_0_1 : i.val < 32
        · rw [ite_eq_left h_0_1]
          exact lOk_0 i (by omega) (by omega)
        · rw [ite_eq_right h_0_1]
          exact lOk_1 i (by omega) (by omega)
      · rw [ite_eq_right h_0_2]
        exact lOk_2 i (by omega) (by omega)
    · rw [ite_eq_right h_0_4]
      by_cases h_3_4 : i.val < 89
      · rw [ite_eq_left h_3_4]
        exact lOk_3 i (by omega) (by omega)
      · rw [ite_eq_right h_3_4]
        exact lOk_4 i (by omega) (by omega)
  · exact uCols_ok
  · intro i j
    rw [lRowsCombined_getD i, ← ZMod.natCast_mod]
    by_cases h_0_4 : i.val < 77
    · rw [ite_eq_left h_0_4]
      by_cases h_0_2 : i.val < 62
      · rw [ite_eq_left h_0_2]
        by_cases h_0_1 : i.val < 32
        · rw [ite_eq_left h_0_1]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_0 i (by omega) (by omega) j)
        · rw [ite_eq_right h_0_1]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_1 i (by omega) (by omega) j)
      · rw [ite_eq_right h_0_2]
        exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_2 i (by omega) (by omega) j)
    · rw [ite_eq_right h_0_4]
      by_cases h_3_4 : i.val < 89
      · rw [ite_eq_left h_3_4]
        exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_3 i (by omega) (by omega) j)
      · rw [ite_eq_right h_3_4]
        exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_4 i (by omega) (by omega) j)

def system : MonomialSystem 22 3 9 1009 where
  n := 5
  N := 114
  R := 99
  free := 15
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
  W := 34
  hw := checkWeightLeN_sound 22 3 9 (34) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -10
  hi := 2
  exponent_bounds := checkExpBoundsN_sound 3 (-10) (2) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)


def poly13 : List Nat := [527, 0, 0, 0, 339, 0, 211, 0, 670, 0, 646, 0, 496]
def poly13Rev : List Nat := [496, 0, 646, 0, 670, 0, 211, 0, 339, 0, 0, 0, 527]
private theorem poly13_acc : topAccumN 3 9 colsList (-10) kernel13List topNat (List.replicate 13 0) = poly13 := by decide +kernel
theorem poly13_rev : poly13.reverse = poly13Rev := by decide +kernel
theorem value13_formula (a b : ZMod 1009) : system.value kernel13 a b = evalHomogFrom poly13 0 12 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel13List poly13 poly13_acc a b

def poly0 : List Nat := [0, 0, 507, 0, 716, 0, 322, 0, 197, 0, 549, 0, 795]
def poly0Rev : List Nat := [795, 0, 549, 0, 197, 0, 322, 0, 716, 0, 507, 0, 0]
private theorem poly0_acc : topAccumN 3 9 colsList (-10) kernel0List topNat (List.replicate 13 0) = poly0 := by decide +kernel
theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 12 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b

end
end Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J.value13_formula
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J.value0_formula
