module
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S1JLU0
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S1JLU1
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S1JLU2
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S1JKer0
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S1JKer1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys1_J
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def lRowsCombined : List (List (Nat × Nat)) := (List.range 81).map fun i =>
  if i < 64 then
    if i < 32 then
      lRows_0.getD (i - 0) []
    else
      lRows_1.getD (i - 32) []
  else
    lRows_2.getD (i - 64) []

private theorem lRowsCombined_getD (i : Fin 81) :
    lRowsCombined.getD i.val [] =
      if i.val < 64 then
        if i.val < 32 then
          lRows_0.getD (i.val - 0) []
        else
          lRows_1.getD (i.val - 32) []
      else
        lRows_2.getD (i.val - 64) [] := by
  unfold lRowsCombined
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact i.isLt)]
  simp [List.getElem_map, List.getElem_range]

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 81) (Fin 91) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 5
      (intMod1009 (labelZ 18 (repSpec r).i)) (intMod1009 (labelZ 3 (repSpec r).j))
      (tagModNat 18 (repSpec r).i) (tagModNat 3 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRowsCombined uCols
  · intro i
    rw [lRowsCombined_getD i]
    by_cases h_0_2 : i.val < 64
    · rw [ite_eq_left h_0_2]
      by_cases h_0_1 : i.val < 32
      · rw [ite_eq_left h_0_1]
        exact lOk_0 i (by omega) (by omega)
      · rw [ite_eq_right h_0_1]
        exact lOk_1 i (by omega) (by omega)
    · rw [ite_eq_right h_0_2]
      exact lOk_2 i (by omega) (by omega)
  · exact uCols_ok
  · intro i j
    rw [lRowsCombined_getD i, ← ZMod.natCast_mod]
    by_cases h_0_2 : i.val < 64
    · rw [ite_eq_left h_0_2]
      by_cases h_0_1 : i.val < 32
      · rw [ite_eq_left h_0_1]
        exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_0 i (by omega) (by omega) j)
      · rw [ite_eq_right h_0_1]
        exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_1 i (by omega) (by omega) j)
    · rw [ite_eq_right h_0_2]
      exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_2 i (by omega) (by omega) j)

def system : MonomialSystem 18 3 7 1009 where
  n := 5
  N := 91
  R := 81
  free := 10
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
  W := 28
  hw := checkWeightLeN_sound 18 3 7 (28) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -10
  hi := 4
  exponent_bounds := checkExpBoundsN_sound 3 (-10) (4) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)


def poly9 : List Nat := [663, 0, 0, 0, 241, 0, 792, 0, 150, 0, 842, 0, 672, 0, 506]
def poly9Rev : List Nat := [506, 0, 672, 0, 842, 0, 150, 0, 792, 0, 241, 0, 0, 0, 663]
private theorem poly9_acc : topAccumN 3 7 colsList (-10) kernel9List topNat (List.replicate 15 0) = poly9 := by decide +kernel
theorem poly9_rev : poly9.reverse = poly9Rev := by decide +kernel
theorem value9_formula (a b : ZMod 1009) : system.value kernel9 a b = evalHomogFrom poly9 0 14 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel9List poly9 poly9_acc a b

end
end Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys1_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys1_J.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys1_J.value9_formula
