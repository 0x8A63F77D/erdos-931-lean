module
public import Erdos931.Integer.Parameters.K11L4D3.IntegerMultiK11L4D3S2DLU0
public import Erdos931.Integer.Parameters.K11L4D3.IntegerMultiK11L4D3S2DLU1
public import Erdos931.Integer.Parameters.K11L4D3.IntegerMultiK11L4D3S2DKer0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK11L4D3.Sys2_D
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def lRowsCombined : List (List (Nat × Nat)) := (List.range 62).map fun i =>
  if i < 32 then lRows_0.getD (i - 0) [] else
  lRows_1.getD (i - 32) []

private theorem lRowsCombined_getD (i : Fin 62) :
    lRowsCombined.getD i.val [] =
      if i.val < 32 then lRows_0.getD (i.val - 0) [] else
      lRows_1.getD (i.val - 32) [] := by
  unfold lRowsCombined
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact i.isLt)]
  simp [List.getElem_map, List.getElem_range]

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 62) (Fin 66) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 4
      (intMod1009 (labelZ 11 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
      (tagModNat 11 (repSpec r).i) (tagModNat 4 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRowsCombined uCols
  · intro i
    rw [lRowsCombined_getD i]
    by_cases h_0 : i.val < 32
    ·
      simp only [show i.val < 32 by omega, ite_true]
      exact lOk_0 i (by omega) (by omega)
    ·
      simp only [show ¬ (i.val < 32) by omega, ite_false]
      exact lOk_1 i (by omega) (by omega)
  · exact uCols_ok
  · intro i j
    rw [lRowsCombined_getD i, ← ZMod.natCast_mod]
    by_cases h_0 : i.val < 32
    ·
      simp only [show i.val < 32 by omega, ite_true]
      exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_0 i (by omega) (by omega) j)
    ·
      simp only [show ¬ (i.val < 32) by omega, ite_false]
      exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_1 i (by omega) (by omega) j)

def system : MonomialSystem 11 4 3 1009 where
  n := 4
  N := 66
  R := 62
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
  W := 17
  hw := checkWeightLeN_sound 11 4 3 (17) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -12
  hi := 4
  exponent_bounds := checkExpBoundsN_sound 4 (-12) (4) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)


def poly0 : List Nat := [81, 0, 0, 0, 222, 0, 516, 0, 0, 0, 998, 0, 757, 0, 786, 0, 0]
def poly0Rev : List Nat := [0, 0, 786, 0, 757, 0, 998, 0, 0, 0, 516, 0, 222, 0, 0, 0, 81]
private theorem poly0_acc : topAccumN 4 3 colsList (-12) kernel0List topNat (List.replicate 17 0) = poly0 := by decide +kernel
theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 16 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b

end
end Conjectures.Erdos.P931.IntegerMultiK11L4D3.Sys2_D

#print axioms Conjectures.Erdos.P931.IntegerMultiK11L4D3.Sys2_D.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK11L4D3.Sys2_D.value0_formula
