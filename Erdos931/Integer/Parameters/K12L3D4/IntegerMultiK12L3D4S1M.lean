module
public import Erdos931.Integer.Parameters.K12L3D4.IntegerMultiK12L3D4S1MLU0
public import Erdos931.Integer.Parameters.K12L3D4.IntegerMultiK12L3D4S1MLU1
public import Erdos931.Integer.Parameters.K12L3D4.IntegerMultiK12L3D4S1MLU2
public import Erdos931.Integer.Parameters.K12L3D4.IntegerMultiK12L3D4S1MLU3
public import Erdos931.Integer.Parameters.K12L3D4.IntegerMultiK12L3D4S1MKer0
public import Erdos931.Integer.Parameters.K12L3D4.IntegerMultiK12L3D4S1MKer1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys1_M
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def lRowsCombined : List (List (Nat × Nat)) := (List.range 114).map fun i =>
  if i < 32 then lRows_0.getD (i - 0) [] else
  if i < 64 then lRows_1.getD (i - 32) [] else
  if i < 96 then lRows_2.getD (i - 64) [] else
  lRows_3.getD (i - 96) []

private theorem lRowsCombined_getD (i : Fin 114) :
    lRowsCombined.getD i.val [] =
      if i.val < 32 then lRows_0.getD (i.val - 0) [] else
      if i.val < 64 then lRows_1.getD (i.val - 32) [] else
      if i.val < 96 then lRows_2.getD (i.val - 64) [] else
      lRows_3.getD (i.val - 96) [] := by
  unfold lRowsCombined
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact i.isLt)]
  simp [List.getElem_map, List.getElem_range]

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 114) (Fin 121) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 5
      (intMod1009 (labelZ 12 (repSpec r).i)) (intMod1009 (labelZ 3 (repSpec r).j))
      (tagModNat 12 (repSpec r).i) (tagModNat 3 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRowsCombined uCols
  · intro i
    rw [lRowsCombined_getD i]
    by_cases h_0 : i.val < 32
    ·
      simp only [show i.val < 32 by omega, ite_true]
      exact lOk_0 i (by omega) (by omega)
    ·
      by_cases h_1 : i.val < 64
      ·
        simp only [show ¬ (i.val < 32) by omega, ite_false, show i.val < 64 by omega, ite_true]
        exact lOk_1 i (by omega) (by omega)
      ·
        by_cases h_2 : i.val < 96
        ·
          simp only [show ¬ (i.val < 32) by omega, ite_false, show ¬ (i.val < 64) by omega, ite_false, show i.val < 96 by omega, ite_true]
          exact lOk_2 i (by omega) (by omega)
        ·
          simp only [show ¬ (i.val < 32) by omega, ite_false, show ¬ (i.val < 64) by omega, ite_false, show ¬ (i.val < 96) by omega, ite_false]
          exact lOk_3 i (by omega) (by omega)
  · exact uCols_ok
  · intro i j
    rw [lRowsCombined_getD i, ← ZMod.natCast_mod]
    by_cases h_0 : i.val < 32
    ·
      simp only [show i.val < 32 by omega, ite_true]
      exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_0 i (by omega) (by omega) j)
    ·
      by_cases h_1 : i.val < 64
      ·
        simp only [show ¬ (i.val < 32) by omega, ite_false, show i.val < 64 by omega, ite_true]
        exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_1 i (by omega) (by omega) j)
      ·
        by_cases h_2 : i.val < 96
        ·
          simp only [show ¬ (i.val < 32) by omega, ite_false, show ¬ (i.val < 64) by omega, ite_false, show i.val < 96 by omega, ite_true]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_2 i (by omega) (by omega) j)
        ·
          simp only [show ¬ (i.val < 32) by omega, ite_false, show ¬ (i.val < 64) by omega, ite_false, show ¬ (i.val < 96) by omega, ite_false]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_3 i (by omega) (by omega) j)

def system : MonomialSystem 12 3 4 1009 where
  n := 5
  N := 121
  R := 114
  free := 7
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
  W := 31
  hw := checkWeightLeN_sound 12 3 4 (31) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -9
  hi := 7
  exponent_bounds := checkExpBoundsN_sound 3 (-9) (7) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)


def poly3 : List Nat := [15, 0, 93, 0, 984, 0, 1005, 0, 992, 0, 839, 0, 8, 0, 456, 0, 226]
def poly3Rev : List Nat := [226, 0, 456, 0, 8, 0, 839, 0, 992, 0, 1005, 0, 984, 0, 93, 0, 15]
private theorem poly3_acc : topAccumN 3 4 colsList (-9) kernel3List topNat (List.replicate 17 0) = poly3 := by decide +kernel
theorem poly3_rev : poly3.reverse = poly3Rev := by decide +kernel
theorem value3_formula (a b : ZMod 1009) : system.value kernel3 a b = evalHomogFrom poly3 0 16 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel3List poly3 poly3_acc a b

end
end Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys1_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys1_M.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys1_M.value3_formula
