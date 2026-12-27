module
public import Erdos931.Integer.Parameters.K7L4D2.IntegerMultiK7L4D2S1ELU0
public import Erdos931.Integer.Parameters.K7L4D2.IntegerMultiK7L4D2S1ELU1
public import Erdos931.Integer.Parameters.K7L4D2.IntegerMultiK7L4D2S1ELU2
public import Erdos931.Integer.Parameters.K7L4D2.IntegerMultiK7L4D2S1ELU3
public import Erdos931.Integer.Parameters.K7L4D2.IntegerMultiK7L4D2S1EKer0
public import Erdos931.Integer.Parameters.K7L4D2.IntegerMultiK7L4D2S1EKer1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def lRowsCombined : List (List (Nat × Nat)) := (List.range 98).map fun i =>
  if i < 32 then lRows_0.getD (i - 0) [] else
  if i < 64 then lRows_1.getD (i - 32) [] else
  if i < 96 then lRows_2.getD (i - 64) [] else
  lRows_3.getD (i - 96) []

private theorem lRowsCombined_getD (i : Fin 98) :
    lRowsCombined.getD i.val [] =
      if i.val < 32 then lRows_0.getD (i.val - 0) [] else
      if i.val < 64 then lRows_1.getD (i.val - 32) [] else
      if i.val < 96 then lRows_2.getD (i.val - 64) [] else
      lRows_3.getD (i.val - 96) [] := by
  unfold lRowsCombined
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact i.isLt)]
  simp [List.getElem_map, List.getElem_range]

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 98) (Fin 108) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 5
      (intMod1009 (labelZ 7 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
      (tagModNat 7 (repSpec r).i) (tagModNat 4 (repSpec r).j)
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

def system : MonomialSystem 7 4 2 1009 where
  n := 5
  N := 108
  R := 98
  free := 10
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
  W := 15
  hw := checkWeightLeN_sound 7 4 2 (15) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -14
  hi := 6
  exponent_bounds := checkExpBoundsN_sound 4 (-14) (6) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)


def poly4 : List Nat := [32, 0, 215, 0, 477, 0, 644, 0, 330, 0, 911, 0, 422, 0, 244, 0, 203, 0, 455, 0, 0]
def poly4Rev : List Nat := [0, 0, 455, 0, 203, 0, 244, 0, 422, 0, 911, 0, 330, 0, 644, 0, 477, 0, 215, 0, 32]
private theorem poly4_acc : topAccumN 4 2 colsList (-14) kernel4List topNat (List.replicate 21 0) = poly4 := by decide +kernel
theorem poly4_rev : poly4.reverse = poly4Rev := by decide +kernel
theorem value4_formula (a b : ZMod 1009) : system.value kernel4 a b = evalHomogFrom poly4 0 20 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel4List poly4 poly4_acc a b

end
end Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E

#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E.value4_formula
