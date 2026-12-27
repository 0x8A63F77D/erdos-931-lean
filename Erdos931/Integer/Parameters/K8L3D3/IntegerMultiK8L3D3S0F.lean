module
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FLU0
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FLU1
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FLU2
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FLU3
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FLU4
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FLU5
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FLU6
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FLU7
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FLU8
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FKer0
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FKer1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def lRowsCombined : List (List (Nat × Nat)) := (List.range 156).map fun i =>
  if i < 119 then
    if i < 87 then
      if i < 64 then
        if i < 32 then
          lRows_0.getD (i - 0) []
        else
          lRows_1.getD (i - 32) []
      else
        lRows_2.getD (i - 64) []
    else
      if i < 106 then
        lRows_3.getD (i - 87) []
      else
        lRows_4.getD (i - 106) []
  else
    if i < 140 then
      if i < 131 then
        lRows_5.getD (i - 119) []
      else
        lRows_6.getD (i - 131) []
    else
      if i < 153 then
        lRows_7.getD (i - 140) []
      else
        lRows_8.getD (i - 153) []

private theorem lRowsCombined_getD (i : Fin 156) :
    lRowsCombined.getD i.val [] =
      if i.val < 119 then
        if i.val < 87 then
          if i.val < 64 then
            if i.val < 32 then
              lRows_0.getD (i.val - 0) []
            else
              lRows_1.getD (i.val - 32) []
          else
            lRows_2.getD (i.val - 64) []
        else
          if i.val < 106 then
            lRows_3.getD (i.val - 87) []
          else
            lRows_4.getD (i.val - 106) []
      else
        if i.val < 140 then
          if i.val < 131 then
            lRows_5.getD (i.val - 119) []
          else
            lRows_6.getD (i.val - 131) []
        else
          if i.val < 153 then
            lRows_7.getD (i.val - 140) []
          else
            lRows_8.getD (i.val - 153) [] := by
  unfold lRowsCombined
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact i.isLt)]
  simp [List.getElem_map, List.getElem_range]

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 156) (Fin 162) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 7
      (intMod1009 (labelZ 8 (repSpec r).i)) (intMod1009 (labelZ 3 (repSpec r).j))
      (tagModNat 8 (repSpec r).i) (tagModNat 3 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRowsCombined uCols
  · intro i
    rw [lRowsCombined_getD i]
    by_cases h_0_8 : i.val < 119
    · rw [ite_eq_left h_0_8]
      by_cases h_0_4 : i.val < 87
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
        by_cases h_3_4 : i.val < 106
        · rw [ite_eq_left h_3_4]
          exact lOk_3 i (by omega) (by omega)
        · rw [ite_eq_right h_3_4]
          exact lOk_4 i (by omega) (by omega)
    · rw [ite_eq_right h_0_8]
      by_cases h_5_8 : i.val < 140
      · rw [ite_eq_left h_5_8]
        by_cases h_5_6 : i.val < 131
        · rw [ite_eq_left h_5_6]
          exact lOk_5 i (by omega) (by omega)
        · rw [ite_eq_right h_5_6]
          exact lOk_6 i (by omega) (by omega)
      · rw [ite_eq_right h_5_8]
        by_cases h_7_8 : i.val < 153
        · rw [ite_eq_left h_7_8]
          exact lOk_7 i (by omega) (by omega)
        · rw [ite_eq_right h_7_8]
          exact lOk_8 i (by omega) (by omega)
  · exact uCols_ok
  · intro i j
    rw [lRowsCombined_getD i, ← ZMod.natCast_mod]
    by_cases h_0_8 : i.val < 119
    · rw [ite_eq_left h_0_8]
      by_cases h_0_4 : i.val < 87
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
        by_cases h_3_4 : i.val < 106
        · rw [ite_eq_left h_3_4]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_3 i (by omega) (by omega) j)
        · rw [ite_eq_right h_3_4]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_4 i (by omega) (by omega) j)
    · rw [ite_eq_right h_0_8]
      by_cases h_5_8 : i.val < 140
      · rw [ite_eq_left h_5_8]
        by_cases h_5_6 : i.val < 131
        · rw [ite_eq_left h_5_6]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_5 i (by omega) (by omega) j)
        · rw [ite_eq_right h_5_6]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_6 i (by omega) (by omega) j)
      · rw [ite_eq_right h_5_8]
        by_cases h_7_8 : i.val < 153
        · rw [ite_eq_left h_7_8]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_7 i (by omega) (by omega) j)
        · rw [ite_eq_right h_7_8]
          exact congrArg (fun m : ℕ => (m : ZMod 1009)) (luOk_8 i (by omega) (by omega) j)

def system : MonomialSystem 8 3 3 1009 where
  n := 7
  N := 162
  R := 156
  free := 6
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
  W := 24
  hw := checkWeightLeN_sound 8 3 3 (24) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -13
  hi := 7
  exponent_bounds := checkExpBoundsN_sound 3 (-13) (7) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)


def poly0 : List Nat := [338, 0, 859, 0, 30, 0, 482, 0, 695, 0, 531, 0, 644, 0, 548, 0, 317, 0, 497, 0, 498]
def poly0Rev : List Nat := [498, 0, 497, 0, 317, 0, 548, 0, 644, 0, 531, 0, 695, 0, 482, 0, 30, 0, 859, 0, 338]
private theorem poly0_acc : topAccumN 3 3 colsList (-13) kernel0List topNat (List.replicate 21 0) = poly0 := by decide +kernel
theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 20 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b

end
end Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F

#print axioms Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F.value0_formula
