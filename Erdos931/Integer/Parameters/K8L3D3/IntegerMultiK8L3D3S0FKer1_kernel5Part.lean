module
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FKerProducts
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel5List : List Nat := [514, 906, 306, 10, 439, 311, 660, 732, 325, 615, 26, 46, 638, 445, 709, 320, 938, 302, 661, 518, 509, 727, 46, 261, 375, 420, 591, 478, 675, 178, 368, 36, 956, 336, 607, 854, 543, 158, 97, 223, 118, 447, 337, 226, 245, 384, 643, 528, 250, 380, 908, 644, 103, 403, 556, 968, 453, 119, 446, 246, 503, 863, 552, 534, 471, 85, 441, 24, 804, 963, 866, 245, 201, 690, 293, 593, 376, 262, 448, 787, 431, 782, 770, 553, 570, 603, 412, 426, 308, 763, 322, 383, 837, 514, 695, 595, 380, 846, 887, 503, 1002, 658, 199, 375, 347, 119, 361, 25, 511, 486, 470, 166, 16, 829, 842, 605, 106, 457, 107, 277, 741, 313, 550, 49, 789, 297, 520, 55, 48, 42, 437, 219, 268, 665, 355, 445, 42, 194, 109, 669, 305, 7, 128, 723, 440, 446, 432, 780, 290, 604, 823, 992, 886, 576, 267, 205, 0, 0, 0, 0, 0, 1]
private theorem kernel5List_len : kernel5List.length = 162 := by decide +kernel
def kernel5 : Fin 162 → ZMod 1009 := fun i => (kernel5List.getD i.val 0 : ZMod 1009)
private def checkKerAt_5 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 8 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 8 rs.i) (tagModNat 3 rs.j) rs colsList kernel5List % 1009) 0
private theorem ker5_c0 : ((List.range 15).all fun off => checkKerAt_5 (0 + off)) = true :=
  kernelBlock0 5 (by decide)
private theorem ker5_c1 : ((List.range 15).all fun off => checkKerAt_5 (15 + off)) = true :=
  kernelBlock1 5 (by decide)
private theorem ker5_c2 : ((List.range 15).all fun off => checkKerAt_5 (30 + off)) = true :=
  kernelBlock2 5 (by decide)
private theorem ker5_c3 : ((List.range 15).all fun off => checkKerAt_5 (45 + off)) = true :=
  kernelBlock3 5 (by decide)
private theorem ker5_c4 : ((List.range 15).all fun off => checkKerAt_5 (60 + off)) = true :=
  kernelBlock4 5 (by decide)
private theorem ker5_c5 : ((List.range 15).all fun off => checkKerAt_5 (75 + off)) = true :=
  kernelBlock5 5 (by decide)
private theorem ker5_c6 : ((List.range 15).all fun off => checkKerAt_5 (90 + off)) = true :=
  kernelBlock6 5 (by decide)
private theorem ker5_c7 : ((List.range 15).all fun off => checkKerAt_5 (105 + off)) = true :=
  kernelBlock7 5 (by decide)
private theorem ker5_c8 : ((List.range 15).all fun off => checkKerAt_5 (120 + off)) = true :=
  kernelBlock8 5 (by decide)
private theorem ker5_c9 : ((List.range 15).all fun off => checkKerAt_5 (135 + off)) = true :=
  kernelBlock9 5 (by decide)
private theorem ker5_c10 : ((List.range 6).all fun off => checkKerAt_5 (150 + off)) = true :=
  kernelBlock10 5 (by decide)
theorem kernel5_ok : reduceMat 1009 rowMatrix *ᵥ kernel5 = 0 := by
  apply kernel_of_checkKernelSpec 8 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel5List kernel5List_len
  intro i
  have hok : checkKerAt_5 i.val = true := by
    by_cases h_0_10 : i.val < 90
    ·
      by_cases h_0_5 : i.val < 45
      ·
        by_cases h_0_2 : i.val < 30
        ·
          by_cases h_0_1 : i.val < 15
          ·
            have h := List.all_eq_true.mp ker5_c0 (i.val - 0) (List.mem_range.mpr (by omega))
            rw [show 0 + (i.val - 0) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker5_c1 (i.val - 15) (List.mem_range.mpr (by omega))
            rw [show 15 + (i.val - 15) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker5_c2 (i.val - 30) (List.mem_range.mpr (by omega))
          rw [show 30 + (i.val - 30) = i.val by omega] at h
          exact h
      ·
        by_cases h_3_5 : i.val < 75
        ·
          by_cases h_3_4 : i.val < 60
          ·
            have h := List.all_eq_true.mp ker5_c3 (i.val - 45) (List.mem_range.mpr (by omega))
            rw [show 45 + (i.val - 45) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker5_c4 (i.val - 60) (List.mem_range.mpr (by omega))
            rw [show 60 + (i.val - 60) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker5_c5 (i.val - 75) (List.mem_range.mpr (by omega))
          rw [show 75 + (i.val - 75) = i.val by omega] at h
          exact h
    ·
      by_cases h_6_10 : i.val < 135
      ·
        by_cases h_6_8 : i.val < 120
        ·
          by_cases h_6_7 : i.val < 105
          ·
            have h := List.all_eq_true.mp ker5_c6 (i.val - 90) (List.mem_range.mpr (by omega))
            rw [show 90 + (i.val - 90) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker5_c7 (i.val - 105) (List.mem_range.mpr (by omega))
            rw [show 105 + (i.val - 105) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker5_c8 (i.val - 120) (List.mem_range.mpr (by omega))
          rw [show 120 + (i.val - 120) = i.val by omega] at h
          exact h
      ·
        by_cases h_9_10 : i.val < 150
        ·
          have h := List.all_eq_true.mp ker5_c9 (i.val - 135) (List.mem_range.mpr (by omega))
          rw [show 135 + (i.val - 135) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker5_c10 (i.val - 150) (List.mem_range.mpr (by omega))
          rw [show 150 + (i.val - 150) = i.val by omega] at h
          exact h
  unfold checkKerAt_5 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F

#print axioms Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F.kernel5_ok
