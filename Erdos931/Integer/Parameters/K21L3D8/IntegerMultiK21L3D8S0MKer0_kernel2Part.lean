module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MKerProducts
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel2List : List Nat := [828, 459, 648, 393, 816, 226, 906, 629, 170, 683, 259, 391, 662, 607, 363, 417, 639, 521, 679, 898, 470, 700, 85, 346, 709, 695, 132, 692, 324, 622, 589, 337, 251, 686, 69, 754, 666, 526, 922, 65, 797, 969, 769, 768, 586, 880, 48, 573, 500, 305, 713, 509, 201, 630, 149, 444, 362, 414, 64, 629, 243, 847, 148, 321, 30, 967, 160, 810, 171, 181, 794, 769, 190, 61, 607, 328, 739, 919, 223, 944, 710, 276, 79, 341, 15, 40, 870, 391, 363, 796, 538, 198, 382, 48, 624, 260, 941, 519, 246, 33, 704, 426, 271, 680, 638, 9, 82, 623, 677, 102, 228, 934, 643, 512, 182, 501, 604, 538, 712, 882, 676, 872, 285, 329, 542, 417, 37, 186, 81, 253, 632, 834, 898, 514, 241, 289, 877, 103, 503, 455, 415, 425, 215, 144, 389, 300, 59, 483, 62, 73, 819, 984, 418, 981, 3, 640, 976, 4, 925, 953, 687, 400, 691, 487, 389, 66, 269, 300, 287, 5, 523, 739, 133, 916, 59, 946, 570, 874, 846, 40, 469, 78, 696, 739, 811, 301, 10, 690, 288, 435, 610, 135, 824, 0, 739, 459, 0, 1, 0, 0]
private theorem kernel2List_len : kernel2List.length = 200 := by decide +kernel
def kernel2 : Fin 200 → ZMod 1009 := fun i => (kernel2List.getD i.val 0 : ZMod 1009)
private def checkKerAt_2 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 21 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 21 rs.i) (tagModNat 3 rs.j) rs colsList kernel2List % 1009) 0
private theorem ker2_c0 : ((List.range 15).all fun off => checkKerAt_2 (0 + off)) = true :=
  kernelBlock0 2 (by decide)
private theorem ker2_c1 : ((List.range 15).all fun off => checkKerAt_2 (15 + off)) = true :=
  kernelBlock1 2 (by decide)
private theorem ker2_c2 : ((List.range 15).all fun off => checkKerAt_2 (30 + off)) = true :=
  kernelBlock2 2 (by decide)
private theorem ker2_c3 : ((List.range 15).all fun off => checkKerAt_2 (45 + off)) = true :=
  kernelBlock3 2 (by decide)
private theorem ker2_c4 : ((List.range 15).all fun off => checkKerAt_2 (60 + off)) = true :=
  kernelBlock4 2 (by decide)
private theorem ker2_c5 : ((List.range 15).all fun off => checkKerAt_2 (75 + off)) = true :=
  kernelBlock5 2 (by decide)
private theorem ker2_c6 : ((List.range 15).all fun off => checkKerAt_2 (90 + off)) = true :=
  kernelBlock6 2 (by decide)
private theorem ker2_c7 : ((List.range 15).all fun off => checkKerAt_2 (105 + off)) = true :=
  kernelBlock7 2 (by decide)
private theorem ker2_c8 : ((List.range 15).all fun off => checkKerAt_2 (120 + off)) = true :=
  kernelBlock8 2 (by decide)
private theorem ker2_c9 : ((List.range 15).all fun off => checkKerAt_2 (135 + off)) = true :=
  kernelBlock9 2 (by decide)
private theorem ker2_c10 : ((List.range 15).all fun off => checkKerAt_2 (150 + off)) = true :=
  kernelBlock10 2 (by decide)
private theorem ker2_c11 : ((List.range 15).all fun off => checkKerAt_2 (165 + off)) = true :=
  kernelBlock11 2 (by decide)
private theorem ker2_c12 : ((List.range 15).all fun off => checkKerAt_2 (180 + off)) = true :=
  kernelBlock12 2 (by decide)
theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2 = 0 := by
  apply kernel_of_checkKernelSpec 21 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel2List kernel2List_len
  intro i
  have hok : checkKerAt_2 i.val = true := by
    by_cases h_0_12 : i.val < 105
    ·
      by_cases h_0_6 : i.val < 60
      ·
        by_cases h_0_3 : i.val < 30
        ·
          by_cases h_0_1 : i.val < 15
          ·
            have h := List.all_eq_true.mp ker2_c0 (i.val - 0) (List.mem_range.mpr (by omega))
            rw [show 0 + (i.val - 0) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker2_c1 (i.val - 15) (List.mem_range.mpr (by omega))
            rw [show 15 + (i.val - 15) = i.val by omega] at h
            exact h
        ·
          by_cases h_2_3 : i.val < 45
          ·
            have h := List.all_eq_true.mp ker2_c2 (i.val - 30) (List.mem_range.mpr (by omega))
            rw [show 30 + (i.val - 30) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker2_c3 (i.val - 45) (List.mem_range.mpr (by omega))
            rw [show 45 + (i.val - 45) = i.val by omega] at h
            exact h
      ·
        by_cases h_4_6 : i.val < 90
        ·
          by_cases h_4_5 : i.val < 75
          ·
            have h := List.all_eq_true.mp ker2_c4 (i.val - 60) (List.mem_range.mpr (by omega))
            rw [show 60 + (i.val - 60) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker2_c5 (i.val - 75) (List.mem_range.mpr (by omega))
            rw [show 75 + (i.val - 75) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker2_c6 (i.val - 90) (List.mem_range.mpr (by omega))
          rw [show 90 + (i.val - 90) = i.val by omega] at h
          exact h
    ·
      by_cases h_7_12 : i.val < 150
      ·
        by_cases h_7_9 : i.val < 135
        ·
          by_cases h_7_8 : i.val < 120
          ·
            have h := List.all_eq_true.mp ker2_c7 (i.val - 105) (List.mem_range.mpr (by omega))
            rw [show 105 + (i.val - 105) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker2_c8 (i.val - 120) (List.mem_range.mpr (by omega))
            rw [show 120 + (i.val - 120) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker2_c9 (i.val - 135) (List.mem_range.mpr (by omega))
          rw [show 135 + (i.val - 135) = i.val by omega] at h
          exact h
      ·
        by_cases h_10_12 : i.val < 180
        ·
          by_cases h_10_11 : i.val < 165
          ·
            have h := List.all_eq_true.mp ker2_c10 (i.val - 150) (List.mem_range.mpr (by omega))
            rw [show 150 + (i.val - 150) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker2_c11 (i.val - 165) (List.mem_range.mpr (by omega))
            rw [show 165 + (i.val - 165) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker2_c12 (i.val - 180) (List.mem_range.mpr (by omega))
          rw [show 180 + (i.val - 180) = i.val by omega] at h
          exact h
  unfold checkKerAt_2 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.kernel2_ok
