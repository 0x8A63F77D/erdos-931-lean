module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MKerProducts
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel3List : List Nat := [164, 60, 485, 956, 786, 165, 415, 913, 172, 874, 629, 417, 804, 96, 776, 892, 52, 136, 612, 926, 770, 732, 62, 479, 219, 318, 474, 675, 72, 281, 917, 787, 145, 886, 380, 490, 81, 157, 45, 351, 581, 288, 145, 796, 207, 785, 312, 472, 383, 646, 897, 317, 1001, 944, 390, 287, 201, 565, 898, 126, 148, 365, 88, 649, 858, 307, 228, 129, 562, 443, 403, 914, 837, 770, 49, 989, 483, 247, 862, 592, 735, 743, 19, 351, 126, 689, 159, 703, 361, 399, 432, 350, 742, 144, 162, 100, 157, 344, 978, 276, 615, 764, 980, 654, 213, 865, 365, 482, 765, 1001, 91, 747, 229, 943, 438, 183, 246, 492, 963, 652, 739, 689, 79, 391, 851, 22, 87, 652, 607, 124, 772, 738, 565, 201, 412, 0, 317, 811, 77, 478, 775, 141, 157, 144, 865, 851, 20, 537, 706, 923, 835, 985, 512, 243, 405, 592, 33, 237, 5, 125, 284, 626, 594, 943, 146, 383, 132, 488, 926, 918, 175, 307, 989, 843, 494, 231, 831, 82, 52, 209, 979, 841, 406, 25, 493, 547, 432, 787, 742, 294, 316, 954, 922, 0, 605, 902, 0, 0, 1, 0]
private theorem kernel3List_len : kernel3List.length = 200 := by decide +kernel
def kernel3 : Fin 200 → ZMod 1009 := fun i => (kernel3List.getD i.val 0 : ZMod 1009)
private def checkKerAt_3 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 21 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 21 rs.i) (tagModNat 3 rs.j) rs colsList kernel3List % 1009) 0
private theorem ker3_c0 : ((List.range 15).all fun off => checkKerAt_3 (0 + off)) = true :=
  kernelBlock0 3 (by decide)
private theorem ker3_c1 : ((List.range 15).all fun off => checkKerAt_3 (15 + off)) = true :=
  kernelBlock1 3 (by decide)
private theorem ker3_c2 : ((List.range 15).all fun off => checkKerAt_3 (30 + off)) = true :=
  kernelBlock2 3 (by decide)
private theorem ker3_c3 : ((List.range 15).all fun off => checkKerAt_3 (45 + off)) = true :=
  kernelBlock3 3 (by decide)
private theorem ker3_c4 : ((List.range 15).all fun off => checkKerAt_3 (60 + off)) = true :=
  kernelBlock4 3 (by decide)
private theorem ker3_c5 : ((List.range 15).all fun off => checkKerAt_3 (75 + off)) = true :=
  kernelBlock5 3 (by decide)
private theorem ker3_c6 : ((List.range 15).all fun off => checkKerAt_3 (90 + off)) = true :=
  kernelBlock6 3 (by decide)
private theorem ker3_c7 : ((List.range 15).all fun off => checkKerAt_3 (105 + off)) = true :=
  kernelBlock7 3 (by decide)
private theorem ker3_c8 : ((List.range 15).all fun off => checkKerAt_3 (120 + off)) = true :=
  kernelBlock8 3 (by decide)
private theorem ker3_c9 : ((List.range 15).all fun off => checkKerAt_3 (135 + off)) = true :=
  kernelBlock9 3 (by decide)
private theorem ker3_c10 : ((List.range 15).all fun off => checkKerAt_3 (150 + off)) = true :=
  kernelBlock10 3 (by decide)
private theorem ker3_c11 : ((List.range 15).all fun off => checkKerAt_3 (165 + off)) = true :=
  kernelBlock11 3 (by decide)
private theorem ker3_c12 : ((List.range 15).all fun off => checkKerAt_3 (180 + off)) = true :=
  kernelBlock12 3 (by decide)
theorem kernel3_ok : reduceMat 1009 rowMatrix *ᵥ kernel3 = 0 := by
  apply kernel_of_checkKernelSpec 21 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel3List kernel3List_len
  intro i
  have hok : checkKerAt_3 i.val = true := by
    by_cases h_0_12 : i.val < 105
    ·
      by_cases h_0_6 : i.val < 60
      ·
        by_cases h_0_3 : i.val < 30
        ·
          by_cases h_0_1 : i.val < 15
          ·
            have h := List.all_eq_true.mp ker3_c0 (i.val - 0) (List.mem_range.mpr (by omega))
            rw [show 0 + (i.val - 0) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker3_c1 (i.val - 15) (List.mem_range.mpr (by omega))
            rw [show 15 + (i.val - 15) = i.val by omega] at h
            exact h
        ·
          by_cases h_2_3 : i.val < 45
          ·
            have h := List.all_eq_true.mp ker3_c2 (i.val - 30) (List.mem_range.mpr (by omega))
            rw [show 30 + (i.val - 30) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker3_c3 (i.val - 45) (List.mem_range.mpr (by omega))
            rw [show 45 + (i.val - 45) = i.val by omega] at h
            exact h
      ·
        by_cases h_4_6 : i.val < 90
        ·
          by_cases h_4_5 : i.val < 75
          ·
            have h := List.all_eq_true.mp ker3_c4 (i.val - 60) (List.mem_range.mpr (by omega))
            rw [show 60 + (i.val - 60) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker3_c5 (i.val - 75) (List.mem_range.mpr (by omega))
            rw [show 75 + (i.val - 75) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker3_c6 (i.val - 90) (List.mem_range.mpr (by omega))
          rw [show 90 + (i.val - 90) = i.val by omega] at h
          exact h
    ·
      by_cases h_7_12 : i.val < 150
      ·
        by_cases h_7_9 : i.val < 135
        ·
          by_cases h_7_8 : i.val < 120
          ·
            have h := List.all_eq_true.mp ker3_c7 (i.val - 105) (List.mem_range.mpr (by omega))
            rw [show 105 + (i.val - 105) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker3_c8 (i.val - 120) (List.mem_range.mpr (by omega))
            rw [show 120 + (i.val - 120) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker3_c9 (i.val - 135) (List.mem_range.mpr (by omega))
          rw [show 135 + (i.val - 135) = i.val by omega] at h
          exact h
      ·
        by_cases h_10_12 : i.val < 180
        ·
          by_cases h_10_11 : i.val < 165
          ·
            have h := List.all_eq_true.mp ker3_c10 (i.val - 150) (List.mem_range.mpr (by omega))
            rw [show 150 + (i.val - 150) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker3_c11 (i.val - 165) (List.mem_range.mpr (by omega))
            rw [show 165 + (i.val - 165) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker3_c12 (i.val - 180) (List.mem_range.mpr (by omega))
          rw [show 180 + (i.val - 180) = i.val by omega] at h
          exact h
  unfold checkKerAt_3 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.kernel3_ok
