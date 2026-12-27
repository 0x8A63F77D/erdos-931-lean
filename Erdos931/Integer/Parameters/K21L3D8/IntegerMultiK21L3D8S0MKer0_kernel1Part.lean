module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MKerProducts
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel1List : List Nat := [817, 423, 80, 845, 752, 811, 635, 665, 254, 562, 324, 659, 403, 712, 940, 481, 395, 17, 27, 922, 880, 549, 335, 717, 833, 222, 760, 929, 971, 446, 608, 280, 204, 539, 1003, 443, 837, 441, 38, 856, 273, 535, 992, 839, 262, 321, 829, 818, 401, 782, 684, 463, 808, 156, 387, 202, 398, 411, 967, 427, 202, 686, 638, 499, 822, 34, 988, 522, 311, 560, 303, 929, 265, 938, 340, 989, 840, 365, 570, 308, 206, 601, 840, 875, 877, 507, 636, 354, 257, 612, 560, 545, 880, 826, 519, 845, 47, 654, 344, 470, 556, 534, 210, 796, 281, 120, 259, 948, 813, 857, 158, 614, 648, 276, 901, 284, 194, 185, 96, 1002, 393, 439, 871, 31, 374, 205, 550, 98, 815, 287, 973, 191, 443, 673, 794, 126, 232, 51, 446, 329, 253, 236, 51, 250, 598, 588, 556, 219, 485, 384, 533, 303, 375, 492, 513, 697, 780, 623, 136, 324, 614, 823, 468, 61, 875, 353, 272, 499, 274, 866, 648, 587, 215, 435, 20, 772, 733, 236, 962, 921, 560, 946, 139, 280, 863, 638, 317, 636, 462, 112, 690, 448, 724, 0, 566, 279, 1, 0, 0, 0]
private theorem kernel1List_len : kernel1List.length = 200 := by decide +kernel
def kernel1 : Fin 200 → ZMod 1009 := fun i => (kernel1List.getD i.val 0 : ZMod 1009)
private def checkKerAt_1 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 21 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 21 rs.i) (tagModNat 3 rs.j) rs colsList kernel1List % 1009) 0
private theorem ker1_c0 : ((List.range 15).all fun off => checkKerAt_1 (0 + off)) = true :=
  kernelBlock0 1 (by decide)
private theorem ker1_c1 : ((List.range 15).all fun off => checkKerAt_1 (15 + off)) = true :=
  kernelBlock1 1 (by decide)
private theorem ker1_c2 : ((List.range 15).all fun off => checkKerAt_1 (30 + off)) = true :=
  kernelBlock2 1 (by decide)
private theorem ker1_c3 : ((List.range 15).all fun off => checkKerAt_1 (45 + off)) = true :=
  kernelBlock3 1 (by decide)
private theorem ker1_c4 : ((List.range 15).all fun off => checkKerAt_1 (60 + off)) = true :=
  kernelBlock4 1 (by decide)
private theorem ker1_c5 : ((List.range 15).all fun off => checkKerAt_1 (75 + off)) = true :=
  kernelBlock5 1 (by decide)
private theorem ker1_c6 : ((List.range 15).all fun off => checkKerAt_1 (90 + off)) = true :=
  kernelBlock6 1 (by decide)
private theorem ker1_c7 : ((List.range 15).all fun off => checkKerAt_1 (105 + off)) = true :=
  kernelBlock7 1 (by decide)
private theorem ker1_c8 : ((List.range 15).all fun off => checkKerAt_1 (120 + off)) = true :=
  kernelBlock8 1 (by decide)
private theorem ker1_c9 : ((List.range 15).all fun off => checkKerAt_1 (135 + off)) = true :=
  kernelBlock9 1 (by decide)
private theorem ker1_c10 : ((List.range 15).all fun off => checkKerAt_1 (150 + off)) = true :=
  kernelBlock10 1 (by decide)
private theorem ker1_c11 : ((List.range 15).all fun off => checkKerAt_1 (165 + off)) = true :=
  kernelBlock11 1 (by decide)
private theorem ker1_c12 : ((List.range 15).all fun off => checkKerAt_1 (180 + off)) = true :=
  kernelBlock12 1 (by decide)
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1 = 0 := by
  apply kernel_of_checkKernelSpec 21 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel1List kernel1List_len
  intro i
  have hok : checkKerAt_1 i.val = true := by
    by_cases h_0_12 : i.val < 105
    ·
      by_cases h_0_6 : i.val < 60
      ·
        by_cases h_0_3 : i.val < 30
        ·
          by_cases h_0_1 : i.val < 15
          ·
            have h := List.all_eq_true.mp ker1_c0 (i.val - 0) (List.mem_range.mpr (by omega))
            rw [show 0 + (i.val - 0) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker1_c1 (i.val - 15) (List.mem_range.mpr (by omega))
            rw [show 15 + (i.val - 15) = i.val by omega] at h
            exact h
        ·
          by_cases h_2_3 : i.val < 45
          ·
            have h := List.all_eq_true.mp ker1_c2 (i.val - 30) (List.mem_range.mpr (by omega))
            rw [show 30 + (i.val - 30) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker1_c3 (i.val - 45) (List.mem_range.mpr (by omega))
            rw [show 45 + (i.val - 45) = i.val by omega] at h
            exact h
      ·
        by_cases h_4_6 : i.val < 90
        ·
          by_cases h_4_5 : i.val < 75
          ·
            have h := List.all_eq_true.mp ker1_c4 (i.val - 60) (List.mem_range.mpr (by omega))
            rw [show 60 + (i.val - 60) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker1_c5 (i.val - 75) (List.mem_range.mpr (by omega))
            rw [show 75 + (i.val - 75) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker1_c6 (i.val - 90) (List.mem_range.mpr (by omega))
          rw [show 90 + (i.val - 90) = i.val by omega] at h
          exact h
    ·
      by_cases h_7_12 : i.val < 150
      ·
        by_cases h_7_9 : i.val < 135
        ·
          by_cases h_7_8 : i.val < 120
          ·
            have h := List.all_eq_true.mp ker1_c7 (i.val - 105) (List.mem_range.mpr (by omega))
            rw [show 105 + (i.val - 105) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker1_c8 (i.val - 120) (List.mem_range.mpr (by omega))
            rw [show 120 + (i.val - 120) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker1_c9 (i.val - 135) (List.mem_range.mpr (by omega))
          rw [show 135 + (i.val - 135) = i.val by omega] at h
          exact h
      ·
        by_cases h_10_12 : i.val < 180
        ·
          by_cases h_10_11 : i.val < 165
          ·
            have h := List.all_eq_true.mp ker1_c10 (i.val - 150) (List.mem_range.mpr (by omega))
            rw [show 150 + (i.val - 150) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker1_c11 (i.val - 165) (List.mem_range.mpr (by omega))
            rw [show 165 + (i.val - 165) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker1_c12 (i.val - 180) (List.mem_range.mpr (by omega))
          rw [show 180 + (i.val - 180) = i.val by omega] at h
          exact h
  unfold checkKerAt_1 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.kernel1_ok
