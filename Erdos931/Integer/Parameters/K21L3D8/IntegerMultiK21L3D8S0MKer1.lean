module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MKerProducts
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel4List : List Nat := [13, 519, 678, 882, 916, 162, 961, 683, 574, 329, 939, 169, 3, 737, 481, 687, 112, 413, 517, 955, 70, 5, 894, 605, 442, 936, 445, 511, 246, 596, 703, 359, 659, 617, 662, 244, 593, 894, 114, 675, 664, 966, 370, 675, 191, 760, 527, 527, 114, 848, 497, 92, 250, 969, 406, 877, 611, 711, 60, 343, 92, 433, 504, 268, 586, 161, 749, 934, 797, 260, 226, 410, 589, 256, 765, 582, 730, 549, 897, 775, 751, 961, 324, 981, 125, 882, 773, 228, 146, 206, 922, 41, 398, 63, 752, 654, 507, 717, 86, 978, 384, 801, 385, 687, 653, 949, 620, 277, 358, 405, 564, 1008, 8, 908, 903, 118, 494, 222, 709, 338, 691, 1006, 11, 277, 102, 167, 831, 553, 5, 641, 899, 769, 834, 619, 906, 40, 123, 815, 866, 141, 519, 971, 1, 125, 65, 888, 230, 3, 772, 766, 1001, 198, 97, 410, 76, 558, 79, 811, 848, 648, 397, 558, 34, 218, 824, 715, 155, 921, 22, 58, 917, 412, 857, 76, 949, 785, 944, 634, 833, 559, 778, 346, 942, 58, 824, 171, 691, 472, 52, 749, 295, 532, 440, 0, 703, 206, 0, 0, 0, 1]
private theorem kernel4List_len : kernel4List.length = 200 := by decide +kernel
def kernel4 : Fin 200 → ZMod 1009 := fun i => (kernel4List.getD i.val 0 : ZMod 1009)
private def checkKerAt_4 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 21 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 21 rs.i) (tagModNat 3 rs.j) rs colsList kernel4List % 1009) 0
private theorem ker4_c0 : ((List.range 15).all fun off => checkKerAt_4 (0 + off)) = true :=
  kernelBlock0 4 (by decide)
private theorem ker4_c1 : ((List.range 15).all fun off => checkKerAt_4 (15 + off)) = true :=
  kernelBlock1 4 (by decide)
private theorem ker4_c2 : ((List.range 15).all fun off => checkKerAt_4 (30 + off)) = true :=
  kernelBlock2 4 (by decide)
private theorem ker4_c3 : ((List.range 15).all fun off => checkKerAt_4 (45 + off)) = true :=
  kernelBlock3 4 (by decide)
private theorem ker4_c4 : ((List.range 15).all fun off => checkKerAt_4 (60 + off)) = true :=
  kernelBlock4 4 (by decide)
private theorem ker4_c5 : ((List.range 15).all fun off => checkKerAt_4 (75 + off)) = true :=
  kernelBlock5 4 (by decide)
private theorem ker4_c6 : ((List.range 15).all fun off => checkKerAt_4 (90 + off)) = true :=
  kernelBlock6 4 (by decide)
private theorem ker4_c7 : ((List.range 15).all fun off => checkKerAt_4 (105 + off)) = true :=
  kernelBlock7 4 (by decide)
private theorem ker4_c8 : ((List.range 15).all fun off => checkKerAt_4 (120 + off)) = true :=
  kernelBlock8 4 (by decide)
private theorem ker4_c9 : ((List.range 15).all fun off => checkKerAt_4 (135 + off)) = true :=
  kernelBlock9 4 (by decide)
private theorem ker4_c10 : ((List.range 15).all fun off => checkKerAt_4 (150 + off)) = true :=
  kernelBlock10 4 (by decide)
private theorem ker4_c11 : ((List.range 15).all fun off => checkKerAt_4 (165 + off)) = true :=
  kernelBlock11 4 (by decide)
private theorem ker4_c12 : ((List.range 15).all fun off => checkKerAt_4 (180 + off)) = true :=
  kernelBlock12 4 (by decide)
theorem kernel4_ok : reduceMat 1009 rowMatrix *ᵥ kernel4 = 0 := by
  apply kernel_of_checkKernelSpec 21 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel4List kernel4List_len
  intro i
  have hok : checkKerAt_4 i.val = true := by
    by_cases h_0_12 : i.val < 105
    ·
      by_cases h_0_6 : i.val < 60
      ·
        by_cases h_0_3 : i.val < 30
        ·
          by_cases h_0_1 : i.val < 15
          ·
            have h := List.all_eq_true.mp ker4_c0 (i.val - 0) (List.mem_range.mpr (by omega))
            rw [show 0 + (i.val - 0) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker4_c1 (i.val - 15) (List.mem_range.mpr (by omega))
            rw [show 15 + (i.val - 15) = i.val by omega] at h
            exact h
        ·
          by_cases h_2_3 : i.val < 45
          ·
            have h := List.all_eq_true.mp ker4_c2 (i.val - 30) (List.mem_range.mpr (by omega))
            rw [show 30 + (i.val - 30) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker4_c3 (i.val - 45) (List.mem_range.mpr (by omega))
            rw [show 45 + (i.val - 45) = i.val by omega] at h
            exact h
      ·
        by_cases h_4_6 : i.val < 90
        ·
          by_cases h_4_5 : i.val < 75
          ·
            have h := List.all_eq_true.mp ker4_c4 (i.val - 60) (List.mem_range.mpr (by omega))
            rw [show 60 + (i.val - 60) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker4_c5 (i.val - 75) (List.mem_range.mpr (by omega))
            rw [show 75 + (i.val - 75) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker4_c6 (i.val - 90) (List.mem_range.mpr (by omega))
          rw [show 90 + (i.val - 90) = i.val by omega] at h
          exact h
    ·
      by_cases h_7_12 : i.val < 150
      ·
        by_cases h_7_9 : i.val < 135
        ·
          by_cases h_7_8 : i.val < 120
          ·
            have h := List.all_eq_true.mp ker4_c7 (i.val - 105) (List.mem_range.mpr (by omega))
            rw [show 105 + (i.val - 105) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker4_c8 (i.val - 120) (List.mem_range.mpr (by omega))
            rw [show 120 + (i.val - 120) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker4_c9 (i.val - 135) (List.mem_range.mpr (by omega))
          rw [show 135 + (i.val - 135) = i.val by omega] at h
          exact h
      ·
        by_cases h_10_12 : i.val < 180
        ·
          by_cases h_10_11 : i.val < 165
          ·
            have h := List.all_eq_true.mp ker4_c10 (i.val - 150) (List.mem_range.mpr (by omega))
            rw [show 150 + (i.val - 150) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker4_c11 (i.val - 165) (List.mem_range.mpr (by omega))
            rw [show 165 + (i.val - 165) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker4_c12 (i.val - 180) (List.mem_range.mpr (by omega))
          rw [show 180 + (i.val - 180) = i.val by omega] at h
          exact h
  unfold checkKerAt_4 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.kernel4_ok
