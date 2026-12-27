module
public import Erdos931.Integer.Parameters.K24L3D9.IntegerMultiK24L3D9S1PKerProducts
public import Erdos931.Integer.Parameters.K24L3D9.IntegerMultiK24L3D9S1PBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys1_P
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel0List : List Nat := [604, 613, 815, 850, 903, 891, 33, 588, 278, 250, 953, 245, 318, 229, 746, 159, 10, 212, 744, 540, 179, 403, 259, 984, 497, 628, 781, 392, 1, 86, 933, 690, 899, 637, 496, 833, 213, 632, 462, 150, 954, 522, 514, 192, 272, 863, 130, 127, 395, 295, 38, 327, 929, 322, 637, 147, 46, 957, 154, 502, 882, 156, 99, 545, 289, 667, 650, 332, 583, 300, 391, 661, 505, 391, 866, 681, 483, 888, 996, 664, 396, 796, 565, 3, 680, 834, 730, 334, 97, 630, 469, 301, 867, 143, 361, 150, 807, 98, 765, 918, 331, 872, 754, 934, 610, 365, 112, 29, 713, 790, 982, 991, 72, 262, 585, 165, 692, 358, 74, 489, 856, 21, 471, 919, 137, 531, 793, 199, 941, 958, 843, 203, 304, 726, 462, 21, 463, 211, 292, 610, 730, 613, 17, 46, 261, 618, 180, 745, 43, 872, 677, 723, 38, 524, 661, 998, 447, 4, 889, 401, 132, 778, 837, 139, 167, 0, 830, 254, 177, 239, 281, 728, 714, 54, 699, 672, 98, 463, 707, 889, 720, 236, 36, 559, 783, 471, 760, 268, 489, 529, 148, 438, 403, 787, 434, 785, 121, 639, 690, 460, 277, 361, 599, 217, 660, 649, 671, 16, 670, 223, 334, 551, 747, 203, 546, 143, 137, 505, 890, 305, 134, 272, 606, 89, 616, 435, 148, 676, 1]
private theorem kernel0List_len : kernel0List.length = 229 := by decide +kernel
def kernel0 : Fin 229 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private def checkKerAt_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 24 rs.i) (tagModNat 3 rs.j) rs colsList kernel0List % 1009) 0
private theorem ker0_c0 : ((List.range 15).all fun off => checkKerAt_0 (0 + off)) = true :=
  kernelBlock0 0 (by decide)
private theorem ker0_c1 : ((List.range 15).all fun off => checkKerAt_0 (15 + off)) = true :=
  kernelBlock1 0 (by decide)
private theorem ker0_c2 : ((List.range 15).all fun off => checkKerAt_0 (30 + off)) = true :=
  kernelBlock2 0 (by decide)
private theorem ker0_c3 : ((List.range 15).all fun off => checkKerAt_0 (45 + off)) = true :=
  kernelBlock3 0 (by decide)
private theorem ker0_c4 : ((List.range 15).all fun off => checkKerAt_0 (60 + off)) = true :=
  kernelBlock4 0 (by decide)
private theorem ker0_c5 : ((List.range 15).all fun off => checkKerAt_0 (75 + off)) = true :=
  kernelBlock5 0 (by decide)
private theorem ker0_c6 : ((List.range 15).all fun off => checkKerAt_0 (90 + off)) = true :=
  kernelBlock6 0 (by decide)
private theorem ker0_c7 : ((List.range 15).all fun off => checkKerAt_0 (105 + off)) = true :=
  kernelBlock7 0 (by decide)
private theorem ker0_c8 : ((List.range 15).all fun off => checkKerAt_0 (120 + off)) = true :=
  kernelBlock8 0 (by decide)
private theorem ker0_c9 : ((List.range 15).all fun off => checkKerAt_0 (135 + off)) = true :=
  kernelBlock9 0 (by decide)
private theorem ker0_c10 : ((List.range 15).all fun off => checkKerAt_0 (150 + off)) = true :=
  kernelBlock10 0 (by decide)
private theorem ker0_c11 : ((List.range 15).all fun off => checkKerAt_0 (165 + off)) = true :=
  kernelBlock11 0 (by decide)
private theorem ker0_c12 : ((List.range 15).all fun off => checkKerAt_0 (180 + off)) = true :=
  kernelBlock12 0 (by decide)
private theorem ker0_c13 : ((List.range 15).all fun off => checkKerAt_0 (195 + off)) = true :=
  kernelBlock13 0 (by decide)
private theorem ker0_c14 : ((List.range 15).all fun off => checkKerAt_0 (210 + off)) = true :=
  kernelBlock14 0 (by decide)
private theorem ker0_c15 : ((List.range 3).all fun off => checkKerAt_0 (225 + off)) = true :=
  kernelBlock15 0 (by decide)
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 24 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
  intro i
  have hok : checkKerAt_0 i.val = true := by
    by_cases h_0_15 : i.val < 120
    ·
      by_cases h_0_7 : i.val < 60
      ·
        by_cases h_0_3 : i.val < 30
        ·
          by_cases h_0_1 : i.val < 15
          ·
            have h := List.all_eq_true.mp ker0_c0 (i.val - 0) (List.mem_range.mpr (by omega))
            rw [show 0 + (i.val - 0) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker0_c1 (i.val - 15) (List.mem_range.mpr (by omega))
            rw [show 15 + (i.val - 15) = i.val by omega] at h
            exact h
        ·
          by_cases h_2_3 : i.val < 45
          ·
            have h := List.all_eq_true.mp ker0_c2 (i.val - 30) (List.mem_range.mpr (by omega))
            rw [show 30 + (i.val - 30) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker0_c3 (i.val - 45) (List.mem_range.mpr (by omega))
            rw [show 45 + (i.val - 45) = i.val by omega] at h
            exact h
      ·
        by_cases h_4_7 : i.val < 90
        ·
          by_cases h_4_5 : i.val < 75
          ·
            have h := List.all_eq_true.mp ker0_c4 (i.val - 60) (List.mem_range.mpr (by omega))
            rw [show 60 + (i.val - 60) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker0_c5 (i.val - 75) (List.mem_range.mpr (by omega))
            rw [show 75 + (i.val - 75) = i.val by omega] at h
            exact h
        ·
          by_cases h_6_7 : i.val < 105
          ·
            have h := List.all_eq_true.mp ker0_c6 (i.val - 90) (List.mem_range.mpr (by omega))
            rw [show 90 + (i.val - 90) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker0_c7 (i.val - 105) (List.mem_range.mpr (by omega))
            rw [show 105 + (i.val - 105) = i.val by omega] at h
            exact h
    ·
      by_cases h_8_15 : i.val < 180
      ·
        by_cases h_8_11 : i.val < 150
        ·
          by_cases h_8_9 : i.val < 135
          ·
            have h := List.all_eq_true.mp ker0_c8 (i.val - 120) (List.mem_range.mpr (by omega))
            rw [show 120 + (i.val - 120) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker0_c9 (i.val - 135) (List.mem_range.mpr (by omega))
            rw [show 135 + (i.val - 135) = i.val by omega] at h
            exact h
        ·
          by_cases h_10_11 : i.val < 165
          ·
            have h := List.all_eq_true.mp ker0_c10 (i.val - 150) (List.mem_range.mpr (by omega))
            rw [show 150 + (i.val - 150) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker0_c11 (i.val - 165) (List.mem_range.mpr (by omega))
            rw [show 165 + (i.val - 165) = i.val by omega] at h
            exact h
      ·
        by_cases h_12_15 : i.val < 210
        ·
          by_cases h_12_13 : i.val < 195
          ·
            have h := List.all_eq_true.mp ker0_c12 (i.val - 180) (List.mem_range.mpr (by omega))
            rw [show 180 + (i.val - 180) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker0_c13 (i.val - 195) (List.mem_range.mpr (by omega))
            rw [show 195 + (i.val - 195) = i.val by omega] at h
            exact h
        ·
          by_cases h_14_15 : i.val < 225
          ·
            have h := List.all_eq_true.mp ker0_c14 (i.val - 210) (List.mem_range.mpr (by omega))
            rw [show 210 + (i.val - 210) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker0_c15 (i.val - 225) (List.mem_range.mpr (by omega))
            rw [show 225 + (i.val - 225) = i.val by omega] at h
            exact h
  unfold checkKerAt_0 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys1_P

#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys1_P.kernel0_ok
