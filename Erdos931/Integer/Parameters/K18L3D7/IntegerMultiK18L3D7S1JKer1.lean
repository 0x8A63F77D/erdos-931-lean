module
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S1JKerProducts
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S1JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys1_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel5List : List Nat := [349, 675, 178, 650, 551, 408, 482, 280, 985, 75, 194, 420, 203, 814, 458, 537, 496, 840, 124, 520, 848, 244, 656, 42, 994, 916, 148, 2, 343, 186, 887, 629, 808, 851, 674, 716, 648, 977, 60, 524, 878, 69, 451, 426, 75, 997, 172, 196, 867, 69, 100, 101, 984, 724, 884, 156, 558, 1001, 366, 167, 941, 106, 136, 648, 660, 470, 354, 132, 648, 295, 331, 671, 717, 871, 866, 791, 725, 33, 357, 785, 934, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
private theorem kernel5List_len : kernel5List.length = 91 := by decide +kernel
def kernel5 : Fin 91 → ZMod 1009 := fun i => (kernel5List.getD i.val 0 : ZMod 1009)
private def checkKerAt_5 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 18 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 18 rs.i) (tagModNat 3 rs.j) rs colsList kernel5List % 1009) 0
private theorem ker5_c0 : ((List.range 20).all fun off => checkKerAt_5 (0 + off)) = true :=
  kernelBlock0 5 (by decide)
private theorem ker5_c1 : ((List.range 20).all fun off => checkKerAt_5 (20 + off)) = true :=
  kernelBlock1 5 (by decide)
private theorem ker5_c2 : ((List.range 20).all fun off => checkKerAt_5 (40 + off)) = true :=
  kernelBlock2 5 (by decide)
private theorem ker5_c3 : ((List.range 20).all fun off => checkKerAt_5 (60 + off)) = true :=
  kernelBlock3 5 (by decide)
private theorem ker5_c4 : ((List.range 1).all fun off => checkKerAt_5 (80 + off)) = true :=
  kernelBlock4 5 (by decide)
theorem kernel5_ok : reduceMat 1009 rowMatrix *ᵥ kernel5 = 0 := by
  apply kernel_of_checkKernelSpec 18 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel5List kernel5List_len
  intro i
  have hok : checkKerAt_5 i.val = true := by
    by_cases h_0_4 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker5_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker5_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker5_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_4 : i.val < 80
      ·
        have h := List.all_eq_true.mp ker5_c3 (i.val - 60) (List.mem_range.mpr (by omega))
        rw [show 60 + (i.val - 60) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp ker5_c4 (i.val - 80) (List.mem_range.mpr (by omega))
        rw [show 80 + (i.val - 80) = i.val by omega] at h
        exact h
  unfold checkKerAt_5 at hok
  exact Nat.beq_eq.mp hok

def kernel6List : List Nat := [73, 148, 644, 962, 825, 629, 362, 346, 729, 372, 212, 109, 654, 822, 866, 244, 624, 871, 717, 980, 332, 731, 710, 738, 279, 903, 246, 7, 359, 701, 945, 400, 208, 68, 103, 38, 798, 552, 772, 987, 2, 341, 204, 679, 34, 999, 952, 1002, 640, 665, 75, 253, 23, 465, 820, 89, 878, 225, 156, 751, 506, 375, 230, 899, 143, 957, 1004, 996, 480, 185, 777, 780, 564, 501, 480, 96, 954, 989, 128, 854, 858, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
private theorem kernel6List_len : kernel6List.length = 91 := by decide +kernel
def kernel6 : Fin 91 → ZMod 1009 := fun i => (kernel6List.getD i.val 0 : ZMod 1009)
private def checkKerAt_6 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 18 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 18 rs.i) (tagModNat 3 rs.j) rs colsList kernel6List % 1009) 0
private theorem ker6_c0 : ((List.range 20).all fun off => checkKerAt_6 (0 + off)) = true :=
  kernelBlock0 6 (by decide)
private theorem ker6_c1 : ((List.range 20).all fun off => checkKerAt_6 (20 + off)) = true :=
  kernelBlock1 6 (by decide)
private theorem ker6_c2 : ((List.range 20).all fun off => checkKerAt_6 (40 + off)) = true :=
  kernelBlock2 6 (by decide)
private theorem ker6_c3 : ((List.range 20).all fun off => checkKerAt_6 (60 + off)) = true :=
  kernelBlock3 6 (by decide)
private theorem ker6_c4 : ((List.range 1).all fun off => checkKerAt_6 (80 + off)) = true :=
  kernelBlock4 6 (by decide)
theorem kernel6_ok : reduceMat 1009 rowMatrix *ᵥ kernel6 = 0 := by
  apply kernel_of_checkKernelSpec 18 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel6List kernel6List_len
  intro i
  have hok : checkKerAt_6 i.val = true := by
    by_cases h_0_4 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker6_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker6_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker6_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_4 : i.val < 80
      ·
        have h := List.all_eq_true.mp ker6_c3 (i.val - 60) (List.mem_range.mpr (by omega))
        rw [show 60 + (i.val - 60) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp ker6_c4 (i.val - 80) (List.mem_range.mpr (by omega))
        rw [show 80 + (i.val - 80) = i.val by omega] at h
        exact h
  unfold checkKerAt_6 at hok
  exact Nat.beq_eq.mp hok

def kernel7List : List Nat := [858, 832, 455, 708, 179, 313, 320, 59, 73, 957, 111, 937, 451, 389, 30, 255, 77, 411, 405, 65, 847, 375, 62, 989, 951, 71, 487, 150, 958, 891, 692, 11, 488, 171, 612, 679, 88, 56, 561, 922, 999, 602, 387, 536, 999, 570, 776, 701, 66, 578, 133, 287, 578, 392, 573, 637, 390, 220, 601, 77, 166, 772, 298, 559, 136, 480, 589, 672, 346, 601, 842, 604, 624, 265, 886, 514, 312, 390, 420, 722, 60, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
private theorem kernel7List_len : kernel7List.length = 91 := by decide +kernel
def kernel7 : Fin 91 → ZMod 1009 := fun i => (kernel7List.getD i.val 0 : ZMod 1009)
private def checkKerAt_7 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 18 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 18 rs.i) (tagModNat 3 rs.j) rs colsList kernel7List % 1009) 0
private theorem ker7_c0 : ((List.range 20).all fun off => checkKerAt_7 (0 + off)) = true :=
  kernelBlock0 7 (by decide)
private theorem ker7_c1 : ((List.range 20).all fun off => checkKerAt_7 (20 + off)) = true :=
  kernelBlock1 7 (by decide)
private theorem ker7_c2 : ((List.range 20).all fun off => checkKerAt_7 (40 + off)) = true :=
  kernelBlock2 7 (by decide)
private theorem ker7_c3 : ((List.range 20).all fun off => checkKerAt_7 (60 + off)) = true :=
  kernelBlock3 7 (by decide)
private theorem ker7_c4 : ((List.range 1).all fun off => checkKerAt_7 (80 + off)) = true :=
  kernelBlock4 7 (by decide)
theorem kernel7_ok : reduceMat 1009 rowMatrix *ᵥ kernel7 = 0 := by
  apply kernel_of_checkKernelSpec 18 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel7List kernel7List_len
  intro i
  have hok : checkKerAt_7 i.val = true := by
    by_cases h_0_4 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker7_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker7_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker7_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_4 : i.val < 80
      ·
        have h := List.all_eq_true.mp ker7_c3 (i.val - 60) (List.mem_range.mpr (by omega))
        rw [show 60 + (i.val - 60) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp ker7_c4 (i.val - 80) (List.mem_range.mpr (by omega))
        rw [show 80 + (i.val - 80) = i.val by omega] at h
        exact h
  unfold checkKerAt_7 at hok
  exact Nat.beq_eq.mp hok

def kernel8List : List Nat := [66, 730, 510, 415, 886, 45, 327, 406, 845, 521, 908, 573, 573, 465, 545, 558, 707, 391, 681, 735, 681, 901, 465, 555, 270, 353, 122, 20, 275, 969, 53, 768, 437, 661, 164, 932, 191, 166, 66, 914, 338, 30, 720, 673, 189, 739, 470, 428, 376, 457, 996, 725, 381, 731, 577, 506, 685, 985, 303, 721, 323, 395, 740, 976, 627, 117, 627, 99, 774, 338, 753, 8, 406, 711, 44, 976, 806, 987, 372, 897, 934, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
private theorem kernel8List_len : kernel8List.length = 91 := by decide +kernel
def kernel8 : Fin 91 → ZMod 1009 := fun i => (kernel8List.getD i.val 0 : ZMod 1009)
private def checkKerAt_8 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 18 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 18 rs.i) (tagModNat 3 rs.j) rs colsList kernel8List % 1009) 0
private theorem ker8_c0 : ((List.range 20).all fun off => checkKerAt_8 (0 + off)) = true :=
  kernelBlock0 8 (by decide)
private theorem ker8_c1 : ((List.range 20).all fun off => checkKerAt_8 (20 + off)) = true :=
  kernelBlock1 8 (by decide)
private theorem ker8_c2 : ((List.range 20).all fun off => checkKerAt_8 (40 + off)) = true :=
  kernelBlock2 8 (by decide)
private theorem ker8_c3 : ((List.range 20).all fun off => checkKerAt_8 (60 + off)) = true :=
  kernelBlock3 8 (by decide)
private theorem ker8_c4 : ((List.range 1).all fun off => checkKerAt_8 (80 + off)) = true :=
  kernelBlock4 8 (by decide)
theorem kernel8_ok : reduceMat 1009 rowMatrix *ᵥ kernel8 = 0 := by
  apply kernel_of_checkKernelSpec 18 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel8List kernel8List_len
  intro i
  have hok : checkKerAt_8 i.val = true := by
    by_cases h_0_4 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker8_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker8_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker8_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_4 : i.val < 80
      ·
        have h := List.all_eq_true.mp ker8_c3 (i.val - 60) (List.mem_range.mpr (by omega))
        rw [show 60 + (i.val - 60) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp ker8_c4 (i.val - 80) (List.mem_range.mpr (by omega))
        rw [show 80 + (i.val - 80) = i.val by omega] at h
        exact h
  unfold checkKerAt_8 at hok
  exact Nat.beq_eq.mp hok

def kernel9List : List Nat := [520, 217, 196, 296, 803, 504, 59, 395, 565, 169, 212, 396, 947, 90, 713, 221, 530, 537, 316, 895, 672, 178, 672, 506, 582, 855, 984, 688, 884, 123, 661, 293, 979, 444, 782, 919, 993, 63, 991, 783, 219, 621, 595, 637, 846, 454, 998, 544, 749, 249, 955, 815, 608, 208, 272, 40, 875, 8, 383, 376, 817, 688, 796, 269, 994, 580, 832, 143, 914, 692, 493, 256, 743, 173, 819, 685, 615, 124, 828, 333, 356, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private theorem kernel9List_len : kernel9List.length = 91 := by decide +kernel
def kernel9 : Fin 91 → ZMod 1009 := fun i => (kernel9List.getD i.val 0 : ZMod 1009)
private def checkKerAt_9 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 18 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 18 rs.i) (tagModNat 3 rs.j) rs colsList kernel9List % 1009) 0
private theorem ker9_c0 : ((List.range 20).all fun off => checkKerAt_9 (0 + off)) = true :=
  kernelBlock0 9 (by decide)
private theorem ker9_c1 : ((List.range 20).all fun off => checkKerAt_9 (20 + off)) = true :=
  kernelBlock1 9 (by decide)
private theorem ker9_c2 : ((List.range 20).all fun off => checkKerAt_9 (40 + off)) = true :=
  kernelBlock2 9 (by decide)
private theorem ker9_c3 : ((List.range 20).all fun off => checkKerAt_9 (60 + off)) = true :=
  kernelBlock3 9 (by decide)
private theorem ker9_c4 : ((List.range 1).all fun off => checkKerAt_9 (80 + off)) = true :=
  kernelBlock4 9 (by decide)
theorem kernel9_ok : reduceMat 1009 rowMatrix *ᵥ kernel9 = 0 := by
  apply kernel_of_checkKernelSpec 18 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel9List kernel9List_len
  intro i
  have hok : checkKerAt_9 i.val = true := by
    by_cases h_0_4 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker9_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker9_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker9_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_4 : i.val < 80
      ·
        have h := List.all_eq_true.mp ker9_c3 (i.val - 60) (List.mem_range.mpr (by omega))
        rw [show 60 + (i.val - 60) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp ker9_c4 (i.val - 80) (List.mem_range.mpr (by omega))
        rw [show 80 + (i.val - 80) = i.val by omega] at h
        exact h
  unfold checkKerAt_9 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys1_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys1_J.kernel5_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys1_J.kernel6_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys1_J.kernel7_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys1_J.kernel8_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys1_J.kernel9_ok
