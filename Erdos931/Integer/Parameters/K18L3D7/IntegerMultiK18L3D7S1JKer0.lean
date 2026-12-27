module
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S1JKerProducts
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S1JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys1_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel0List : List Nat := [583, 466, 907, 515, 128, 579, 524, 466, 861, 38, 809, 256, 641, 602, 423, 632, 134, 636, 880, 312, 466, 490, 860, 110, 267, 797, 911, 790, 428, 607, 291, 690, 816, 144, 341, 479, 198, 816, 601, 923, 77, 1002, 249, 821, 608, 612, 223, 230, 394, 137, 527, 541, 310, 757, 25, 381, 146, 221, 796, 822, 118, 33, 923, 297, 970, 730, 490, 784, 455, 332, 289, 899, 70, 295, 779, 378, 142, 313, 412, 330, 399, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel0List_len : kernel0List.length = 91 := by decide +kernel
def kernel0 : Fin 91 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private def checkKerAt_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 18 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 18 rs.i) (tagModNat 3 rs.j) rs colsList kernel0List % 1009) 0
private theorem ker0_c0 : ((List.range 20).all fun off => checkKerAt_0 (0 + off)) = true :=
  kernelBlock0 0 (by decide)
private theorem ker0_c1 : ((List.range 20).all fun off => checkKerAt_0 (20 + off)) = true :=
  kernelBlock1 0 (by decide)
private theorem ker0_c2 : ((List.range 20).all fun off => checkKerAt_0 (40 + off)) = true :=
  kernelBlock2 0 (by decide)
private theorem ker0_c3 : ((List.range 20).all fun off => checkKerAt_0 (60 + off)) = true :=
  kernelBlock3 0 (by decide)
private theorem ker0_c4 : ((List.range 1).all fun off => checkKerAt_0 (80 + off)) = true :=
  kernelBlock4 0 (by decide)
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 18 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
  intro i
  have hok : checkKerAt_0 i.val = true := by
    by_cases h_0_4 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker0_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker0_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker0_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_4 : i.val < 80
      ·
        have h := List.all_eq_true.mp ker0_c3 (i.val - 60) (List.mem_range.mpr (by omega))
        rw [show 60 + (i.val - 60) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp ker0_c4 (i.val - 80) (List.mem_range.mpr (by omega))
        rw [show 80 + (i.val - 80) = i.val by omega] at h
        exact h
  unfold checkKerAt_0 at hok
  exact Nat.beq_eq.mp hok

def kernel1List : List Nat := [103, 198, 587, 132, 37, 335, 951, 144, 35, 780, 996, 717, 1008, 607, 447, 601, 913, 133, 659, 828, 56, 130, 191, 390, 48, 202, 888, 425, 571, 660, 431, 26, 840, 8, 265, 248, 266, 476, 586, 176, 292, 198, 294, 520, 869, 279, 301, 872, 18, 401, 766, 554, 662, 825, 126, 485, 610, 39, 237, 684, 142, 519, 369, 522, 981, 888, 719, 867, 812, 438, 955, 21, 863, 670, 372, 850, 683, 74, 263, 738, 100, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel1List_len : kernel1List.length = 91 := by decide +kernel
def kernel1 : Fin 91 → ZMod 1009 := fun i => (kernel1List.getD i.val 0 : ZMod 1009)
private def checkKerAt_1 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 18 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 18 rs.i) (tagModNat 3 rs.j) rs colsList kernel1List % 1009) 0
private theorem ker1_c0 : ((List.range 20).all fun off => checkKerAt_1 (0 + off)) = true :=
  kernelBlock0 1 (by decide)
private theorem ker1_c1 : ((List.range 20).all fun off => checkKerAt_1 (20 + off)) = true :=
  kernelBlock1 1 (by decide)
private theorem ker1_c2 : ((List.range 20).all fun off => checkKerAt_1 (40 + off)) = true :=
  kernelBlock2 1 (by decide)
private theorem ker1_c3 : ((List.range 20).all fun off => checkKerAt_1 (60 + off)) = true :=
  kernelBlock3 1 (by decide)
private theorem ker1_c4 : ((List.range 1).all fun off => checkKerAt_1 (80 + off)) = true :=
  kernelBlock4 1 (by decide)
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1 = 0 := by
  apply kernel_of_checkKernelSpec 18 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel1List kernel1List_len
  intro i
  have hok : checkKerAt_1 i.val = true := by
    by_cases h_0_4 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker1_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker1_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker1_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_4 : i.val < 80
      ·
        have h := List.all_eq_true.mp ker1_c3 (i.val - 60) (List.mem_range.mpr (by omega))
        rw [show 60 + (i.val - 60) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp ker1_c4 (i.val - 80) (List.mem_range.mpr (by omega))
        rw [show 80 + (i.val - 80) = i.val by omega] at h
        exact h
  unfold checkKerAt_1 at hok
  exact Nat.beq_eq.mp hok

def kernel2List : List Nat := [741, 113, 13, 69, 309, 520, 24, 130, 204, 466, 807, 64, 412, 16, 787, 578, 998, 450, 453, 505, 551, 851, 455, 495, 220, 203, 383, 200, 102, 204, 720, 182, 32, 495, 428, 340, 15, 507, 558, 864, 658, 718, 993, 453, 760, 495, 145, 305, 267, 322, 761, 572, 480, 43, 204, 124, 574, 975, 554, 536, 56, 697, 488, 539, 220, 467, 608, 766, 637, 626, 944, 966, 931, 649, 104, 396, 217, 659, 601, 109, 261, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel2List_len : kernel2List.length = 91 := by decide +kernel
def kernel2 : Fin 91 → ZMod 1009 := fun i => (kernel2List.getD i.val 0 : ZMod 1009)
private def checkKerAt_2 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 18 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 18 rs.i) (tagModNat 3 rs.j) rs colsList kernel2List % 1009) 0
private theorem ker2_c0 : ((List.range 20).all fun off => checkKerAt_2 (0 + off)) = true :=
  kernelBlock0 2 (by decide)
private theorem ker2_c1 : ((List.range 20).all fun off => checkKerAt_2 (20 + off)) = true :=
  kernelBlock1 2 (by decide)
private theorem ker2_c2 : ((List.range 20).all fun off => checkKerAt_2 (40 + off)) = true :=
  kernelBlock2 2 (by decide)
private theorem ker2_c3 : ((List.range 20).all fun off => checkKerAt_2 (60 + off)) = true :=
  kernelBlock3 2 (by decide)
private theorem ker2_c4 : ((List.range 1).all fun off => checkKerAt_2 (80 + off)) = true :=
  kernelBlock4 2 (by decide)
theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2 = 0 := by
  apply kernel_of_checkKernelSpec 18 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel2List kernel2List_len
  intro i
  have hok : checkKerAt_2 i.val = true := by
    by_cases h_0_4 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker2_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker2_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker2_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_4 : i.val < 80
      ·
        have h := List.all_eq_true.mp ker2_c3 (i.val - 60) (List.mem_range.mpr (by omega))
        rw [show 60 + (i.val - 60) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp ker2_c4 (i.val - 80) (List.mem_range.mpr (by omega))
        rw [show 80 + (i.val - 80) = i.val by omega] at h
        exact h
  unfold checkKerAt_2 at hok
  exact Nat.beq_eq.mp hok

def kernel3List : List Nat := [485, 163, 88, 216, 529, 48, 341, 822, 754, 478, 313, 467, 350, 357, 107, 335, 286, 883, 242, 235, 779, 181, 145, 873, 742, 741, 88, 553, 48, 804, 931, 382, 388, 563, 647, 1008, 910, 853, 704, 708, 527, 762, 846, 575, 550, 1005, 162, 778, 52, 687, 79, 305, 617, 894, 310, 413, 215, 327, 898, 239, 556, 189, 133, 314, 373, 722, 736, 283, 519, 497, 440, 34, 39, 235, 214, 708, 200, 252, 468, 709, 727, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
private theorem kernel3List_len : kernel3List.length = 91 := by decide +kernel
def kernel3 : Fin 91 → ZMod 1009 := fun i => (kernel3List.getD i.val 0 : ZMod 1009)
private def checkKerAt_3 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 18 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 18 rs.i) (tagModNat 3 rs.j) rs colsList kernel3List % 1009) 0
private theorem ker3_c0 : ((List.range 20).all fun off => checkKerAt_3 (0 + off)) = true :=
  kernelBlock0 3 (by decide)
private theorem ker3_c1 : ((List.range 20).all fun off => checkKerAt_3 (20 + off)) = true :=
  kernelBlock1 3 (by decide)
private theorem ker3_c2 : ((List.range 20).all fun off => checkKerAt_3 (40 + off)) = true :=
  kernelBlock2 3 (by decide)
private theorem ker3_c3 : ((List.range 20).all fun off => checkKerAt_3 (60 + off)) = true :=
  kernelBlock3 3 (by decide)
private theorem ker3_c4 : ((List.range 1).all fun off => checkKerAt_3 (80 + off)) = true :=
  kernelBlock4 3 (by decide)
theorem kernel3_ok : reduceMat 1009 rowMatrix *ᵥ kernel3 = 0 := by
  apply kernel_of_checkKernelSpec 18 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel3List kernel3List_len
  intro i
  have hok : checkKerAt_3 i.val = true := by
    by_cases h_0_4 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker3_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker3_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker3_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_4 : i.val < 80
      ·
        have h := List.all_eq_true.mp ker3_c3 (i.val - 60) (List.mem_range.mpr (by omega))
        rw [show 60 + (i.val - 60) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp ker3_c4 (i.val - 80) (List.mem_range.mpr (by omega))
        rw [show 80 + (i.val - 80) = i.val by omega] at h
        exact h
  unfold checkKerAt_3 at hok
  exact Nat.beq_eq.mp hok

def kernel4List : List Nat := [386, 805, 925, 173, 533, 707, 911, 687, 634, 329, 192, 740, 660, 187, 188, 92, 145, 312, 304, 995, 266, 805, 594, 936, 493, 575, 932, 950, 979, 916, 39, 518, 350, 22, 355, 982, 640, 829, 185, 218, 325, 313, 1002, 669, 151, 400, 301, 706, 154, 446, 734, 973, 183, 663, 65, 100, 75, 214, 426, 755, 926, 910, 441, 141, 467, 288, 482, 318, 446, 250, 35, 851, 322, 689, 750, 73, 686, 981, 277, 175, 165, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
private theorem kernel4List_len : kernel4List.length = 91 := by decide +kernel
def kernel4 : Fin 91 → ZMod 1009 := fun i => (kernel4List.getD i.val 0 : ZMod 1009)
private def checkKerAt_4 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 18 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 18 rs.i) (tagModNat 3 rs.j) rs colsList kernel4List % 1009) 0
private theorem ker4_c0 : ((List.range 20).all fun off => checkKerAt_4 (0 + off)) = true :=
  kernelBlock0 4 (by decide)
private theorem ker4_c1 : ((List.range 20).all fun off => checkKerAt_4 (20 + off)) = true :=
  kernelBlock1 4 (by decide)
private theorem ker4_c2 : ((List.range 20).all fun off => checkKerAt_4 (40 + off)) = true :=
  kernelBlock2 4 (by decide)
private theorem ker4_c3 : ((List.range 20).all fun off => checkKerAt_4 (60 + off)) = true :=
  kernelBlock3 4 (by decide)
private theorem ker4_c4 : ((List.range 1).all fun off => checkKerAt_4 (80 + off)) = true :=
  kernelBlock4 4 (by decide)
theorem kernel4_ok : reduceMat 1009 rowMatrix *ᵥ kernel4 = 0 := by
  apply kernel_of_checkKernelSpec 18 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel4List kernel4List_len
  intro i
  have hok : checkKerAt_4 i.val = true := by
    by_cases h_0_4 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker4_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker4_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker4_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_4 : i.val < 80
      ·
        have h := List.all_eq_true.mp ker4_c3 (i.val - 60) (List.mem_range.mpr (by omega))
        rw [show 60 + (i.val - 60) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp ker4_c4 (i.val - 80) (List.mem_range.mpr (by omega))
        rw [show 80 + (i.val - 80) = i.val by omega] at h
        exact h
  unfold checkKerAt_4 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys1_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys1_J.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys1_J.kernel1_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys1_J.kernel2_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys1_J.kernel3_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys1_J.kernel4_ok
