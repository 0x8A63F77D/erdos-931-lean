module
public import Erdos931.Integer.Parameters.K7L4D2.IntegerMultiK7L4D2S1EKerProducts
public import Erdos931.Integer.Parameters.K7L4D2.IntegerMultiK7L4D2S1EBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel5List : List Nat := [293, 819, 905, 535, 240, 920, 286, 74, 439, 725, 787, 819, 417, 502, 715, 58, 140, 502, 0, 0, 921, 611, 101, 137, 874, 772, 507, 121, 353, 9, 300, 285, 0, 0, 0, 0, 405, 874, 408, 80, 522, 785, 343, 858, 177, 449, 243, 461, 387, 993, 717, 744, 91, 629, 0, 0, 189, 748, 634, 802, 13, 787, 251, 7, 714, 858, 407, 334, 0, 0, 0, 0, 540, 359, 604, 913, 532, 170, 707, 576, 523, 211, 262, 282, 246, 80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 723, 784, 953, 1, 0, 0, 0, 0, 0]
private theorem kernel5List_len : kernel5List.length = 108 := by decide +kernel
def kernel5 : Fin 108 → ZMod 1009 := fun i => (kernel5List.getD i.val 0 : ZMod 1009)
private theorem ker5_c0 : checkKernelSpecChunk 7 4 colsList kernel5List (repSpecsList.drop 0 |>.take 20) = true :=
  kernelBlock0 5 (by decide)
private theorem ker5_c1 : checkKernelSpecChunk 7 4 colsList kernel5List (repSpecsList.drop 20 |>.take 20) = true :=
  kernelBlock1 5 (by decide)
private theorem ker5_c2 : checkKernelSpecChunk 7 4 colsList kernel5List (repSpecsList.drop 40 |>.take 20) = true :=
  kernelBlock2 5 (by decide)
private theorem ker5_c3 : checkKernelSpecChunk 7 4 colsList kernel5List (repSpecsList.drop 60 |>.take 20) = true :=
  kernelBlock3 5 (by decide)
private theorem ker5_c4 : checkKernelSpecChunk 7 4 colsList kernel5List (repSpecsList.drop 80 |>.take 18) = true :=
  kernelBlock4 5 (by decide)
theorem kernel5_ok : reduceMat 1009 rowMatrix *ᵥ kernel5 = 0 := by
  apply kernel_of_checkKernelSpec 7 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel5List kernel5List_len
  intro i
  by_cases h_0 : i.val < 20
  ·
    have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 20) := by
      have heq : repSpec i = (repSpecsList.drop 0 |>.take 20).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
        unfold repSpec
        rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
        congr 1; omega
      rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
      exact List.getElem_mem _
    exact Nat.beq_eq.mp (List.all_eq_true.mp ker5_c0 _ hmem)
  ·
    by_cases h_1 : i.val < 40
    ·
      have hmem : repSpec i ∈ (repSpecsList.drop 20 |>.take 20) := by
        have heq : repSpec i = (repSpecsList.drop 20 |>.take 20).getD (i.val - 20) ⟨0,0,0,0,0,0,0⟩ := by
          unfold repSpec
          rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
          congr 1; omega
        rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
        exact List.getElem_mem _
      exact Nat.beq_eq.mp (List.all_eq_true.mp ker5_c1 _ hmem)
    ·
      by_cases h_2 : i.val < 60
      ·
        have hmem : repSpec i ∈ (repSpecsList.drop 40 |>.take 20) := by
          have heq : repSpec i = (repSpecsList.drop 40 |>.take 20).getD (i.val - 40) ⟨0,0,0,0,0,0,0⟩ := by
            unfold repSpec
            rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
            congr 1; omega
          rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
          exact List.getElem_mem _
        exact Nat.beq_eq.mp (List.all_eq_true.mp ker5_c2 _ hmem)
      ·
        by_cases h_3 : i.val < 80
        ·
          have hmem : repSpec i ∈ (repSpecsList.drop 60 |>.take 20) := by
            have heq : repSpec i = (repSpecsList.drop 60 |>.take 20).getD (i.val - 60) ⟨0,0,0,0,0,0,0⟩ := by
              unfold repSpec
              rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
            exact List.getElem_mem _
          exact Nat.beq_eq.mp (List.all_eq_true.mp ker5_c3 _ hmem)
        ·
          have hmem : repSpec i ∈ (repSpecsList.drop 80 |>.take 18) := by
            have heq : repSpec i = (repSpecsList.drop 80 |>.take 18).getD (i.val - 80) ⟨0,0,0,0,0,0,0⟩ := by
              unfold repSpec
              rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
            exact List.getElem_mem _
          exact Nat.beq_eq.mp (List.all_eq_true.mp ker5_c4 _ hmem)

def kernel6List : List Nat := [255, 508, 940, 5, 50, 202, 682, 81, 90, 574, 205, 143, 306, 920, 300, 991, 722, 888, 0, 0, 813, 331, 677, 980, 171, 502, 490, 689, 296, 268, 545, 222, 0, 0, 0, 0, 765, 72, 297, 746, 821, 529, 807, 348, 414, 451, 541, 30, 663, 478, 451, 316, 554, 891, 0, 0, 889, 69, 97, 526, 600, 234, 458, 495, 91, 617, 72, 551, 0, 0, 0, 0, 413, 136, 253, 272, 773, 507, 844, 664, 531, 749, 879, 449, 409, 963, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 231, 675, 0, 1, 0, 0, 0, 0]
private theorem kernel6List_len : kernel6List.length = 108 := by decide +kernel
def kernel6 : Fin 108 → ZMod 1009 := fun i => (kernel6List.getD i.val 0 : ZMod 1009)
private theorem ker6_c0 : checkKernelSpecChunk 7 4 colsList kernel6List (repSpecsList.drop 0 |>.take 20) = true :=
  kernelBlock0 6 (by decide)
private theorem ker6_c1 : checkKernelSpecChunk 7 4 colsList kernel6List (repSpecsList.drop 20 |>.take 20) = true :=
  kernelBlock1 6 (by decide)
private theorem ker6_c2 : checkKernelSpecChunk 7 4 colsList kernel6List (repSpecsList.drop 40 |>.take 20) = true :=
  kernelBlock2 6 (by decide)
private theorem ker6_c3 : checkKernelSpecChunk 7 4 colsList kernel6List (repSpecsList.drop 60 |>.take 20) = true :=
  kernelBlock3 6 (by decide)
private theorem ker6_c4 : checkKernelSpecChunk 7 4 colsList kernel6List (repSpecsList.drop 80 |>.take 18) = true :=
  kernelBlock4 6 (by decide)
theorem kernel6_ok : reduceMat 1009 rowMatrix *ᵥ kernel6 = 0 := by
  apply kernel_of_checkKernelSpec 7 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel6List kernel6List_len
  intro i
  by_cases h_0 : i.val < 20
  ·
    have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 20) := by
      have heq : repSpec i = (repSpecsList.drop 0 |>.take 20).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
        unfold repSpec
        rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
        congr 1; omega
      rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
      exact List.getElem_mem _
    exact Nat.beq_eq.mp (List.all_eq_true.mp ker6_c0 _ hmem)
  ·
    by_cases h_1 : i.val < 40
    ·
      have hmem : repSpec i ∈ (repSpecsList.drop 20 |>.take 20) := by
        have heq : repSpec i = (repSpecsList.drop 20 |>.take 20).getD (i.val - 20) ⟨0,0,0,0,0,0,0⟩ := by
          unfold repSpec
          rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
          congr 1; omega
        rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
        exact List.getElem_mem _
      exact Nat.beq_eq.mp (List.all_eq_true.mp ker6_c1 _ hmem)
    ·
      by_cases h_2 : i.val < 60
      ·
        have hmem : repSpec i ∈ (repSpecsList.drop 40 |>.take 20) := by
          have heq : repSpec i = (repSpecsList.drop 40 |>.take 20).getD (i.val - 40) ⟨0,0,0,0,0,0,0⟩ := by
            unfold repSpec
            rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
            congr 1; omega
          rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
          exact List.getElem_mem _
        exact Nat.beq_eq.mp (List.all_eq_true.mp ker6_c2 _ hmem)
      ·
        by_cases h_3 : i.val < 80
        ·
          have hmem : repSpec i ∈ (repSpecsList.drop 60 |>.take 20) := by
            have heq : repSpec i = (repSpecsList.drop 60 |>.take 20).getD (i.val - 60) ⟨0,0,0,0,0,0,0⟩ := by
              unfold repSpec
              rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
            exact List.getElem_mem _
          exact Nat.beq_eq.mp (List.all_eq_true.mp ker6_c3 _ hmem)
        ·
          have hmem : repSpec i ∈ (repSpecsList.drop 80 |>.take 18) := by
            have heq : repSpec i = (repSpecsList.drop 80 |>.take 18).getD (i.val - 80) ⟨0,0,0,0,0,0,0⟩ := by
              unfold repSpec
              rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
            exact List.getElem_mem _
          exact Nat.beq_eq.mp (List.all_eq_true.mp ker6_c4 _ hmem)

def kernel7List : List Nat := [479, 912, 400, 945, 513, 997, 451, 164, 887, 870, 710, 180, 795, 152, 721, 182, 673, 884, 909, 447, 650, 189, 583, 464, 709, 712, 320, 833, 304, 463, 913, 438, 531, 543, 89, 939, 529, 566, 53, 855, 858, 111, 258, 671, 328, 345, 45, 117, 737, 652, 404, 291, 656, 946, 116, 830, 112, 311, 332, 194, 757, 813, 723, 309, 778, 694, 582, 97, 247, 66, 91, 73, 281, 65, 841, 560, 931, 396, 685, 715, 761, 2, 706, 361, 913, 143, 966, 702, 602, 0, 899, 733, 916, 9, 0, 0, 0, 0, 0, 776, 999, 0, 0, 0, 326, 1, 0, 0]
private theorem kernel7List_len : kernel7List.length = 108 := by decide +kernel
def kernel7 : Fin 108 → ZMod 1009 := fun i => (kernel7List.getD i.val 0 : ZMod 1009)
private theorem ker7_c0 : checkKernelSpecChunk 7 4 colsList kernel7List (repSpecsList.drop 0 |>.take 20) = true :=
  kernelBlock0 7 (by decide)
private theorem ker7_c1 : checkKernelSpecChunk 7 4 colsList kernel7List (repSpecsList.drop 20 |>.take 20) = true :=
  kernelBlock1 7 (by decide)
private theorem ker7_c2 : checkKernelSpecChunk 7 4 colsList kernel7List (repSpecsList.drop 40 |>.take 20) = true :=
  kernelBlock2 7 (by decide)
private theorem ker7_c3 : checkKernelSpecChunk 7 4 colsList kernel7List (repSpecsList.drop 60 |>.take 20) = true :=
  kernelBlock3 7 (by decide)
private theorem ker7_c4 : checkKernelSpecChunk 7 4 colsList kernel7List (repSpecsList.drop 80 |>.take 18) = true :=
  kernelBlock4 7 (by decide)
theorem kernel7_ok : reduceMat 1009 rowMatrix *ᵥ kernel7 = 0 := by
  apply kernel_of_checkKernelSpec 7 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel7List kernel7List_len
  intro i
  by_cases h_0 : i.val < 20
  ·
    have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 20) := by
      have heq : repSpec i = (repSpecsList.drop 0 |>.take 20).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
        unfold repSpec
        rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
        congr 1; omega
      rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
      exact List.getElem_mem _
    exact Nat.beq_eq.mp (List.all_eq_true.mp ker7_c0 _ hmem)
  ·
    by_cases h_1 : i.val < 40
    ·
      have hmem : repSpec i ∈ (repSpecsList.drop 20 |>.take 20) := by
        have heq : repSpec i = (repSpecsList.drop 20 |>.take 20).getD (i.val - 20) ⟨0,0,0,0,0,0,0⟩ := by
          unfold repSpec
          rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
          congr 1; omega
        rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
        exact List.getElem_mem _
      exact Nat.beq_eq.mp (List.all_eq_true.mp ker7_c1 _ hmem)
    ·
      by_cases h_2 : i.val < 60
      ·
        have hmem : repSpec i ∈ (repSpecsList.drop 40 |>.take 20) := by
          have heq : repSpec i = (repSpecsList.drop 40 |>.take 20).getD (i.val - 40) ⟨0,0,0,0,0,0,0⟩ := by
            unfold repSpec
            rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
            congr 1; omega
          rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
          exact List.getElem_mem _
        exact Nat.beq_eq.mp (List.all_eq_true.mp ker7_c2 _ hmem)
      ·
        by_cases h_3 : i.val < 80
        ·
          have hmem : repSpec i ∈ (repSpecsList.drop 60 |>.take 20) := by
            have heq : repSpec i = (repSpecsList.drop 60 |>.take 20).getD (i.val - 60) ⟨0,0,0,0,0,0,0⟩ := by
              unfold repSpec
              rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
            exact List.getElem_mem _
          exact Nat.beq_eq.mp (List.all_eq_true.mp ker7_c3 _ hmem)
        ·
          have hmem : repSpec i ∈ (repSpecsList.drop 80 |>.take 18) := by
            have heq : repSpec i = (repSpecsList.drop 80 |>.take 18).getD (i.val - 80) ⟨0,0,0,0,0,0,0⟩ := by
              unfold repSpec
              rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
            exact List.getElem_mem _
          exact Nat.beq_eq.mp (List.all_eq_true.mp ker7_c4 _ hmem)

def kernel8List : List Nat := [558, 190, 942, 956, 609, 730, 178, 507, 929, 113, 378, 249, 175, 440, 603, 379, 277, 482, 220, 805, 798, 711, 501, 758, 918, 153, 511, 135, 647, 553, 507, 484, 399, 919, 10, 173, 473, 402, 847, 979, 847, 347, 756, 128, 519, 571, 888, 462, 126, 267, 256, 767, 497, 619, 100, 79, 705, 9, 291, 490, 732, 24, 249, 246, 561, 656, 455, 604, 307, 430, 218, 248, 664, 884, 427, 650, 971, 504, 706, 268, 746, 325, 248, 813, 775, 199, 739, 552, 177, 0, 633, 955, 153, 0, 9, 0, 0, 0, 0, 839, 0, 999, 0, 0, 17, 0, 1, 0]
private theorem kernel8List_len : kernel8List.length = 108 := by decide +kernel
def kernel8 : Fin 108 → ZMod 1009 := fun i => (kernel8List.getD i.val 0 : ZMod 1009)
private theorem ker8_c0 : checkKernelSpecChunk 7 4 colsList kernel8List (repSpecsList.drop 0 |>.take 20) = true :=
  kernelBlock0 8 (by decide)
private theorem ker8_c1 : checkKernelSpecChunk 7 4 colsList kernel8List (repSpecsList.drop 20 |>.take 20) = true :=
  kernelBlock1 8 (by decide)
private theorem ker8_c2 : checkKernelSpecChunk 7 4 colsList kernel8List (repSpecsList.drop 40 |>.take 20) = true :=
  kernelBlock2 8 (by decide)
private theorem ker8_c3 : checkKernelSpecChunk 7 4 colsList kernel8List (repSpecsList.drop 60 |>.take 20) = true :=
  kernelBlock3 8 (by decide)
private theorem ker8_c4 : checkKernelSpecChunk 7 4 colsList kernel8List (repSpecsList.drop 80 |>.take 18) = true :=
  kernelBlock4 8 (by decide)
theorem kernel8_ok : reduceMat 1009 rowMatrix *ᵥ kernel8 = 0 := by
  apply kernel_of_checkKernelSpec 7 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel8List kernel8List_len
  intro i
  by_cases h_0 : i.val < 20
  ·
    have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 20) := by
      have heq : repSpec i = (repSpecsList.drop 0 |>.take 20).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
        unfold repSpec
        rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
        congr 1; omega
      rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
      exact List.getElem_mem _
    exact Nat.beq_eq.mp (List.all_eq_true.mp ker8_c0 _ hmem)
  ·
    by_cases h_1 : i.val < 40
    ·
      have hmem : repSpec i ∈ (repSpecsList.drop 20 |>.take 20) := by
        have heq : repSpec i = (repSpecsList.drop 20 |>.take 20).getD (i.val - 20) ⟨0,0,0,0,0,0,0⟩ := by
          unfold repSpec
          rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
          congr 1; omega
        rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
        exact List.getElem_mem _
      exact Nat.beq_eq.mp (List.all_eq_true.mp ker8_c1 _ hmem)
    ·
      by_cases h_2 : i.val < 60
      ·
        have hmem : repSpec i ∈ (repSpecsList.drop 40 |>.take 20) := by
          have heq : repSpec i = (repSpecsList.drop 40 |>.take 20).getD (i.val - 40) ⟨0,0,0,0,0,0,0⟩ := by
            unfold repSpec
            rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
            congr 1; omega
          rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
          exact List.getElem_mem _
        exact Nat.beq_eq.mp (List.all_eq_true.mp ker8_c2 _ hmem)
      ·
        by_cases h_3 : i.val < 80
        ·
          have hmem : repSpec i ∈ (repSpecsList.drop 60 |>.take 20) := by
            have heq : repSpec i = (repSpecsList.drop 60 |>.take 20).getD (i.val - 60) ⟨0,0,0,0,0,0,0⟩ := by
              unfold repSpec
              rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
            exact List.getElem_mem _
          exact Nat.beq_eq.mp (List.all_eq_true.mp ker8_c3 _ hmem)
        ·
          have hmem : repSpec i ∈ (repSpecsList.drop 80 |>.take 18) := by
            have heq : repSpec i = (repSpecsList.drop 80 |>.take 18).getD (i.val - 80) ⟨0,0,0,0,0,0,0⟩ := by
              unfold repSpec
              rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
            exact List.getElem_mem _
          exact Nat.beq_eq.mp (List.all_eq_true.mp ker8_c4 _ hmem)

def kernel9List : List Nat := [906, 290, 805, 248, 374, 821, 660, 357, 58, 828, 602, 172, 932, 757, 398, 241, 237, 1003, 508, 367, 922, 916, 878, 38, 94, 514, 212, 688, 179, 90, 123, 627, 1008, 902, 962, 499, 718, 243, 478, 225, 90, 608, 347, 120, 602, 915, 859, 700, 625, 229, 917, 850, 70, 566, 898, 762, 218, 345, 191, 373, 350, 316, 22, 127, 4, 730, 670, 174, 956, 43, 857, 860, 193, 12, 472, 28, 273, 278, 779, 725, 516, 441, 76, 52, 375, 32, 817, 174, 307, 0, 8, 397, 397, 0, 0, 0, 0, 0, 0, 689, 0, 0, 0, 0, 931, 0, 0, 1]
private theorem kernel9List_len : kernel9List.length = 108 := by decide +kernel
def kernel9 : Fin 108 → ZMod 1009 := fun i => (kernel9List.getD i.val 0 : ZMod 1009)
private theorem ker9_c0 : checkKernelSpecChunk 7 4 colsList kernel9List (repSpecsList.drop 0 |>.take 20) = true :=
  kernelBlock0 9 (by decide)
private theorem ker9_c1 : checkKernelSpecChunk 7 4 colsList kernel9List (repSpecsList.drop 20 |>.take 20) = true :=
  kernelBlock1 9 (by decide)
private theorem ker9_c2 : checkKernelSpecChunk 7 4 colsList kernel9List (repSpecsList.drop 40 |>.take 20) = true :=
  kernelBlock2 9 (by decide)
private theorem ker9_c3 : checkKernelSpecChunk 7 4 colsList kernel9List (repSpecsList.drop 60 |>.take 20) = true :=
  kernelBlock3 9 (by decide)
private theorem ker9_c4 : checkKernelSpecChunk 7 4 colsList kernel9List (repSpecsList.drop 80 |>.take 18) = true :=
  kernelBlock4 9 (by decide)
theorem kernel9_ok : reduceMat 1009 rowMatrix *ᵥ kernel9 = 0 := by
  apply kernel_of_checkKernelSpec 7 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel9List kernel9List_len
  intro i
  by_cases h_0 : i.val < 20
  ·
    have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 20) := by
      have heq : repSpec i = (repSpecsList.drop 0 |>.take 20).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
        unfold repSpec
        rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
        congr 1; omega
      rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
      exact List.getElem_mem _
    exact Nat.beq_eq.mp (List.all_eq_true.mp ker9_c0 _ hmem)
  ·
    by_cases h_1 : i.val < 40
    ·
      have hmem : repSpec i ∈ (repSpecsList.drop 20 |>.take 20) := by
        have heq : repSpec i = (repSpecsList.drop 20 |>.take 20).getD (i.val - 20) ⟨0,0,0,0,0,0,0⟩ := by
          unfold repSpec
          rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
          congr 1; omega
        rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
        exact List.getElem_mem _
      exact Nat.beq_eq.mp (List.all_eq_true.mp ker9_c1 _ hmem)
    ·
      by_cases h_2 : i.val < 60
      ·
        have hmem : repSpec i ∈ (repSpecsList.drop 40 |>.take 20) := by
          have heq : repSpec i = (repSpecsList.drop 40 |>.take 20).getD (i.val - 40) ⟨0,0,0,0,0,0,0⟩ := by
            unfold repSpec
            rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
            congr 1; omega
          rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
          exact List.getElem_mem _
        exact Nat.beq_eq.mp (List.all_eq_true.mp ker9_c2 _ hmem)
      ·
        by_cases h_3 : i.val < 80
        ·
          have hmem : repSpec i ∈ (repSpecsList.drop 60 |>.take 20) := by
            have heq : repSpec i = (repSpecsList.drop 60 |>.take 20).getD (i.val - 60) ⟨0,0,0,0,0,0,0⟩ := by
              unfold repSpec
              rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
            exact List.getElem_mem _
          exact Nat.beq_eq.mp (List.all_eq_true.mp ker9_c3 _ hmem)
        ·
          have hmem : repSpec i ∈ (repSpecsList.drop 80 |>.take 18) := by
            have heq : repSpec i = (repSpecsList.drop 80 |>.take 18).getD (i.val - 80) ⟨0,0,0,0,0,0,0⟩ := by
              unfold repSpec
              rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
            exact List.getElem_mem _
          exact Nat.beq_eq.mp (List.all_eq_true.mp ker9_c4 _ hmem)

end
end Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E

#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E.kernel5_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E.kernel6_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E.kernel7_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E.kernel8_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E.kernel9_ok
