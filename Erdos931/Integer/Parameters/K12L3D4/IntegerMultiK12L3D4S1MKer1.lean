module
public import Erdos931.Integer.Parameters.K12L3D4.IntegerMultiK12L3D4S1MKerProducts
public import Erdos931.Integer.Parameters.K12L3D4.IntegerMultiK12L3D4S1MBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys1_M
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel4List : List Nat := [513, 259, 782, 158, 165, 185, 445, 954, 577, 645, 520, 905, 584, 773, 566, 713, 58, 465, 865, 313, 707, 518, 434, 862, 429, 372, 326, 748, 203, 438, 443, 186, 489, 117, 751, 790, 175, 351, 406, 835, 507, 458, 632, 937, 478, 553, 391, 613, 807, 671, 959, 901, 520, 51, 1006, 166, 132, 257, 805, 819, 626, 227, 797, 370, 879, 270, 567, 310, 49, 480, 144, 503, 613, 316, 466, 187, 380, 542, 0, 984, 681, 568, 194, 968, 735, 129, 717, 791, 361, 422, 292, 964, 715, 699, 893, 61, 273, 65, 539, 241, 474, 856, 411, 814, 95, 966, 302, 726, 0, 0, 0, 1005, 0, 0, 0, 0, 0, 0, 1, 0, 0]
private theorem kernel4List_len : kernel4List.length = 121 := by decide +kernel
def kernel4 : Fin 121 → ZMod 1009 := fun i => (kernel4List.getD i.val 0 : ZMod 1009)
private theorem ker4_c0 : checkKernelSpecChunk 12 3 colsList kernel4List (repSpecsList.drop 0 |>.take 20) = true :=
  kernelBlock0 4 (by decide)
private theorem ker4_c1 : checkKernelSpecChunk 12 3 colsList kernel4List (repSpecsList.drop 20 |>.take 20) = true :=
  kernelBlock1 4 (by decide)
private theorem ker4_c2 : checkKernelSpecChunk 12 3 colsList kernel4List (repSpecsList.drop 40 |>.take 20) = true :=
  kernelBlock2 4 (by decide)
private theorem ker4_c3 : checkKernelSpecChunk 12 3 colsList kernel4List (repSpecsList.drop 60 |>.take 20) = true :=
  kernelBlock3 4 (by decide)
private theorem ker4_c4 : checkKernelSpecChunk 12 3 colsList kernel4List (repSpecsList.drop 80 |>.take 20) = true :=
  kernelBlock4 4 (by decide)
private theorem ker4_c5 : checkKernelSpecChunk 12 3 colsList kernel4List (repSpecsList.drop 100 |>.take 14) = true :=
  kernelBlock5 4 (by decide)
theorem kernel4_ok : reduceMat 1009 rowMatrix *ᵥ kernel4 = 0 := by
  apply kernel_of_checkKernelSpec 12 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel4List kernel4List_len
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
    exact Nat.beq_eq.mp (List.all_eq_true.mp ker4_c0 _ hmem)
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
      exact Nat.beq_eq.mp (List.all_eq_true.mp ker4_c1 _ hmem)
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
        exact Nat.beq_eq.mp (List.all_eq_true.mp ker4_c2 _ hmem)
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
          exact Nat.beq_eq.mp (List.all_eq_true.mp ker4_c3 _ hmem)
        ·
          by_cases h_4 : i.val < 100
          ·
            have hmem : repSpec i ∈ (repSpecsList.drop 80 |>.take 20) := by
              have heq : repSpec i = (repSpecsList.drop 80 |>.take 20).getD (i.val - 80) ⟨0,0,0,0,0,0,0⟩ := by
                unfold repSpec
                rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
                congr 1; omega
              rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
              exact List.getElem_mem _
            exact Nat.beq_eq.mp (List.all_eq_true.mp ker4_c4 _ hmem)
          ·
            have hmem : repSpec i ∈ (repSpecsList.drop 100 |>.take 14) := by
              have heq : repSpec i = (repSpecsList.drop 100 |>.take 14).getD (i.val - 100) ⟨0,0,0,0,0,0,0⟩ := by
                unfold repSpec
                rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
                congr 1; omega
              rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
              exact List.getElem_mem _
            exact Nat.beq_eq.mp (List.all_eq_true.mp ker4_c5 _ hmem)

def kernel5List : List Nat := [603, 605, 947, 992, 569, 327, 409, 22, 141, 4, 599, 967, 162, 705, 640, 607, 425, 91, 8, 834, 496, 759, 964, 293, 943, 712, 965, 726, 797, 764, 255, 863, 222, 17, 485, 443, 407, 586, 482, 747, 99, 185, 819, 378, 966, 952, 174, 215, 636, 722, 290, 220, 569, 655, 614, 70, 396, 925, 830, 941, 181, 547, 446, 458, 432, 471, 206, 416, 768, 991, 55, 776, 658, 837, 12, 262, 610, 275, 532, 544, 972, 661, 756, 355, 83, 289, 295, 29, 81, 49, 746, 672, 417, 150, 859, 810, 344, 1005, 1000, 822, 39, 358, 622, 289, 370, 65, 692, 447, 0, 0, 0, 0, 1005, 0, 0, 0, 0, 0, 0, 1, 0]
private theorem kernel5List_len : kernel5List.length = 121 := by decide +kernel
def kernel5 : Fin 121 → ZMod 1009 := fun i => (kernel5List.getD i.val 0 : ZMod 1009)
private theorem ker5_c0 : checkKernelSpecChunk 12 3 colsList kernel5List (repSpecsList.drop 0 |>.take 20) = true :=
  kernelBlock0 5 (by decide)
private theorem ker5_c1 : checkKernelSpecChunk 12 3 colsList kernel5List (repSpecsList.drop 20 |>.take 20) = true :=
  kernelBlock1 5 (by decide)
private theorem ker5_c2 : checkKernelSpecChunk 12 3 colsList kernel5List (repSpecsList.drop 40 |>.take 20) = true :=
  kernelBlock2 5 (by decide)
private theorem ker5_c3 : checkKernelSpecChunk 12 3 colsList kernel5List (repSpecsList.drop 60 |>.take 20) = true :=
  kernelBlock3 5 (by decide)
private theorem ker5_c4 : checkKernelSpecChunk 12 3 colsList kernel5List (repSpecsList.drop 80 |>.take 20) = true :=
  kernelBlock4 5 (by decide)
private theorem ker5_c5 : checkKernelSpecChunk 12 3 colsList kernel5List (repSpecsList.drop 100 |>.take 14) = true :=
  kernelBlock5 5 (by decide)
theorem kernel5_ok : reduceMat 1009 rowMatrix *ᵥ kernel5 = 0 := by
  apply kernel_of_checkKernelSpec 12 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel5List kernel5List_len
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
          by_cases h_4 : i.val < 100
          ·
            have hmem : repSpec i ∈ (repSpecsList.drop 80 |>.take 20) := by
              have heq : repSpec i = (repSpecsList.drop 80 |>.take 20).getD (i.val - 80) ⟨0,0,0,0,0,0,0⟩ := by
                unfold repSpec
                rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
                congr 1; omega
              rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
              exact List.getElem_mem _
            exact Nat.beq_eq.mp (List.all_eq_true.mp ker5_c4 _ hmem)
          ·
            have hmem : repSpec i ∈ (repSpecsList.drop 100 |>.take 14) := by
              have heq : repSpec i = (repSpecsList.drop 100 |>.take 14).getD (i.val - 100) ⟨0,0,0,0,0,0,0⟩ := by
                unfold repSpec
                rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
                congr 1; omega
              rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
              exact List.getElem_mem _
            exact Nat.beq_eq.mp (List.all_eq_true.mp ker5_c5 _ hmem)

def kernel6List : List Nat := [396, 151, 252, 290, 646, 862, 719, 604, 627, 659, 532, 90, 568, 856, 320, 34, 1005, 95, 660, 771, 349, 688, 937, 554, 826, 163, 797, 678, 700, 392, 55, 244, 704, 649, 360, 718, 176, 113, 228, 511, 827, 466, 989, 729, 582, 530, 249, 95, 264, 967, 527, 286, 701, 398, 584, 857, 484, 809, 726, 35, 315, 491, 803, 422, 416, 55, 280, 782, 479, 154, 802, 634, 441, 229, 220, 833, 390, 248, 133, 576, 437, 220, 25, 698, 919, 313, 535, 908, 530, 499, 256, 120, 197, 126, 801, 899, 756, 783, 393, 877, 604, 762, 359, 448, 681, 786, 577, 240, 0, 0, 0, 0, 0, 1005, 0, 0, 0, 0, 0, 0, 1]
private theorem kernel6List_len : kernel6List.length = 121 := by decide +kernel
def kernel6 : Fin 121 → ZMod 1009 := fun i => (kernel6List.getD i.val 0 : ZMod 1009)
private theorem ker6_c0 : checkKernelSpecChunk 12 3 colsList kernel6List (repSpecsList.drop 0 |>.take 20) = true :=
  kernelBlock0 6 (by decide)
private theorem ker6_c1 : checkKernelSpecChunk 12 3 colsList kernel6List (repSpecsList.drop 20 |>.take 20) = true :=
  kernelBlock1 6 (by decide)
private theorem ker6_c2 : checkKernelSpecChunk 12 3 colsList kernel6List (repSpecsList.drop 40 |>.take 20) = true :=
  kernelBlock2 6 (by decide)
private theorem ker6_c3 : checkKernelSpecChunk 12 3 colsList kernel6List (repSpecsList.drop 60 |>.take 20) = true :=
  kernelBlock3 6 (by decide)
private theorem ker6_c4 : checkKernelSpecChunk 12 3 colsList kernel6List (repSpecsList.drop 80 |>.take 20) = true :=
  kernelBlock4 6 (by decide)
private theorem ker6_c5 : checkKernelSpecChunk 12 3 colsList kernel6List (repSpecsList.drop 100 |>.take 14) = true :=
  kernelBlock5 6 (by decide)
theorem kernel6_ok : reduceMat 1009 rowMatrix *ᵥ kernel6 = 0 := by
  apply kernel_of_checkKernelSpec 12 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel6List kernel6List_len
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
          by_cases h_4 : i.val < 100
          ·
            have hmem : repSpec i ∈ (repSpecsList.drop 80 |>.take 20) := by
              have heq : repSpec i = (repSpecsList.drop 80 |>.take 20).getD (i.val - 80) ⟨0,0,0,0,0,0,0⟩ := by
                unfold repSpec
                rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
                congr 1; omega
              rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
              exact List.getElem_mem _
            exact Nat.beq_eq.mp (List.all_eq_true.mp ker6_c4 _ hmem)
          ·
            have hmem : repSpec i ∈ (repSpecsList.drop 100 |>.take 14) := by
              have heq : repSpec i = (repSpecsList.drop 100 |>.take 14).getD (i.val - 100) ⟨0,0,0,0,0,0,0⟩ := by
                unfold repSpec
                rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
                congr 1; omega
              rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
              exact List.getElem_mem _
            exact Nat.beq_eq.mp (List.all_eq_true.mp ker6_c5 _ hmem)

end
end Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys1_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys1_M.kernel4_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys1_M.kernel5_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys1_M.kernel6_ok
