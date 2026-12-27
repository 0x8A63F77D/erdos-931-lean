module
public import Erdos931.Integer.Parameters.K12L3D4.IntegerMultiK12L3D4S1MKerProducts
public import Erdos931.Integer.Parameters.K12L3D4.IntegerMultiK12L3D4S1MBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys1_M
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel0List : List Nat := [72, 945, 413, 446, 797, 672, 1000, 2, 839, 127, 711, 440, 600, 7, 864, 336, 214, 437, 113, 732, 1007, 846, 192, 14, 187, 964, 711, 834, 644, 879, 113, 616, 666, 174, 599, 246, 512, 59, 452, 792, 61, 373, 369, 530, 772, 394, 328, 675, 166, 683, 360, 56, 669, 979, 972, 799, 394, 309, 833, 787, 995, 571, 273, 374, 630, 625, 296, 7, 400, 220, 615, 109, 201, 453, 790, 450, 733, 588, 60, 889, 808, 350, 78, 736, 163, 885, 593, 638, 347, 447, 815, 471, 389, 406, 378, 25, 317, 516, 942, 690, 419, 239, 130, 941, 333, 898, 33, 844, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel0List_len : kernel0List.length = 121 := by decide +kernel
def kernel0 : Fin 121 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private theorem ker0_c0 : checkKernelSpecChunk 12 3 colsList kernel0List (repSpecsList.drop 0 |>.take 20) = true :=
  kernelBlock0 0 (by decide)
private theorem ker0_c1 : checkKernelSpecChunk 12 3 colsList kernel0List (repSpecsList.drop 20 |>.take 20) = true :=
  kernelBlock1 0 (by decide)
private theorem ker0_c2 : checkKernelSpecChunk 12 3 colsList kernel0List (repSpecsList.drop 40 |>.take 20) = true :=
  kernelBlock2 0 (by decide)
private theorem ker0_c3 : checkKernelSpecChunk 12 3 colsList kernel0List (repSpecsList.drop 60 |>.take 20) = true :=
  kernelBlock3 0 (by decide)
private theorem ker0_c4 : checkKernelSpecChunk 12 3 colsList kernel0List (repSpecsList.drop 80 |>.take 20) = true :=
  kernelBlock4 0 (by decide)
private theorem ker0_c5 : checkKernelSpecChunk 12 3 colsList kernel0List (repSpecsList.drop 100 |>.take 14) = true :=
  kernelBlock5 0 (by decide)
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 12 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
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
    exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c0 _ hmem)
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
      exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c1 _ hmem)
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
        exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c2 _ hmem)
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
          exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c3 _ hmem)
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
            exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c4 _ hmem)
          ·
            have hmem : repSpec i ∈ (repSpecsList.drop 100 |>.take 14) := by
              have heq : repSpec i = (repSpecsList.drop 100 |>.take 14).getD (i.val - 100) ⟨0,0,0,0,0,0,0⟩ := by
                unfold repSpec
                rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
                congr 1; omega
              rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
              exact List.getElem_mem _
            exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c5 _ hmem)

def kernel1List : List Nat := [204, 855, 12, 394, 933, 829, 394, 963, 930, 775, 515, 610, 880, 508, 279, 962, 395, 416, 771, 86, 903, 670, 148, 230, 986, 201, 319, 898, 677, 75, 422, 145, 175, 363, 700, 430, 583, 447, 753, 507, 623, 680, 95, 22, 232, 343, 349, 1005, 643, 698, 251, 494, 929, 306, 114, 938, 269, 363, 946, 234, 651, 911, 324, 234, 249, 610, 364, 109, 305, 770, 590, 14, 672, 76, 90, 593, 386, 643, 932, 805, 667, 301, 843, 958, 683, 829, 37, 693, 375, 794, 400, 149, 816, 244, 239, 367, 494, 698, 184, 27, 415, 648, 182, 858, 364, 482, 840, 54, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel1List_len : kernel1List.length = 121 := by decide +kernel
def kernel1 : Fin 121 → ZMod 1009 := fun i => (kernel1List.getD i.val 0 : ZMod 1009)
private theorem ker1_c0 : checkKernelSpecChunk 12 3 colsList kernel1List (repSpecsList.drop 0 |>.take 20) = true :=
  kernelBlock0 1 (by decide)
private theorem ker1_c1 : checkKernelSpecChunk 12 3 colsList kernel1List (repSpecsList.drop 20 |>.take 20) = true :=
  kernelBlock1 1 (by decide)
private theorem ker1_c2 : checkKernelSpecChunk 12 3 colsList kernel1List (repSpecsList.drop 40 |>.take 20) = true :=
  kernelBlock2 1 (by decide)
private theorem ker1_c3 : checkKernelSpecChunk 12 3 colsList kernel1List (repSpecsList.drop 60 |>.take 20) = true :=
  kernelBlock3 1 (by decide)
private theorem ker1_c4 : checkKernelSpecChunk 12 3 colsList kernel1List (repSpecsList.drop 80 |>.take 20) = true :=
  kernelBlock4 1 (by decide)
private theorem ker1_c5 : checkKernelSpecChunk 12 3 colsList kernel1List (repSpecsList.drop 100 |>.take 14) = true :=
  kernelBlock5 1 (by decide)
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1 = 0 := by
  apply kernel_of_checkKernelSpec 12 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel1List kernel1List_len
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
    exact Nat.beq_eq.mp (List.all_eq_true.mp ker1_c0 _ hmem)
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
      exact Nat.beq_eq.mp (List.all_eq_true.mp ker1_c1 _ hmem)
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
        exact Nat.beq_eq.mp (List.all_eq_true.mp ker1_c2 _ hmem)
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
          exact Nat.beq_eq.mp (List.all_eq_true.mp ker1_c3 _ hmem)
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
            exact Nat.beq_eq.mp (List.all_eq_true.mp ker1_c4 _ hmem)
          ·
            have hmem : repSpec i ∈ (repSpecsList.drop 100 |>.take 14) := by
              have heq : repSpec i = (repSpecsList.drop 100 |>.take 14).getD (i.val - 100) ⟨0,0,0,0,0,0,0⟩ := by
                unfold repSpec
                rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
                congr 1; omega
              rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
              exact List.getElem_mem _
            exact Nat.beq_eq.mp (List.all_eq_true.mp ker1_c5 _ hmem)

def kernel2List : List Nat := [472, 303, 837, 276, 237, 275, 845, 951, 418, 859, 448, 118, 122, 341, 289, 679, 154, 97, 521, 184, 989, 696, 492, 640, 947, 100, 916, 106, 114, 723, 491, 308, 183, 301, 716, 393, 875, 515, 821, 269, 938, 552, 482, 297, 389, 421, 119, 787, 773, 745, 437, 19, 864, 112, 530, 313, 99, 961, 601, 247, 734, 550, 686, 999, 331, 203, 987, 153, 918, 445, 753, 223, 581, 129, 973, 620, 109, 815, 779, 847, 53, 962, 484, 750, 690, 80, 633, 202, 1004, 496, 689, 730, 369, 435, 918, 951, 165, 254, 876, 150, 388, 916, 770, 949, 310, 25, 979, 643, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel2List_len : kernel2List.length = 121 := by decide +kernel
def kernel2 : Fin 121 → ZMod 1009 := fun i => (kernel2List.getD i.val 0 : ZMod 1009)
private theorem ker2_c0 : checkKernelSpecChunk 12 3 colsList kernel2List (repSpecsList.drop 0 |>.take 20) = true :=
  kernelBlock0 2 (by decide)
private theorem ker2_c1 : checkKernelSpecChunk 12 3 colsList kernel2List (repSpecsList.drop 20 |>.take 20) = true :=
  kernelBlock1 2 (by decide)
private theorem ker2_c2 : checkKernelSpecChunk 12 3 colsList kernel2List (repSpecsList.drop 40 |>.take 20) = true :=
  kernelBlock2 2 (by decide)
private theorem ker2_c3 : checkKernelSpecChunk 12 3 colsList kernel2List (repSpecsList.drop 60 |>.take 20) = true :=
  kernelBlock3 2 (by decide)
private theorem ker2_c4 : checkKernelSpecChunk 12 3 colsList kernel2List (repSpecsList.drop 80 |>.take 20) = true :=
  kernelBlock4 2 (by decide)
private theorem ker2_c5 : checkKernelSpecChunk 12 3 colsList kernel2List (repSpecsList.drop 100 |>.take 14) = true :=
  kernelBlock5 2 (by decide)
theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2 = 0 := by
  apply kernel_of_checkKernelSpec 12 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel2List kernel2List_len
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
    exact Nat.beq_eq.mp (List.all_eq_true.mp ker2_c0 _ hmem)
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
      exact Nat.beq_eq.mp (List.all_eq_true.mp ker2_c1 _ hmem)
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
        exact Nat.beq_eq.mp (List.all_eq_true.mp ker2_c2 _ hmem)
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
          exact Nat.beq_eq.mp (List.all_eq_true.mp ker2_c3 _ hmem)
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
            exact Nat.beq_eq.mp (List.all_eq_true.mp ker2_c4 _ hmem)
          ·
            have hmem : repSpec i ∈ (repSpecsList.drop 100 |>.take 14) := by
              have heq : repSpec i = (repSpecsList.drop 100 |>.take 14).getD (i.val - 100) ⟨0,0,0,0,0,0,0⟩ := by
                unfold repSpec
                rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
                congr 1; omega
              rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
              exact List.getElem_mem _
            exact Nat.beq_eq.mp (List.all_eq_true.mp ker2_c5 _ hmem)

def kernel3List : List Nat := [761, 107, 357, 630, 223, 393, 937, 772, 28, 272, 254, 751, 584, 586, 558, 454, 873, 863, 948, 843, 651, 129, 990, 942, 73, 401, 846, 814, 790, 118, 900, 226, 518, 326, 253, 108, 857, 600, 821, 745, 317, 15, 514, 361, 557, 516, 724, 520, 679, 502, 470, 824, 731, 582, 457, 223, 380, 101, 271, 589, 236, 181, 481, 463, 546, 640, 260, 551, 926, 348, 625, 542, 123, 292, 949, 266, 59, 379, 587, 958, 564, 560, 460, 282, 151, 885, 731, 0, 584, 966, 646, 158, 26, 535, 408, 237, 159, 161, 958, 23, 553, 456, 871, 626, 243, 841, 832, 150, 0, 0, 0, 197, 246, 292, 68, 491, 723, 1, 0, 0, 0]
private theorem kernel3List_len : kernel3List.length = 121 := by decide +kernel
def kernel3 : Fin 121 → ZMod 1009 := fun i => (kernel3List.getD i.val 0 : ZMod 1009)
private theorem ker3_c0 : checkKernelSpecChunk 12 3 colsList kernel3List (repSpecsList.drop 0 |>.take 20) = true :=
  kernelBlock0 3 (by decide)
private theorem ker3_c1 : checkKernelSpecChunk 12 3 colsList kernel3List (repSpecsList.drop 20 |>.take 20) = true :=
  kernelBlock1 3 (by decide)
private theorem ker3_c2 : checkKernelSpecChunk 12 3 colsList kernel3List (repSpecsList.drop 40 |>.take 20) = true :=
  kernelBlock2 3 (by decide)
private theorem ker3_c3 : checkKernelSpecChunk 12 3 colsList kernel3List (repSpecsList.drop 60 |>.take 20) = true :=
  kernelBlock3 3 (by decide)
private theorem ker3_c4 : checkKernelSpecChunk 12 3 colsList kernel3List (repSpecsList.drop 80 |>.take 20) = true :=
  kernelBlock4 3 (by decide)
private theorem ker3_c5 : checkKernelSpecChunk 12 3 colsList kernel3List (repSpecsList.drop 100 |>.take 14) = true :=
  kernelBlock5 3 (by decide)
theorem kernel3_ok : reduceMat 1009 rowMatrix *ᵥ kernel3 = 0 := by
  apply kernel_of_checkKernelSpec 12 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel3List kernel3List_len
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
    exact Nat.beq_eq.mp (List.all_eq_true.mp ker3_c0 _ hmem)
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
      exact Nat.beq_eq.mp (List.all_eq_true.mp ker3_c1 _ hmem)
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
        exact Nat.beq_eq.mp (List.all_eq_true.mp ker3_c2 _ hmem)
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
          exact Nat.beq_eq.mp (List.all_eq_true.mp ker3_c3 _ hmem)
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
            exact Nat.beq_eq.mp (List.all_eq_true.mp ker3_c4 _ hmem)
          ·
            have hmem : repSpec i ∈ (repSpecsList.drop 100 |>.take 14) := by
              have heq : repSpec i = (repSpecsList.drop 100 |>.take 14).getD (i.val - 100) ⟨0,0,0,0,0,0,0⟩ := by
                unfold repSpec
                rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
                congr 1; omega
              rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
              exact List.getElem_mem _
            exact Nat.beq_eq.mp (List.all_eq_true.mp ker3_c5 _ hmem)

end
end Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys1_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys1_M.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys1_M.kernel1_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys1_M.kernel2_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys1_M.kernel3_ok
