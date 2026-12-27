module
public import Erdos931.Integer.Parameters.K7L4D2.IntegerMultiK7L4D2S1EKerProducts
public import Erdos931.Integer.Parameters.K7L4D2.IntegerMultiK7L4D2S1EBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel0List : List Nat := [766, 324, 863, 265, 767, 355, 672, 381, 175, 762, 579, 134, 0, 412, 114, 760, 234, 176, 0, 0, 829, 508, 890, 530, 717, 234, 522, 362, 654, 479, 842, 954, 0, 0, 0, 0, 802, 17, 792, 962, 48, 810, 516, 852, 872, 26, 370, 447, 330, 813, 508, 696, 671, 979, 0, 0, 609, 150, 189, 313, 948, 374, 620, 712, 42, 72, 718, 254, 0, 0, 0, 0, 978, 533, 419, 749, 877, 114, 362, 862, 931, 77, 704, 831, 524, 64, 723, 784, 953, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel0List_len : kernel0List.length = 108 := by decide +kernel
def kernel0 : Fin 108 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private theorem ker0_c0 : checkKernelSpecChunk 7 4 colsList kernel0List (repSpecsList.drop 0 |>.take 20) = true :=
  kernelBlock0 0 (by decide)
private theorem ker0_c1 : checkKernelSpecChunk 7 4 colsList kernel0List (repSpecsList.drop 20 |>.take 20) = true :=
  kernelBlock1 0 (by decide)
private theorem ker0_c2 : checkKernelSpecChunk 7 4 colsList kernel0List (repSpecsList.drop 40 |>.take 20) = true :=
  kernelBlock2 0 (by decide)
private theorem ker0_c3 : checkKernelSpecChunk 7 4 colsList kernel0List (repSpecsList.drop 60 |>.take 20) = true :=
  kernelBlock3 0 (by decide)
private theorem ker0_c4 : checkKernelSpecChunk 7 4 colsList kernel0List (repSpecsList.drop 80 |>.take 18) = true :=
  kernelBlock4 0 (by decide)
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 7 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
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
          have hmem : repSpec i ∈ (repSpecsList.drop 80 |>.take 18) := by
            have heq : repSpec i = (repSpecsList.drop 80 |>.take 18).getD (i.val - 80) ⟨0,0,0,0,0,0,0⟩ := by
              unfold repSpec
              rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
            exact List.getElem_mem _
          exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c4 _ hmem)

def kernel1List : List Nat := [688, 214, 151, 756, 852, 142, 825, 903, 549, 1002, 380, 388, 888, 844, 554, 330, 553, 873, 0, 0, 139, 429, 672, 242, 350, 196, 596, 650, 505, 146, 704, 238, 0, 0, 0, 0, 986, 444, 475, 889, 505, 445, 739, 49, 952, 884, 547, 43, 710, 808, 484, 536, 250, 464, 0, 0, 821, 202, 641, 663, 40, 978, 748, 585, 438, 425, 382, 125, 0, 0, 0, 0, 635, 844, 610, 223, 413, 460, 180, 710, 707, 661, 1, 475, 915, 833, 0, 0, 0, 0, 0, 0, 723, 784, 953, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel1List_len : kernel1List.length = 108 := by decide +kernel
def kernel1 : Fin 108 → ZMod 1009 := fun i => (kernel1List.getD i.val 0 : ZMod 1009)
private theorem ker1_c0 : checkKernelSpecChunk 7 4 colsList kernel1List (repSpecsList.drop 0 |>.take 20) = true :=
  kernelBlock0 1 (by decide)
private theorem ker1_c1 : checkKernelSpecChunk 7 4 colsList kernel1List (repSpecsList.drop 20 |>.take 20) = true :=
  kernelBlock1 1 (by decide)
private theorem ker1_c2 : checkKernelSpecChunk 7 4 colsList kernel1List (repSpecsList.drop 40 |>.take 20) = true :=
  kernelBlock2 1 (by decide)
private theorem ker1_c3 : checkKernelSpecChunk 7 4 colsList kernel1List (repSpecsList.drop 60 |>.take 20) = true :=
  kernelBlock3 1 (by decide)
private theorem ker1_c4 : checkKernelSpecChunk 7 4 colsList kernel1List (repSpecsList.drop 80 |>.take 18) = true :=
  kernelBlock4 1 (by decide)
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1 = 0 := by
  apply kernel_of_checkKernelSpec 7 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel1List kernel1List_len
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
          have hmem : repSpec i ∈ (repSpecsList.drop 80 |>.take 18) := by
            have heq : repSpec i = (repSpecsList.drop 80 |>.take 18).getD (i.val - 80) ⟨0,0,0,0,0,0,0⟩ := by
              unfold repSpec
              rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
            exact List.getElem_mem _
          exact Nat.beq_eq.mp (List.all_eq_true.mp ker1_c4 _ hmem)

def kernel2List : List Nat := [771, 563, 796, 5, 481, 427, 11, 904, 154, 923, 326, 623, 727, 407, 484, 536, 250, 464, 0, 0, 1, 762, 138, 325, 179, 147, 346, 561, 400, 481, 914, 809, 0, 0, 0, 0, 172, 817, 518, 798, 471, 635, 93, 388, 373, 192, 776, 763, 541, 61, 89, 257, 342, 102, 0, 0, 578, 155, 514, 250, 989, 731, 202, 792, 658, 569, 73, 122, 0, 0, 0, 0, 978, 471, 903, 910, 162, 591, 897, 441, 698, 990, 663, 804, 223, 827, 0, 0, 0, 0, 0, 0, 128, 231, 675, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel2List_len : kernel2List.length = 108 := by decide +kernel
def kernel2 : Fin 108 → ZMod 1009 := fun i => (kernel2List.getD i.val 0 : ZMod 1009)
private theorem ker2_c0 : checkKernelSpecChunk 7 4 colsList kernel2List (repSpecsList.drop 0 |>.take 20) = true :=
  kernelBlock0 2 (by decide)
private theorem ker2_c1 : checkKernelSpecChunk 7 4 colsList kernel2List (repSpecsList.drop 20 |>.take 20) = true :=
  kernelBlock1 2 (by decide)
private theorem ker2_c2 : checkKernelSpecChunk 7 4 colsList kernel2List (repSpecsList.drop 40 |>.take 20) = true :=
  kernelBlock2 2 (by decide)
private theorem ker2_c3 : checkKernelSpecChunk 7 4 colsList kernel2List (repSpecsList.drop 60 |>.take 20) = true :=
  kernelBlock3 2 (by decide)
private theorem ker2_c4 : checkKernelSpecChunk 7 4 colsList kernel2List (repSpecsList.drop 80 |>.take 18) = true :=
  kernelBlock4 2 (by decide)
theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2 = 0 := by
  apply kernel_of_checkKernelSpec 7 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel2List kernel2List_len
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
          have hmem : repSpec i ∈ (repSpecsList.drop 80 |>.take 18) := by
            have heq : repSpec i = (repSpecsList.drop 80 |>.take 18).getD (i.val - 80) ⟨0,0,0,0,0,0,0⟩ := by
              unfold repSpec
              rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
            exact List.getElem_mem _
          exact Nat.beq_eq.mp (List.all_eq_true.mp ker2_c4 _ hmem)

def kernel3List : List Nat := [643, 152, 878, 127, 602, 715, 772, 267, 587, 349, 87, 275, 249, 137, 774, 115, 208, 717, 0, 0, 907, 850, 133, 368, 597, 309, 340, 352, 842, 628, 358, 645, 0, 0, 0, 0, 987, 67, 389, 961, 892, 907, 834, 598, 541, 853, 505, 266, 995, 118, 615, 64, 572, 206, 0, 0, 87, 739, 929, 61, 149, 729, 332, 589, 436, 248, 1002, 659, 0, 0, 0, 0, 134, 794, 589, 5, 797, 409, 48, 357, 552, 54, 1, 648, 604, 328, 0, 0, 0, 0, 0, 0, 331, 653, 698, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel3List_len : kernel3List.length = 108 := by decide +kernel
def kernel3 : Fin 108 → ZMod 1009 := fun i => (kernel3List.getD i.val 0 : ZMod 1009)
private theorem ker3_c0 : checkKernelSpecChunk 7 4 colsList kernel3List (repSpecsList.drop 0 |>.take 20) = true :=
  kernelBlock0 3 (by decide)
private theorem ker3_c1 : checkKernelSpecChunk 7 4 colsList kernel3List (repSpecsList.drop 20 |>.take 20) = true :=
  kernelBlock1 3 (by decide)
private theorem ker3_c2 : checkKernelSpecChunk 7 4 colsList kernel3List (repSpecsList.drop 40 |>.take 20) = true :=
  kernelBlock2 3 (by decide)
private theorem ker3_c3 : checkKernelSpecChunk 7 4 colsList kernel3List (repSpecsList.drop 60 |>.take 20) = true :=
  kernelBlock3 3 (by decide)
private theorem ker3_c4 : checkKernelSpecChunk 7 4 colsList kernel3List (repSpecsList.drop 80 |>.take 18) = true :=
  kernelBlock4 3 (by decide)
theorem kernel3_ok : reduceMat 1009 rowMatrix *ᵥ kernel3 = 0 := by
  apply kernel_of_checkKernelSpec 7 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel3List kernel3List_len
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
          have hmem : repSpec i ∈ (repSpecsList.drop 80 |>.take 18) := by
            have heq : repSpec i = (repSpecsList.drop 80 |>.take 18).getD (i.val - 80) ⟨0,0,0,0,0,0,0⟩ := by
              unfold repSpec
              rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
            exact List.getElem_mem _
          exact Nat.beq_eq.mp (List.all_eq_true.mp ker3_c4 _ hmem)

def kernel4List : List Nat := [272, 412, 1, 946, 827, 340, 48, 960, 187, 848, 568, 351, 986, 203, 31, 543, 754, 455, 0, 0, 814, 317, 661, 519, 216, 659, 83, 465, 552, 41, 639, 651, 0, 0, 0, 0, 214, 736, 48, 641, 881, 299, 946, 43, 740, 762, 307, 155, 514, 480, 867, 735, 452, 64, 0, 0, 200, 406, 304, 36, 833, 1006, 585, 157, 275, 34, 287, 272, 0, 0, 0, 0, 696, 575, 820, 77, 776, 714, 58, 581, 121, 816, 329, 726, 773, 219, 0, 0, 0, 0, 0, 0, 855, 986, 390, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel4List_len : kernel4List.length = 108 := by decide +kernel
def kernel4 : Fin 108 → ZMod 1009 := fun i => (kernel4List.getD i.val 0 : ZMod 1009)
private theorem ker4_c0 : checkKernelSpecChunk 7 4 colsList kernel4List (repSpecsList.drop 0 |>.take 20) = true :=
  kernelBlock0 4 (by decide)
private theorem ker4_c1 : checkKernelSpecChunk 7 4 colsList kernel4List (repSpecsList.drop 20 |>.take 20) = true :=
  kernelBlock1 4 (by decide)
private theorem ker4_c2 : checkKernelSpecChunk 7 4 colsList kernel4List (repSpecsList.drop 40 |>.take 20) = true :=
  kernelBlock2 4 (by decide)
private theorem ker4_c3 : checkKernelSpecChunk 7 4 colsList kernel4List (repSpecsList.drop 60 |>.take 20) = true :=
  kernelBlock3 4 (by decide)
private theorem ker4_c4 : checkKernelSpecChunk 7 4 colsList kernel4List (repSpecsList.drop 80 |>.take 18) = true :=
  kernelBlock4 4 (by decide)
theorem kernel4_ok : reduceMat 1009 rowMatrix *ᵥ kernel4 = 0 := by
  apply kernel_of_checkKernelSpec 7 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel4List kernel4List_len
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
          have hmem : repSpec i ∈ (repSpecsList.drop 80 |>.take 18) := by
            have heq : repSpec i = (repSpecsList.drop 80 |>.take 18).getD (i.val - 80) ⟨0,0,0,0,0,0,0⟩ := by
              unfold repSpec
              rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
            exact List.getElem_mem _
          exact Nat.beq_eq.mp (List.all_eq_true.mp ker4_c4 _ hmem)

end
end Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E

#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E.kernel1_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E.kernel2_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E.kernel3_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys1_E.kernel4_ok
