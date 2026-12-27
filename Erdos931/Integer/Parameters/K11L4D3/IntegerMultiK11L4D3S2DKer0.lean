module
public import Erdos931.Integer.Parameters.K11L4D3.IntegerMultiK11L4D3S2DKerProducts
public import Erdos931.Integer.Parameters.K11L4D3.IntegerMultiK11L4D3S2DBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK11L4D3.Sys2_D
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel0List : List Nat := [765, 876, 899, 82, 933, 399, 973, 427, 757, 358, 407, 216, 498, 628, 786, 0, 0, 0, 59, 174, 252, 646, 154, 365, 669, 0, 0, 0, 0, 0, 700, 594, 376, 510, 139, 957, 244, 730, 0, 0, 0, 0, 0, 0, 0, 849, 720, 811, 48, 97, 793, 0, 0, 0, 538, 532, 15, 529, 869, 809, 1, 0, 0, 0, 0, 0]
private theorem kernel0List_len : kernel0List.length = 66 := by decide +kernel
def kernel0 : Fin 66 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private theorem ker0_c0 : checkKernelSpecChunk 11 4 colsList kernel0List (repSpecsList.drop 0 |>.take 20) = true :=
  kernelBlock0 0 (by decide)
private theorem ker0_c1 : checkKernelSpecChunk 11 4 colsList kernel0List (repSpecsList.drop 20 |>.take 20) = true :=
  kernelBlock1 0 (by decide)
private theorem ker0_c2 : checkKernelSpecChunk 11 4 colsList kernel0List (repSpecsList.drop 40 |>.take 20) = true :=
  kernelBlock2 0 (by decide)
private theorem ker0_c3 : checkKernelSpecChunk 11 4 colsList kernel0List (repSpecsList.drop 60 |>.take 2) = true :=
  kernelBlock3 0 (by decide)
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 11 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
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
        have hmem : repSpec i ∈ (repSpecsList.drop 60 |>.take 2) := by
          have heq : repSpec i = (repSpecsList.drop 60 |>.take 2).getD (i.val - 60) ⟨0,0,0,0,0,0,0⟩ := by
            unfold repSpec
            rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
            congr 1; omega
          rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
          exact List.getElem_mem _
        exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c3 _ hmem)

def kernel1List : List Nat := [673, 194, 25, 737, 817, 983, 61, 732, 745, 16, 940, 16, 367, 24, 781, 18, 357, 95, 67, 185, 661, 555, 201, 481, 1007, 701, 295, 399, 791, 823, 403, 840, 964, 797, 886, 945, 425, 472, 395, 8, 171, 811, 21, 20, 940, 546, 276, 290, 899, 501, 26, 193, 833, 959, 924, 472, 30, 644, 947, 625, 0, 677, 963, 1, 0, 0]
private theorem kernel1List_len : kernel1List.length = 66 := by decide +kernel
def kernel1 : Fin 66 → ZMod 1009 := fun i => (kernel1List.getD i.val 0 : ZMod 1009)
private theorem ker1_c0 : checkKernelSpecChunk 11 4 colsList kernel1List (repSpecsList.drop 0 |>.take 20) = true :=
  kernelBlock0 1 (by decide)
private theorem ker1_c1 : checkKernelSpecChunk 11 4 colsList kernel1List (repSpecsList.drop 20 |>.take 20) = true :=
  kernelBlock1 1 (by decide)
private theorem ker1_c2 : checkKernelSpecChunk 11 4 colsList kernel1List (repSpecsList.drop 40 |>.take 20) = true :=
  kernelBlock2 1 (by decide)
private theorem ker1_c3 : checkKernelSpecChunk 11 4 colsList kernel1List (repSpecsList.drop 60 |>.take 2) = true :=
  kernelBlock3 1 (by decide)
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1 = 0 := by
  apply kernel_of_checkKernelSpec 11 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel1List kernel1List_len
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
        have hmem : repSpec i ∈ (repSpecsList.drop 60 |>.take 2) := by
          have heq : repSpec i = (repSpecsList.drop 60 |>.take 2).getD (i.val - 60) ⟨0,0,0,0,0,0,0⟩ := by
            unfold repSpec
            rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
            congr 1; omega
          rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
          exact List.getElem_mem _
        exact Nat.beq_eq.mp (List.all_eq_true.mp ker1_c3 _ hmem)

def kernel2List : List Nat := [401, 320, 590, 540, 443, 255, 23, 703, 424, 498, 402, 743, 909, 929, 665, 847, 565, 945, 476, 948, 541, 184, 667, 307, 609, 805, 606, 912, 137, 953, 495, 930, 212, 263, 469, 307, 906, 788, 723, 715, 268, 40, 274, 457, 172, 303, 298, 21, 752, 350, 9, 932, 505, 902, 991, 356, 754, 756, 285, 340, 0, 210, 594, 0, 1, 0]
private theorem kernel2List_len : kernel2List.length = 66 := by decide +kernel
def kernel2 : Fin 66 → ZMod 1009 := fun i => (kernel2List.getD i.val 0 : ZMod 1009)
private theorem ker2_c0 : checkKernelSpecChunk 11 4 colsList kernel2List (repSpecsList.drop 0 |>.take 20) = true :=
  kernelBlock0 2 (by decide)
private theorem ker2_c1 : checkKernelSpecChunk 11 4 colsList kernel2List (repSpecsList.drop 20 |>.take 20) = true :=
  kernelBlock1 2 (by decide)
private theorem ker2_c2 : checkKernelSpecChunk 11 4 colsList kernel2List (repSpecsList.drop 40 |>.take 20) = true :=
  kernelBlock2 2 (by decide)
private theorem ker2_c3 : checkKernelSpecChunk 11 4 colsList kernel2List (repSpecsList.drop 60 |>.take 2) = true :=
  kernelBlock3 2 (by decide)
theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2 = 0 := by
  apply kernel_of_checkKernelSpec 11 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel2List kernel2List_len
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
        have hmem : repSpec i ∈ (repSpecsList.drop 60 |>.take 2) := by
          have heq : repSpec i = (repSpecsList.drop 60 |>.take 2).getD (i.val - 60) ⟨0,0,0,0,0,0,0⟩ := by
            unfold repSpec
            rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
            congr 1; omega
          rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
          exact List.getElem_mem _
        exact Nat.beq_eq.mp (List.all_eq_true.mp ker2_c3 _ hmem)

def kernel3List : List Nat := [317, 803, 349, 710, 759, 751, 382, 610, 315, 70, 787, 756, 202, 823, 639, 869, 616, 549, 340, 516, 550, 345, 650, 42, 941, 305, 439, 1007, 120, 565, 936, 167, 530, 579, 219, 547, 863, 997, 948, 674, 812, 462, 541, 327, 781, 305, 129, 1008, 716, 236, 508, 276, 909, 206, 790, 827, 827, 948, 798, 672, 0, 185, 734, 0, 0, 1]
private theorem kernel3List_len : kernel3List.length = 66 := by decide +kernel
def kernel3 : Fin 66 → ZMod 1009 := fun i => (kernel3List.getD i.val 0 : ZMod 1009)
private theorem ker3_c0 : checkKernelSpecChunk 11 4 colsList kernel3List (repSpecsList.drop 0 |>.take 20) = true :=
  kernelBlock0 3 (by decide)
private theorem ker3_c1 : checkKernelSpecChunk 11 4 colsList kernel3List (repSpecsList.drop 20 |>.take 20) = true :=
  kernelBlock1 3 (by decide)
private theorem ker3_c2 : checkKernelSpecChunk 11 4 colsList kernel3List (repSpecsList.drop 40 |>.take 20) = true :=
  kernelBlock2 3 (by decide)
private theorem ker3_c3 : checkKernelSpecChunk 11 4 colsList kernel3List (repSpecsList.drop 60 |>.take 2) = true :=
  kernelBlock3 3 (by decide)
theorem kernel3_ok : reduceMat 1009 rowMatrix *ᵥ kernel3 = 0 := by
  apply kernel_of_checkKernelSpec 11 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel3List kernel3List_len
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
        have hmem : repSpec i ∈ (repSpecsList.drop 60 |>.take 2) := by
          have heq : repSpec i = (repSpecsList.drop 60 |>.take 2).getD (i.val - 60) ⟨0,0,0,0,0,0,0⟩ := by
            unfold repSpec
            rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
            congr 1; omega
          rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
          exact List.getElem_mem _
        exact Nat.beq_eq.mp (List.all_eq_true.mp ker3_c3 _ hmem)

end
end Conjectures.Erdos.P931.IntegerMultiK11L4D3.Sys2_D

#print axioms Conjectures.Erdos.P931.IntegerMultiK11L4D3.Sys2_D.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK11L4D3.Sys2_D.kernel1_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK11L4D3.Sys2_D.kernel2_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK11L4D3.Sys2_D.kernel3_ok
