module
public import Erdos931.Integer.Parameters.K6L3D2.IntegerMultiK6L3D2S0BKerProducts
public import Erdos931.Integer.Parameters.K6L3D2.IntegerMultiK6L3D2S0BBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel1List : List Nat := [508, 179, 411, 614, 676, 545, 288, 7, 763, 332, 732, 810, 19, 833, 664, 126, 761, 788, 492, 110, 943, 309, 721, 237, 314, 2, 446, 379, 403, 555, 202, 144, 608, 332, 664, 438, 809, 431, 957, 285, 42, 912, 357, 41, 185, 905, 351, 870, 697, 796, 843, 660, 332, 126, 391, 405, 682, 445, 126, 550, 141, 644, 213, 746, 307, 369, 888, 160, 784, 197, 686, 195, 953, 433, 801, 7, 874, 404, 821, 417, 180, 298, 620, 725, 925, 845, 519, 399, 554, 272, 19, 387, 48, 559, 734, 382, 972, 934, 148, 216, 852, 940, 477, 340, 439, 944, 433, 664, 241, 765, 459, 917, 396, 72, 937, 414, 390, 111, 144, 922, 129, 257, 124, 395, 499, 239, 438, 333, 814, 660, 631, 965, 0, 1, 0, 0, 0, 0, 0]
private theorem kernel1List_len : kernel1List.length = 139 := by decide +kernel
def kernel1 : Fin 139 → ZMod 1009 := fun i => (kernel1List.getD i.val 0 : ZMod 1009)
private def checkKerAt_1 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 6 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 6 rs.i) (tagModNat 3 rs.j) rs colsList kernel1List % 1009) 0
private theorem ker1_c0 : ((List.range 20).all fun off => checkKerAt_1 (0 + off)) = true :=
  kernelBlock0 1 (by decide)
private theorem ker1_c1 : ((List.range 20).all fun off => checkKerAt_1 (20 + off)) = true :=
  kernelBlock1 1 (by decide)
private theorem ker1_c2 : ((List.range 20).all fun off => checkKerAt_1 (40 + off)) = true :=
  kernelBlock2 1 (by decide)
private theorem ker1_c3 : ((List.range 20).all fun off => checkKerAt_1 (60 + off)) = true :=
  kernelBlock3 1 (by decide)
private theorem ker1_c4 : ((List.range 20).all fun off => checkKerAt_1 (80 + off)) = true :=
  kernelBlock4 1 (by decide)
private theorem ker1_c5 : ((List.range 20).all fun off => checkKerAt_1 (100 + off)) = true :=
  kernelBlock5 1 (by decide)
private theorem ker1_c6 : ((List.range 12).all fun off => checkKerAt_1 (120 + off)) = true :=
  kernelBlock6 1 (by decide)
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1 = 0 := by
  apply kernel_of_checkKernelSpec 6 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel1List kernel1List_len
  intro i
  have hok : checkKerAt_1 i.val = true := by
    by_cases h_0_6 : i.val < 80
    ·
      by_cases h_0_3 : i.val < 40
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
        by_cases h_2_3 : i.val < 60
        ·
          have h := List.all_eq_true.mp ker1_c2 (i.val - 40) (List.mem_range.mpr (by omega))
          rw [show 40 + (i.val - 40) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker1_c3 (i.val - 60) (List.mem_range.mpr (by omega))
          rw [show 60 + (i.val - 60) = i.val by omega] at h
          exact h
    ·
      by_cases h_4_6 : i.val < 120
      ·
        by_cases h_4_5 : i.val < 100
        ·
          have h := List.all_eq_true.mp ker1_c4 (i.val - 80) (List.mem_range.mpr (by omega))
          rw [show 80 + (i.val - 80) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker1_c5 (i.val - 100) (List.mem_range.mpr (by omega))
          rw [show 100 + (i.val - 100) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker1_c6 (i.val - 120) (List.mem_range.mpr (by omega))
        rw [show 120 + (i.val - 120) = i.val by omega] at h
        exact h
  unfold checkKerAt_1 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B

#print axioms Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B.kernel1_ok
