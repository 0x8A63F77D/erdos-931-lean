module
public import Erdos931.Integer.Parameters.K6L3D2.IntegerMultiK6L3D2S0BKerProducts
public import Erdos931.Integer.Parameters.K6L3D2.IntegerMultiK6L3D2S0BBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel2List : List Nat := [648, 638, 261, 434, 898, 135, 141, 457, 191, 926, 33, 544, 48, 277, 958, 861, 853, 18, 422, 988, 411, 229, 702, 856, 998, 553, 114, 676, 398, 571, 925, 24, 91, 413, 20, 341, 365, 954, 552, 267, 689, 195, 219, 496, 854, 962, 331, 967, 693, 529, 438, 114, 595, 362, 975, 577, 331, 103, 748, 68, 872, 496, 446, 949, 640, 923, 804, 232, 450, 287, 207, 218, 256, 676, 310, 426, 981, 114, 982, 290, 53, 973, 452, 786, 58, 271, 369, 188, 454, 905, 395, 210, 362, 784, 194, 988, 176, 305, 590, 64, 486, 523, 828, 287, 522, 739, 347, 715, 475, 969, 158, 836, 498, 516, 652, 924, 853, 449, 434, 498, 543, 415, 274, 555, 487, 99, 436, 917, 672, 142, 212, 679, 0, 0, 1, 0, 0, 0, 0]
private theorem kernel2List_len : kernel2List.length = 139 := by decide +kernel
def kernel2 : Fin 139 → ZMod 1009 := fun i => (kernel2List.getD i.val 0 : ZMod 1009)
private def checkKerAt_2 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 6 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 6 rs.i) (tagModNat 3 rs.j) rs colsList kernel2List % 1009) 0
private theorem ker2_c0 : ((List.range 20).all fun off => checkKerAt_2 (0 + off)) = true :=
  kernelBlock0 2 (by decide)
private theorem ker2_c1 : ((List.range 20).all fun off => checkKerAt_2 (20 + off)) = true :=
  kernelBlock1 2 (by decide)
private theorem ker2_c2 : ((List.range 20).all fun off => checkKerAt_2 (40 + off)) = true :=
  kernelBlock2 2 (by decide)
private theorem ker2_c3 : ((List.range 20).all fun off => checkKerAt_2 (60 + off)) = true :=
  kernelBlock3 2 (by decide)
private theorem ker2_c4 : ((List.range 20).all fun off => checkKerAt_2 (80 + off)) = true :=
  kernelBlock4 2 (by decide)
private theorem ker2_c5 : ((List.range 20).all fun off => checkKerAt_2 (100 + off)) = true :=
  kernelBlock5 2 (by decide)
private theorem ker2_c6 : ((List.range 12).all fun off => checkKerAt_2 (120 + off)) = true :=
  kernelBlock6 2 (by decide)
theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2 = 0 := by
  apply kernel_of_checkKernelSpec 6 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel2List kernel2List_len
  intro i
  have hok : checkKerAt_2 i.val = true := by
    by_cases h_0_6 : i.val < 80
    ·
      by_cases h_0_3 : i.val < 40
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
        by_cases h_2_3 : i.val < 60
        ·
          have h := List.all_eq_true.mp ker2_c2 (i.val - 40) (List.mem_range.mpr (by omega))
          rw [show 40 + (i.val - 40) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker2_c3 (i.val - 60) (List.mem_range.mpr (by omega))
          rw [show 60 + (i.val - 60) = i.val by omega] at h
          exact h
    ·
      by_cases h_4_6 : i.val < 120
      ·
        by_cases h_4_5 : i.val < 100
        ·
          have h := List.all_eq_true.mp ker2_c4 (i.val - 80) (List.mem_range.mpr (by omega))
          rw [show 80 + (i.val - 80) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker2_c5 (i.val - 100) (List.mem_range.mpr (by omega))
          rw [show 100 + (i.val - 100) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker2_c6 (i.val - 120) (List.mem_range.mpr (by omega))
        rw [show 120 + (i.val - 120) = i.val by omega] at h
        exact h
  unfold checkKerAt_2 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B

#print axioms Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B.kernel2_ok
