module
public import Erdos931.Integer.Parameters.K6L3D2.IntegerMultiK6L3D2S0BKerProducts
public import Erdos931.Integer.Parameters.K6L3D2.IntegerMultiK6L3D2S0BBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel5List : List Nat := [1008, 900, 464, 6, 176, 125, 556, 377, 424, 470, 222, 636, 892, 719, 77, 1000, 845, 763, 518, 321, 91, 407, 753, 190, 0, 235, 610, 334, 692, 331, 922, 726, 186, 493, 492, 772, 287, 134, 157, 821, 65, 560, 865, 404, 818, 136, 681, 765, 332, 715, 1000, 523, 893, 432, 348, 145, 221, 850, 606, 754, 919, 644, 58, 94, 29, 515, 693, 744, 919, 677, 754, 743, 321, 286, 125, 793, 26, 43, 383, 922, 166, 854, 725, 72, 137, 248, 774, 217, 505, 3, 164, 916, 393, 237, 161, 418, 213, 50, 507, 16, 88, 918, 439, 5, 628, 632, 407, 428, 264, 261, 665, 469, 1000, 274, 358, 172, 840, 513, 90, 1006, 913, 7, 910, 692, 540, 878, 942, 211, 175, 569, 0, 0, 0, 0, 0, 0, 0, 1, 0]
private theorem kernel5List_len : kernel5List.length = 139 := by decide +kernel
def kernel5 : Fin 139 → ZMod 1009 := fun i => (kernel5List.getD i.val 0 : ZMod 1009)
private def checkKerAt_5 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 6 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 6 rs.i) (tagModNat 3 rs.j) rs colsList kernel5List % 1009) 0
private theorem ker5_c0 : ((List.range 20).all fun off => checkKerAt_5 (0 + off)) = true :=
  kernelBlock0 5 (by decide)
private theorem ker5_c1 : ((List.range 20).all fun off => checkKerAt_5 (20 + off)) = true :=
  kernelBlock1 5 (by decide)
private theorem ker5_c2 : ((List.range 20).all fun off => checkKerAt_5 (40 + off)) = true :=
  kernelBlock2 5 (by decide)
private theorem ker5_c3 : ((List.range 20).all fun off => checkKerAt_5 (60 + off)) = true :=
  kernelBlock3 5 (by decide)
private theorem ker5_c4 : ((List.range 20).all fun off => checkKerAt_5 (80 + off)) = true :=
  kernelBlock4 5 (by decide)
private theorem ker5_c5 : ((List.range 20).all fun off => checkKerAt_5 (100 + off)) = true :=
  kernelBlock5 5 (by decide)
private theorem ker5_c6 : ((List.range 12).all fun off => checkKerAt_5 (120 + off)) = true :=
  kernelBlock6 5 (by decide)
theorem kernel5_ok : reduceMat 1009 rowMatrix *ᵥ kernel5 = 0 := by
  apply kernel_of_checkKernelSpec 6 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel5List kernel5List_len
  intro i
  have hok : checkKerAt_5 i.val = true := by
    by_cases h_0_6 : i.val < 80
    ·
      by_cases h_0_3 : i.val < 40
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
        by_cases h_2_3 : i.val < 60
        ·
          have h := List.all_eq_true.mp ker5_c2 (i.val - 40) (List.mem_range.mpr (by omega))
          rw [show 40 + (i.val - 40) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker5_c3 (i.val - 60) (List.mem_range.mpr (by omega))
          rw [show 60 + (i.val - 60) = i.val by omega] at h
          exact h
    ·
      by_cases h_4_6 : i.val < 120
      ·
        by_cases h_4_5 : i.val < 100
        ·
          have h := List.all_eq_true.mp ker5_c4 (i.val - 80) (List.mem_range.mpr (by omega))
          rw [show 80 + (i.val - 80) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker5_c5 (i.val - 100) (List.mem_range.mpr (by omega))
          rw [show 100 + (i.val - 100) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker5_c6 (i.val - 120) (List.mem_range.mpr (by omega))
        rw [show 120 + (i.val - 120) = i.val by omega] at h
        exact h
  unfold checkKerAt_5 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B

#print axioms Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B.kernel5_ok
