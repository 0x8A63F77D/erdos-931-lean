module
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KKerProducts
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel5List : List Nat := [384, 468, 670, 21, 754, 427, 33, 596, 710, 468, 817, 901, 439, 947, 206, 725, 987, 282, 244, 1002, 367, 53, 457, 835, 283, 176, 232, 726, 985, 878, 537, 753, 484, 470, 993, 580, 525, 774, 188, 333, 681, 907, 42, 436, 110, 171, 301, 260, 409, 636, 502, 401, 829, 714, 460, 231, 118, 942, 616, 905, 264, 546, 811, 124, 505, 639, 369, 0, 13, 569, 111, 82, 140, 883, 558, 86, 442, 839, 6, 531, 731, 86, 933, 146, 215, 799, 868, 830, 190, 81, 760, 42, 788, 764, 156, 415, 813, 824, 941, 642, 909, 716, 781, 690, 704, 681, 73, 727, 389, 788, 155, 93, 56, 841, 176, 612, 54, 321, 536, 867, 379, 0, 0, 0, 0, 0, 573, 214, 377, 680, 184, 974, 412, 932, 862, 195, 436, 1, 0, 0, 0]
private theorem kernel5List_len : kernel5List.length = 141 := by decide +kernel
def kernel5 : Fin 141 → ZMod 1009 := fun i => (kernel5List.getD i.val 0 : ZMod 1009)
private def checkKerAt_5 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) rs colsList kernel5List % 1009) 0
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
  apply kernel_of_checkKernelSpec 22 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel5List kernel5List_len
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
end Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.kernel5_ok
