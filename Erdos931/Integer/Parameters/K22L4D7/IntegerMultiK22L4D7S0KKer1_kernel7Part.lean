module
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KKerProducts
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel7List : List Nat := [494, 263, 350, 953, 521, 855, 324, 510, 898, 479, 754, 738, 591, 250, 682, 649, 857, 473, 942, 221, 431, 1005, 810, 556, 1002, 319, 621, 971, 262, 880, 40, 917, 89, 547, 543, 429, 948, 782, 216, 907, 527, 398, 811, 433, 91, 554, 311, 247, 1005, 463, 99, 40, 45, 475, 710, 938, 595, 14, 745, 218, 149, 751, 882, 312, 576, 584, 237, 18, 597, 197, 442, 184, 259, 109, 1003, 590, 897, 37, 253, 946, 221, 23, 839, 657, 616, 346, 953, 151, 735, 428, 676, 371, 1005, 647, 514, 318, 20, 860, 568, 305, 333, 365, 753, 423, 549, 481, 221, 426, 257, 446, 508, 120, 841, 498, 874, 842, 299, 617, 734, 819, 681, 0, 0, 0, 0, 0, 944, 916, 496, 577, 973, 341, 30, 848, 4, 784, 877, 0, 0, 1, 0]
private theorem kernel7List_len : kernel7List.length = 141 := by decide +kernel
def kernel7 : Fin 141 → ZMod 1009 := fun i => (kernel7List.getD i.val 0 : ZMod 1009)
private def checkKerAt_7 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) rs colsList kernel7List % 1009) 0
private theorem ker7_c0 : ((List.range 20).all fun off => checkKerAt_7 (0 + off)) = true :=
  kernelBlock0 7 (by decide)
private theorem ker7_c1 : ((List.range 20).all fun off => checkKerAt_7 (20 + off)) = true :=
  kernelBlock1 7 (by decide)
private theorem ker7_c2 : ((List.range 20).all fun off => checkKerAt_7 (40 + off)) = true :=
  kernelBlock2 7 (by decide)
private theorem ker7_c3 : ((List.range 20).all fun off => checkKerAt_7 (60 + off)) = true :=
  kernelBlock3 7 (by decide)
private theorem ker7_c4 : ((List.range 20).all fun off => checkKerAt_7 (80 + off)) = true :=
  kernelBlock4 7 (by decide)
private theorem ker7_c5 : ((List.range 20).all fun off => checkKerAt_7 (100 + off)) = true :=
  kernelBlock5 7 (by decide)
private theorem ker7_c6 : ((List.range 12).all fun off => checkKerAt_7 (120 + off)) = true :=
  kernelBlock6 7 (by decide)
theorem kernel7_ok : reduceMat 1009 rowMatrix *ᵥ kernel7 = 0 := by
  apply kernel_of_checkKernelSpec 22 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel7List kernel7List_len
  intro i
  have hok : checkKerAt_7 i.val = true := by
    by_cases h_0_6 : i.val < 80
    ·
      by_cases h_0_3 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker7_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker7_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        by_cases h_2_3 : i.val < 60
        ·
          have h := List.all_eq_true.mp ker7_c2 (i.val - 40) (List.mem_range.mpr (by omega))
          rw [show 40 + (i.val - 40) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker7_c3 (i.val - 60) (List.mem_range.mpr (by omega))
          rw [show 60 + (i.val - 60) = i.val by omega] at h
          exact h
    ·
      by_cases h_4_6 : i.val < 120
      ·
        by_cases h_4_5 : i.val < 100
        ·
          have h := List.all_eq_true.mp ker7_c4 (i.val - 80) (List.mem_range.mpr (by omega))
          rw [show 80 + (i.val - 80) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker7_c5 (i.val - 100) (List.mem_range.mpr (by omega))
          rw [show 100 + (i.val - 100) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker7_c6 (i.val - 120) (List.mem_range.mpr (by omega))
        rw [show 120 + (i.val - 120) = i.val by omega] at h
        exact h
  unfold checkKerAt_7 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.kernel7_ok
