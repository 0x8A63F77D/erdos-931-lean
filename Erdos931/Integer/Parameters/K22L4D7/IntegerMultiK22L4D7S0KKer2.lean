module
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KKerProducts
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel8List : List Nat := [965, 110, 470, 46, 229, 712, 585, 298, 176, 631, 301, 608, 489, 841, 130, 445, 141, 337, 401, 288, 47, 97, 896, 452, 264, 349, 233, 921, 758, 567, 301, 860, 247, 771, 311, 646, 759, 182, 167, 247, 975, 978, 527, 344, 328, 849, 954, 365, 420, 863, 291, 442, 753, 168, 68, 870, 100, 588, 295, 799, 627, 747, 753, 207, 49, 879, 268, 179, 781, 717, 860, 676, 913, 140, 27, 549, 851, 991, 812, 515, 665, 738, 780, 989, 838, 422, 804, 654, 849, 171, 582, 50, 236, 338, 556, 708, 858, 411, 276, 38, 123, 273, 644, 203, 338, 756, 1, 905, 295, 940, 729, 986, 507, 315, 297, 542, 771, 604, 4, 627, 878, 0, 0, 0, 0, 0, 508, 127, 668, 557, 357, 544, 974, 764, 191, 524, 559, 0, 0, 0, 1]
private theorem kernel8List_len : kernel8List.length = 141 := by decide +kernel
def kernel8 : Fin 141 → ZMod 1009 := fun i => (kernel8List.getD i.val 0 : ZMod 1009)
private def checkKerAt_8 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) rs colsList kernel8List % 1009) 0
private theorem ker8_c0 : ((List.range 20).all fun off => checkKerAt_8 (0 + off)) = true :=
  kernelBlock0 8 (by decide)
private theorem ker8_c1 : ((List.range 20).all fun off => checkKerAt_8 (20 + off)) = true :=
  kernelBlock1 8 (by decide)
private theorem ker8_c2 : ((List.range 20).all fun off => checkKerAt_8 (40 + off)) = true :=
  kernelBlock2 8 (by decide)
private theorem ker8_c3 : ((List.range 20).all fun off => checkKerAt_8 (60 + off)) = true :=
  kernelBlock3 8 (by decide)
private theorem ker8_c4 : ((List.range 20).all fun off => checkKerAt_8 (80 + off)) = true :=
  kernelBlock4 8 (by decide)
private theorem ker8_c5 : ((List.range 20).all fun off => checkKerAt_8 (100 + off)) = true :=
  kernelBlock5 8 (by decide)
private theorem ker8_c6 : ((List.range 12).all fun off => checkKerAt_8 (120 + off)) = true :=
  kernelBlock6 8 (by decide)
theorem kernel8_ok : reduceMat 1009 rowMatrix *ᵥ kernel8 = 0 := by
  apply kernel_of_checkKernelSpec 22 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel8List kernel8List_len
  intro i
  have hok : checkKerAt_8 i.val = true := by
    by_cases h_0_6 : i.val < 80
    ·
      by_cases h_0_3 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker8_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker8_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        by_cases h_2_3 : i.val < 60
        ·
          have h := List.all_eq_true.mp ker8_c2 (i.val - 40) (List.mem_range.mpr (by omega))
          rw [show 40 + (i.val - 40) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker8_c3 (i.val - 60) (List.mem_range.mpr (by omega))
          rw [show 60 + (i.val - 60) = i.val by omega] at h
          exact h
    ·
      by_cases h_4_6 : i.val < 120
      ·
        by_cases h_4_5 : i.val < 100
        ·
          have h := List.all_eq_true.mp ker8_c4 (i.val - 80) (List.mem_range.mpr (by omega))
          rw [show 80 + (i.val - 80) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker8_c5 (i.val - 100) (List.mem_range.mpr (by omega))
          rw [show 100 + (i.val - 100) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker8_c6 (i.val - 120) (List.mem_range.mpr (by omega))
        rw [show 120 + (i.val - 120) = i.val by omega] at h
        exact h
  unfold checkKerAt_8 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.kernel8_ok
