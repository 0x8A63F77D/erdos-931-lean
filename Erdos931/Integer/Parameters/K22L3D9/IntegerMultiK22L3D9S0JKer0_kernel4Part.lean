module
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JKerProducts
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel4List : List Nat := [895, 46, 714, 498, 645, 362, 306, 183, 245, 499, 629, 491, 767, 761, 315, 902, 757, 946, 0, 37, 880, 816, 286, 694, 937, 369, 813, 224, 672, 653, 85, 67, 77, 943, 236, 877, 632, 82, 867, 12, 470, 1, 259, 786, 316, 84, 858, 556, 687, 960, 606, 863, 544, 17, 231, 981, 42, 567, 759, 321, 692, 942, 254, 194, 175, 148, 169, 82, 939, 883, 395, 171, 636, 504, 815, 846, 360, 276, 952, 660, 793, 979, 634, 868, 180, 906, 121, 936, 84, 887, 765, 525, 239, 694, 373, 683, 486, 239, 201, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel4List_len : kernel4List.length = 114 := by decide +kernel
def kernel4 : Fin 114 → ZMod 1009 := fun i => (kernel4List.getD i.val 0 : ZMod 1009)
private def checkKerAt_4 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 22 rs.i) (tagModNat 3 rs.j) rs colsList kernel4List % 1009) 0
private theorem ker4_c0 : ((List.range 20).all fun off => checkKerAt_4 (0 + off)) = true :=
  kernelBlock0 4 (by decide)
private theorem ker4_c1 : ((List.range 20).all fun off => checkKerAt_4 (20 + off)) = true :=
  kernelBlock1 4 (by decide)
private theorem ker4_c2 : ((List.range 20).all fun off => checkKerAt_4 (40 + off)) = true :=
  kernelBlock2 4 (by decide)
private theorem ker4_c3 : ((List.range 20).all fun off => checkKerAt_4 (60 + off)) = true :=
  kernelBlock3 4 (by decide)
private theorem ker4_c4 : ((List.range 19).all fun off => checkKerAt_4 (80 + off)) = true :=
  kernelBlock4 4 (by decide)
theorem kernel4_ok : reduceMat 1009 rowMatrix *ᵥ kernel4 = 0 := by
  apply kernel_of_checkKernelSpec 22 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel4List kernel4List_len
  intro i
  have hok : checkKerAt_4 i.val = true := by
    by_cases h_0_4 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker4_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker4_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker4_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_4 : i.val < 80
      ·
        have h := List.all_eq_true.mp ker4_c3 (i.val - 60) (List.mem_range.mpr (by omega))
        rw [show 60 + (i.val - 60) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp ker4_c4 (i.val - 80) (List.mem_range.mpr (by omega))
        rw [show 80 + (i.val - 80) = i.val by omega] at h
        exact h
  unfold checkKerAt_4 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J.kernel4_ok
