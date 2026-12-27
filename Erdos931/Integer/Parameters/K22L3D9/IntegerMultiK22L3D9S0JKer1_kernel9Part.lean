module
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JKerProducts
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel9List : List Nat := [980, 343, 472, 688, 606, 222, 510, 575, 193, 635, 56, 515, 1005, 602, 772, 854, 753, 378, 435, 788, 591, 859, 909, 99, 435, 16, 891, 190, 611, 767, 933, 244, 143, 266, 575, 731, 81, 603, 26, 966, 158, 841, 233, 761, 70, 201, 757, 253, 629, 124, 80, 51, 453, 425, 285, 412, 150, 913, 600, 842, 951, 248, 490, 548, 71, 834, 867, 686, 406, 389, 285, 748, 51, 682, 157, 141, 497, 391, 509, 949, 297, 554, 560, 438, 634, 948, 551, 804, 893, 714, 45, 164, 974, 404, 949, 925, 46, 845, 408, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
private theorem kernel9List_len : kernel9List.length = 114 := by decide +kernel
def kernel9 : Fin 114 → ZMod 1009 := fun i => (kernel9List.getD i.val 0 : ZMod 1009)
private def checkKerAt_9 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 22 rs.i) (tagModNat 3 rs.j) rs colsList kernel9List % 1009) 0
private theorem ker9_c0 : ((List.range 20).all fun off => checkKerAt_9 (0 + off)) = true :=
  kernelBlock0 9 (by decide)
private theorem ker9_c1 : ((List.range 20).all fun off => checkKerAt_9 (20 + off)) = true :=
  kernelBlock1 9 (by decide)
private theorem ker9_c2 : ((List.range 20).all fun off => checkKerAt_9 (40 + off)) = true :=
  kernelBlock2 9 (by decide)
private theorem ker9_c3 : ((List.range 20).all fun off => checkKerAt_9 (60 + off)) = true :=
  kernelBlock3 9 (by decide)
private theorem ker9_c4 : ((List.range 19).all fun off => checkKerAt_9 (80 + off)) = true :=
  kernelBlock4 9 (by decide)
theorem kernel9_ok : reduceMat 1009 rowMatrix *ᵥ kernel9 = 0 := by
  apply kernel_of_checkKernelSpec 22 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel9List kernel9List_len
  intro i
  have hok : checkKerAt_9 i.val = true := by
    by_cases h_0_4 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker9_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker9_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker9_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_4 : i.val < 80
      ·
        have h := List.all_eq_true.mp ker9_c3 (i.val - 60) (List.mem_range.mpr (by omega))
        rw [show 60 + (i.val - 60) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp ker9_c4 (i.val - 80) (List.mem_range.mpr (by omega))
        rw [show 80 + (i.val - 80) = i.val by omega] at h
        exact h
  unfold checkKerAt_9 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J.kernel9_ok
