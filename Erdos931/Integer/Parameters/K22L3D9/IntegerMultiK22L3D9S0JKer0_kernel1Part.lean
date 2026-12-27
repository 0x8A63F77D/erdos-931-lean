module
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JKerProducts
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel1List : List Nat := [248, 516, 17, 651, 420, 216, 342, 343, 821, 603, 839, 210, 581, 406, 917, 334, 618, 730, 154, 285, 831, 950, 589, 54, 785, 851, 232, 486, 995, 93, 428, 901, 765, 285, 283, 622, 419, 643, 843, 694, 570, 801, 692, 605, 441, 725, 414, 459, 355, 98, 574, 381, 601, 245, 34, 415, 154, 385, 826, 912, 646, 247, 921, 566, 805, 113, 166, 528, 823, 945, 271, 212, 530, 626, 482, 68, 696, 862, 499, 346, 580, 658, 266, 167, 623, 993, 380, 22, 875, 945, 126, 897, 853, 794, 209, 425, 256, 938, 671, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel1List_len : kernel1List.length = 114 := by decide +kernel
def kernel1 : Fin 114 → ZMod 1009 := fun i => (kernel1List.getD i.val 0 : ZMod 1009)
private def checkKerAt_1 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 22 rs.i) (tagModNat 3 rs.j) rs colsList kernel1List % 1009) 0
private theorem ker1_c0 : ((List.range 20).all fun off => checkKerAt_1 (0 + off)) = true :=
  kernelBlock0 1 (by decide)
private theorem ker1_c1 : ((List.range 20).all fun off => checkKerAt_1 (20 + off)) = true :=
  kernelBlock1 1 (by decide)
private theorem ker1_c2 : ((List.range 20).all fun off => checkKerAt_1 (40 + off)) = true :=
  kernelBlock2 1 (by decide)
private theorem ker1_c3 : ((List.range 20).all fun off => checkKerAt_1 (60 + off)) = true :=
  kernelBlock3 1 (by decide)
private theorem ker1_c4 : ((List.range 19).all fun off => checkKerAt_1 (80 + off)) = true :=
  kernelBlock4 1 (by decide)
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1 = 0 := by
  apply kernel_of_checkKernelSpec 22 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel1List kernel1List_len
  intro i
  have hok : checkKerAt_1 i.val = true := by
    by_cases h_0_4 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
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
        have h := List.all_eq_true.mp ker1_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_4 : i.val < 80
      ·
        have h := List.all_eq_true.mp ker1_c3 (i.val - 60) (List.mem_range.mpr (by omega))
        rw [show 60 + (i.val - 60) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp ker1_c4 (i.val - 80) (List.mem_range.mpr (by omega))
        rw [show 80 + (i.val - 80) = i.val by omega] at h
        exact h
  unfold checkKerAt_1 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J.kernel1_ok
