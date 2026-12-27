module
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DKerProducts
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel6List : List Nat := [607, 66, 658, 954, 747, 65, 665, 991, 344, 910, 900, 465, 741, 856, 443, 181, 990, 935, 410, 28, 767, 641, 289, 373, 599, 134, 848, 600, 879, 0, 14, 29, 611, 9, 530, 1008, 31, 408, 741, 353, 54, 1, 479, 12, 208, 341, 777, 782, 135, 45, 312, 589, 103, 674, 999, 978, 558, 179, 669, 135, 543, 785, 1003, 19, 783, 188, 360, 72, 979, 144, 786, 979, 435, 73, 532, 602, 227, 276, 493, 848, 651, 839, 959, 702, 690, 566, 355, 149, 732, 796, 324, 380, 865, 77, 656, 119, 799, 991, 786, 392, 614, 0, 0, 0, 0, 426, 580, 96, 820, 147, 45, 894, 123, 397, 0, 0, 1]
private theorem kernel6List_len : kernel6List.length = 117 := by decide +kernel
def kernel6 : Fin 117 → ZMod 1009 := fun i => (kernel6List.getD i.val 0 : ZMod 1009)
private def checkKerAt_6 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 19 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 19 rs.i) (tagModNat 4 rs.j) rs colsList kernel6List % 1009) 0
private theorem ker6_c0 : ((List.range 20).all fun off => checkKerAt_6 (0 + off)) = true :=
  kernelBlock0 6 (by decide)
private theorem ker6_c1 : ((List.range 20).all fun off => checkKerAt_6 (20 + off)) = true :=
  kernelBlock1 6 (by decide)
private theorem ker6_c2 : ((List.range 20).all fun off => checkKerAt_6 (40 + off)) = true :=
  kernelBlock2 6 (by decide)
private theorem ker6_c3 : ((List.range 20).all fun off => checkKerAt_6 (60 + off)) = true :=
  kernelBlock3 6 (by decide)
private theorem ker6_c4 : ((List.range 20).all fun off => checkKerAt_6 (80 + off)) = true :=
  kernelBlock4 6 (by decide)
private theorem ker6_c5 : ((List.range 10).all fun off => checkKerAt_6 (100 + off)) = true :=
  kernelBlock5 6 (by decide)
theorem kernel6_ok : reduceMat 1009 rowMatrix *ᵥ kernel6 = 0 := by
  apply kernel_of_checkKernelSpec 19 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel6List kernel6List_len
  intro i
  have hok : checkKerAt_6 i.val = true := by
    by_cases h_0_5 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker6_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker6_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker6_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_5 : i.val < 100
      ·
        by_cases h_3_4 : i.val < 80
        ·
          have h := List.all_eq_true.mp ker6_c3 (i.val - 60) (List.mem_range.mpr (by omega))
          rw [show 60 + (i.val - 60) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker6_c4 (i.val - 80) (List.mem_range.mpr (by omega))
          rw [show 80 + (i.val - 80) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker6_c5 (i.val - 100) (List.mem_range.mpr (by omega))
        rw [show 100 + (i.val - 100) = i.val by omega] at h
        exact h
  unfold checkKerAt_6 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D

#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D.kernel6_ok
