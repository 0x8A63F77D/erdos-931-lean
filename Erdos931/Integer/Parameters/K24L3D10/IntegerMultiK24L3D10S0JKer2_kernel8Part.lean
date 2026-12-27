module
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JKerProducts
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel8List : List Nat := [863, 239, 841, 333, 624, 391, 467, 929, 9, 101, 475, 956, 303, 435, 111, 242, 922, 718, 65, 173, 600, 309, 445, 332, 964, 318, 39, 306, 835, 330, 923, 694, 568, 538, 378, 349, 590, 586, 885, 333, 500, 530, 437, 957, 599, 84, 133, 911, 406, 1003, 346, 148, 527, 687, 262, 341, 478, 712, 286, 249, 772, 908, 520, 175, 427, 784, 93, 450, 404, 56, 477, 851, 367, 402, 383, 669, 142, 376, 576, 353, 307, 251, 696, 734, 409, 695, 883, 670, 235, 987, 861, 734, 118, 153, 825, 630, 439, 696, 712, 572, 434, 914, 500, 196, 302, 734, 315, 803, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
private theorem kernel8List_len : kernel8List.length = 120 := by decide +kernel
def kernel8 : Fin 120 → ZMod 1009 := fun i => (kernel8List.getD i.val 0 : ZMod 1009)
private def checkKerAt_8 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 24 rs.i) (tagModNat 3 rs.j) rs colsList kernel8List % 1009) 0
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
private theorem ker8_c5 : ((List.range 8).all fun off => checkKerAt_8 (100 + off)) = true :=
  kernelBlock5 8 (by decide)
theorem kernel8_ok : reduceMat 1009 rowMatrix *ᵥ kernel8 = 0 := by
  apply kernel_of_checkKernelSpec 24 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel8List kernel8List_len
  intro i
  have hok : checkKerAt_8 i.val = true := by
    by_cases h_0_5 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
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
        have h := List.all_eq_true.mp ker8_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_5 : i.val < 100
      ·
        by_cases h_3_4 : i.val < 80
        ·
          have h := List.all_eq_true.mp ker8_c3 (i.val - 60) (List.mem_range.mpr (by omega))
          rw [show 60 + (i.val - 60) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker8_c4 (i.val - 80) (List.mem_range.mpr (by omega))
          rw [show 80 + (i.val - 80) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker8_c5 (i.val - 100) (List.mem_range.mpr (by omega))
        rw [show 100 + (i.val - 100) = i.val by omega] at h
        exact h
  unfold checkKerAt_8 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J.kernel8_ok
