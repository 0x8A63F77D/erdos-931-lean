module
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JKerProducts
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel8List : List Nat := [267, 540, 1008, 693, 885, 338, 344, 322, 724, 676, 740, 421, 771, 777, 801, 20, 453, 969, 582, 87, 943, 88, 668, 847, 17, 246, 570, 257, 714, 490, 322, 381, 221, 932, 612, 851, 758, 559, 367, 887, 314, 433, 779, 205, 74, 857, 69, 703, 790, 369, 267, 19, 122, 989, 401, 694, 727, 374, 106, 245, 951, 537, 997, 82, 430, 461, 2, 763, 446, 626, 935, 583, 513, 52, 406, 633, 254, 768, 124, 219, 170, 424, 927, 88, 776, 97, 878, 487, 507, 832, 851, 30, 313, 281, 758, 133, 976, 739, 888, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
private theorem kernel8List_len : kernel8List.length = 114 := by decide +kernel
def kernel8 : Fin 114 → ZMod 1009 := fun i => (kernel8List.getD i.val 0 : ZMod 1009)
private def checkKerAt_8 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 22 rs.i) (tagModNat 3 rs.j) rs colsList kernel8List % 1009) 0
private theorem ker8_c0 : ((List.range 20).all fun off => checkKerAt_8 (0 + off)) = true :=
  kernelBlock0 8 (by decide)
private theorem ker8_c1 : ((List.range 20).all fun off => checkKerAt_8 (20 + off)) = true :=
  kernelBlock1 8 (by decide)
private theorem ker8_c2 : ((List.range 20).all fun off => checkKerAt_8 (40 + off)) = true :=
  kernelBlock2 8 (by decide)
private theorem ker8_c3 : ((List.range 20).all fun off => checkKerAt_8 (60 + off)) = true :=
  kernelBlock3 8 (by decide)
private theorem ker8_c4 : ((List.range 19).all fun off => checkKerAt_8 (80 + off)) = true :=
  kernelBlock4 8 (by decide)
theorem kernel8_ok : reduceMat 1009 rowMatrix *ᵥ kernel8 = 0 := by
  apply kernel_of_checkKernelSpec 22 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel8List kernel8List_len
  intro i
  have hok : checkKerAt_8 i.val = true := by
    by_cases h_0_4 : i.val < 60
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
      by_cases h_3_4 : i.val < 80
      ·
        have h := List.all_eq_true.mp ker8_c3 (i.val - 60) (List.mem_range.mpr (by omega))
        rw [show 60 + (i.val - 60) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp ker8_c4 (i.val - 80) (List.mem_range.mpr (by omega))
        rw [show 80 + (i.val - 80) = i.val by omega] at h
        exact h
  unfold checkKerAt_8 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J.kernel8_ok
