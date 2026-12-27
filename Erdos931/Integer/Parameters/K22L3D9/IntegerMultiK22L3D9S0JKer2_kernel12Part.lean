module
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JKerProducts
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel12List : List Nat := [17, 266, 745, 308, 503, 910, 71, 317, 699, 865, 272, 192, 256, 44, 899, 613, 163, 271, 552, 513, 887, 104, 398, 690, 240, 736, 181, 150, 332, 969, 78, 268, 685, 429, 610, 68, 166, 101, 745, 9, 420, 815, 340, 858, 706, 198, 562, 326, 24, 450, 415, 903, 384, 557, 446, 323, 89, 609, 845, 168, 52, 932, 285, 761, 596, 426, 864, 452, 981, 913, 467, 864, 151, 506, 417, 298, 681, 742, 693, 456, 509, 958, 340, 211, 88, 408, 428, 879, 804, 931, 334, 532, 495, 933, 890, 543, 563, 44, 371, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
private theorem kernel12List_len : kernel12List.length = 114 := by decide +kernel
def kernel12 : Fin 114 → ZMod 1009 := fun i => (kernel12List.getD i.val 0 : ZMod 1009)
private def checkKerAt_12 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 22 rs.i) (tagModNat 3 rs.j) rs colsList kernel12List % 1009) 0
private theorem ker12_c0 : ((List.range 20).all fun off => checkKerAt_12 (0 + off)) = true :=
  kernelBlock0 12 (by decide)
private theorem ker12_c1 : ((List.range 20).all fun off => checkKerAt_12 (20 + off)) = true :=
  kernelBlock1 12 (by decide)
private theorem ker12_c2 : ((List.range 20).all fun off => checkKerAt_12 (40 + off)) = true :=
  kernelBlock2 12 (by decide)
private theorem ker12_c3 : ((List.range 20).all fun off => checkKerAt_12 (60 + off)) = true :=
  kernelBlock3 12 (by decide)
private theorem ker12_c4 : ((List.range 19).all fun off => checkKerAt_12 (80 + off)) = true :=
  kernelBlock4 12 (by decide)
theorem kernel12_ok : reduceMat 1009 rowMatrix *ᵥ kernel12 = 0 := by
  apply kernel_of_checkKernelSpec 22 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel12List kernel12List_len
  intro i
  have hok : checkKerAt_12 i.val = true := by
    by_cases h_0_4 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker12_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker12_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker12_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_4 : i.val < 80
      ·
        have h := List.all_eq_true.mp ker12_c3 (i.val - 60) (List.mem_range.mpr (by omega))
        rw [show 60 + (i.val - 60) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp ker12_c4 (i.val - 80) (List.mem_range.mpr (by omega))
        rw [show 80 + (i.val - 80) = i.val by omega] at h
        exact h
  unfold checkKerAt_12 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J.kernel12_ok
