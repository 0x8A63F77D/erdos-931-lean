module
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JKerProducts
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel0List : List Nat := [650, 891, 698, 886, 710, 242, 60, 433, 919, 434, 893, 59, 393, 763, 106, 444, 64, 706, 845, 421, 221, 756, 850, 649, 907, 798, 795, 931, 29, 365, 515, 315, 495, 332, 635, 851, 836, 913, 361, 311, 997, 187, 91, 97, 242, 809, 589, 177, 566, 431, 332, 941, 750, 607, 876, 977, 12, 689, 415, 615, 448, 460, 285, 124, 546, 414, 817, 793, 481, 405, 229, 295, 309, 777, 403, 129, 765, 476, 641, 858, 440, 272, 674, 156, 307, 936, 13, 964, 629, 429, 921, 425, 682, 614, 747, 48, 310, 827, 394, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel0List_len : kernel0List.length = 114 := by decide +kernel
def kernel0 : Fin 114 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private def checkKerAt_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 22 rs.i) (tagModNat 3 rs.j) rs colsList kernel0List % 1009) 0
private theorem ker0_c0 : ((List.range 20).all fun off => checkKerAt_0 (0 + off)) = true :=
  kernelBlock0 0 (by decide)
private theorem ker0_c1 : ((List.range 20).all fun off => checkKerAt_0 (20 + off)) = true :=
  kernelBlock1 0 (by decide)
private theorem ker0_c2 : ((List.range 20).all fun off => checkKerAt_0 (40 + off)) = true :=
  kernelBlock2 0 (by decide)
private theorem ker0_c3 : ((List.range 20).all fun off => checkKerAt_0 (60 + off)) = true :=
  kernelBlock3 0 (by decide)
private theorem ker0_c4 : ((List.range 19).all fun off => checkKerAt_0 (80 + off)) = true :=
  kernelBlock4 0 (by decide)
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 22 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
  intro i
  have hok : checkKerAt_0 i.val = true := by
    by_cases h_0_4 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker0_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker0_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker0_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_4 : i.val < 80
      ·
        have h := List.all_eq_true.mp ker0_c3 (i.val - 60) (List.mem_range.mpr (by omega))
        rw [show 60 + (i.val - 60) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp ker0_c4 (i.val - 80) (List.mem_range.mpr (by omega))
        rw [show 80 + (i.val - 80) = i.val by omega] at h
        exact h
  unfold checkKerAt_0 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J.kernel0_ok
