module
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JKerProducts
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel0List : List Nat := [313, 667, 538, 362, 58, 380, 188, 649, 793, 832, 235, 250, 694, 572, 465, 809, 74, 251, 173, 979, 100, 967, 744, 995, 641, 733, 812, 802, 898, 210, 855, 32, 697, 213, 985, 542, 304, 797, 651, 433, 488, 757, 470, 213, 647, 970, 317, 142, 85, 600, 581, 663, 638, 918, 835, 718, 555, 314, 532, 271, 618, 829, 221, 361, 522, 248, 3, 958, 977, 835, 183, 823, 201, 148, 637, 274, 14, 571, 323, 109, 770, 654, 791, 815, 480, 50, 963, 658, 615, 509, 878, 44, 923, 119, 230, 370, 81, 156, 294, 583, 162, 797, 662, 162, 665, 920, 904, 931, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel0List_len : kernel0List.length = 120 := by decide +kernel
def kernel0 : Fin 120 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private def checkKerAt_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 24 rs.i) (tagModNat 3 rs.j) rs colsList kernel0List % 1009) 0
private theorem ker0_c0 : ((List.range 20).all fun off => checkKerAt_0 (0 + off)) = true :=
  kernelBlock0 0 (by decide)
private theorem ker0_c1 : ((List.range 20).all fun off => checkKerAt_0 (20 + off)) = true :=
  kernelBlock1 0 (by decide)
private theorem ker0_c2 : ((List.range 20).all fun off => checkKerAt_0 (40 + off)) = true :=
  kernelBlock2 0 (by decide)
private theorem ker0_c3 : ((List.range 20).all fun off => checkKerAt_0 (60 + off)) = true :=
  kernelBlock3 0 (by decide)
private theorem ker0_c4 : ((List.range 20).all fun off => checkKerAt_0 (80 + off)) = true :=
  kernelBlock4 0 (by decide)
private theorem ker0_c5 : ((List.range 8).all fun off => checkKerAt_0 (100 + off)) = true :=
  kernelBlock5 0 (by decide)
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 24 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
  intro i
  have hok : checkKerAt_0 i.val = true := by
    by_cases h_0_5 : i.val < 60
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
      by_cases h_3_5 : i.val < 100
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
      ·
        have h := List.all_eq_true.mp ker0_c5 (i.val - 100) (List.mem_range.mpr (by omega))
        rw [show 100 + (i.val - 100) = i.val by omega] at h
        exact h
  unfold checkKerAt_0 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J.kernel0_ok
