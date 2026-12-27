module
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JKerProducts
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel14List : List Nat := [840, 612, 839, 813, 968, 507, 127, 961, 747, 650, 835, 137, 204, 598, 836, 227, 596, 903, 942, 134, 739, 44, 182, 28, 524, 789, 587, 347, 732, 847, 710, 715, 320, 435, 474, 344, 691, 483, 545, 945, 382, 143, 368, 244, 211, 445, 640, 563, 37, 32, 977, 913, 879, 965, 55, 868, 125, 160, 885, 742, 732, 995, 983, 178, 732, 237, 659, 718, 255, 579, 423, 97, 425, 301, 168, 72, 637, 570, 732, 786, 931, 681, 154, 63, 622, 461, 819, 433, 936, 659, 152, 321, 490, 768, 274, 770, 118, 111, 315, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private theorem kernel14List_len : kernel14List.length = 114 := by decide +kernel
def kernel14 : Fin 114 → ZMod 1009 := fun i => (kernel14List.getD i.val 0 : ZMod 1009)
private def checkKerAt_14 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 22 rs.i) (tagModNat 3 rs.j) rs colsList kernel14List % 1009) 0
private theorem ker14_c0 : ((List.range 20).all fun off => checkKerAt_14 (0 + off)) = true :=
  kernelBlock0 14 (by decide)
private theorem ker14_c1 : ((List.range 20).all fun off => checkKerAt_14 (20 + off)) = true :=
  kernelBlock1 14 (by decide)
private theorem ker14_c2 : ((List.range 20).all fun off => checkKerAt_14 (40 + off)) = true :=
  kernelBlock2 14 (by decide)
private theorem ker14_c3 : ((List.range 20).all fun off => checkKerAt_14 (60 + off)) = true :=
  kernelBlock3 14 (by decide)
private theorem ker14_c4 : ((List.range 19).all fun off => checkKerAt_14 (80 + off)) = true :=
  kernelBlock4 14 (by decide)
theorem kernel14_ok : reduceMat 1009 rowMatrix *ᵥ kernel14 = 0 := by
  apply kernel_of_checkKernelSpec 22 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel14List kernel14List_len
  intro i
  have hok : checkKerAt_14 i.val = true := by
    by_cases h_0_4 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker14_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker14_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker14_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_4 : i.val < 80
      ·
        have h := List.all_eq_true.mp ker14_c3 (i.val - 60) (List.mem_range.mpr (by omega))
        rw [show 60 + (i.val - 60) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp ker14_c4 (i.val - 80) (List.mem_range.mpr (by omega))
        rw [show 80 + (i.val - 80) = i.val by omega] at h
        exact h
  unfold checkKerAt_14 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J.kernel14_ok
