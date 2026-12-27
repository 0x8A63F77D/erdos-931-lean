module
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JKerProducts
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel10List : List Nat := [177, 747, 128, 86, 868, 776, 996, 611, 700, 688, 70, 132, 748, 115, 1002, 218, 444, 561, 1, 526, 791, 1000, 181, 344, 28, 431, 415, 842, 735, 693, 992, 468, 458, 700, 780, 598, 863, 439, 109, 658, 220, 563, 591, 742, 428, 870, 939, 369, 422, 72, 749, 111, 763, 613, 742, 1001, 114, 533, 508, 803, 354, 919, 943, 489, 99, 363, 82, 225, 412, 750, 559, 574, 272, 425, 849, 628, 635, 239, 890, 863, 137, 594, 775, 608, 337, 76, 329, 623, 280, 965, 641, 510, 658, 341, 536, 299, 390, 652, 397, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
private theorem kernel10List_len : kernel10List.length = 114 := by decide +kernel
def kernel10 : Fin 114 → ZMod 1009 := fun i => (kernel10List.getD i.val 0 : ZMod 1009)
private def checkKerAt_10 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 22 rs.i) (tagModNat 3 rs.j) rs colsList kernel10List % 1009) 0
private theorem ker10_c0 : ((List.range 20).all fun off => checkKerAt_10 (0 + off)) = true :=
  kernelBlock0 10 (by decide)
private theorem ker10_c1 : ((List.range 20).all fun off => checkKerAt_10 (20 + off)) = true :=
  kernelBlock1 10 (by decide)
private theorem ker10_c2 : ((List.range 20).all fun off => checkKerAt_10 (40 + off)) = true :=
  kernelBlock2 10 (by decide)
private theorem ker10_c3 : ((List.range 20).all fun off => checkKerAt_10 (60 + off)) = true :=
  kernelBlock3 10 (by decide)
private theorem ker10_c4 : ((List.range 19).all fun off => checkKerAt_10 (80 + off)) = true :=
  kernelBlock4 10 (by decide)
theorem kernel10_ok : reduceMat 1009 rowMatrix *ᵥ kernel10 = 0 := by
  apply kernel_of_checkKernelSpec 22 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel10List kernel10List_len
  intro i
  have hok : checkKerAt_10 i.val = true := by
    by_cases h_0_4 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker10_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker10_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker10_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_4 : i.val < 80
      ·
        have h := List.all_eq_true.mp ker10_c3 (i.val - 60) (List.mem_range.mpr (by omega))
        rw [show 60 + (i.val - 60) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp ker10_c4 (i.val - 80) (List.mem_range.mpr (by omega))
        rw [show 80 + (i.val - 80) = i.val by omega] at h
        exact h
  unfold checkKerAt_10 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J.kernel10_ok
