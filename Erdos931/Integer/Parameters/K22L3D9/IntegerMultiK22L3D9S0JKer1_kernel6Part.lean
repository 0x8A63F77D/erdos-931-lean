module
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JKerProducts
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel6List : List Nat := [566, 425, 132, 892, 121, 235, 461, 569, 108, 384, 512, 35, 976, 150, 216, 282, 511, 282, 539, 686, 979, 569, 564, 45, 425, 92, 811, 634, 135, 771, 465, 670, 340, 405, 760, 443, 269, 839, 554, 853, 730, 161, 628, 228, 220, 577, 390, 485, 404, 972, 719, 640, 799, 444, 89, 202, 440, 378, 630, 587, 271, 110, 417, 58, 487, 869, 625, 74, 41, 562, 996, 996, 556, 137, 680, 596, 221, 4, 386, 478, 541, 440, 317, 86, 558, 640, 141, 639, 944, 493, 749, 171, 566, 746, 55, 790, 605, 270, 501, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel6List_len : kernel6List.length = 114 := by decide +kernel
def kernel6 : Fin 114 → ZMod 1009 := fun i => (kernel6List.getD i.val 0 : ZMod 1009)
private def checkKerAt_6 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 22 rs.i) (tagModNat 3 rs.j) rs colsList kernel6List % 1009) 0
private theorem ker6_c0 : ((List.range 20).all fun off => checkKerAt_6 (0 + off)) = true :=
  kernelBlock0 6 (by decide)
private theorem ker6_c1 : ((List.range 20).all fun off => checkKerAt_6 (20 + off)) = true :=
  kernelBlock1 6 (by decide)
private theorem ker6_c2 : ((List.range 20).all fun off => checkKerAt_6 (40 + off)) = true :=
  kernelBlock2 6 (by decide)
private theorem ker6_c3 : ((List.range 20).all fun off => checkKerAt_6 (60 + off)) = true :=
  kernelBlock3 6 (by decide)
private theorem ker6_c4 : ((List.range 19).all fun off => checkKerAt_6 (80 + off)) = true :=
  kernelBlock4 6 (by decide)
theorem kernel6_ok : reduceMat 1009 rowMatrix *ᵥ kernel6 = 0 := by
  apply kernel_of_checkKernelSpec 22 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel6List kernel6List_len
  intro i
  have hok : checkKerAt_6 i.val = true := by
    by_cases h_0_4 : i.val < 60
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
      by_cases h_3_4 : i.val < 80
      ·
        have h := List.all_eq_true.mp ker6_c3 (i.val - 60) (List.mem_range.mpr (by omega))
        rw [show 60 + (i.val - 60) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp ker6_c4 (i.val - 80) (List.mem_range.mpr (by omega))
        rw [show 80 + (i.val - 80) = i.val by omega] at h
        exact h
  unfold checkKerAt_6 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J.kernel6_ok
