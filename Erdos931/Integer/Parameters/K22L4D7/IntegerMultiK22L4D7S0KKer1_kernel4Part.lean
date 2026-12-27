module
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KKerProducts
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel4List : List Nat := [756, 737, 844, 565, 939, 114, 457, 929, 826, 67, 259, 126, 878, 880, 182, 286, 336, 909, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 61, 133, 470, 919, 42, 603, 1005, 89, 259, 104, 464, 78, 786, 0, 0, 0, 0, 0, 0, 0, 964, 970, 294, 612, 226, 940, 257, 510, 649, 556, 714, 575, 255, 523, 118, 689, 96, 133, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 960, 954, 935, 477, 884, 648, 288, 460, 693, 277, 565, 174, 876, 890, 0, 0, 0, 0, 0, 0, 0, 566, 287, 486, 787, 383, 969, 833, 581, 139, 990, 18, 84, 939, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel4List_len : kernel4List.length = 141 := by decide +kernel
def kernel4 : Fin 141 → ZMod 1009 := fun i => (kernel4List.getD i.val 0 : ZMod 1009)
private def checkKerAt_4 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) rs colsList kernel4List % 1009) 0
private theorem ker4_c0 : ((List.range 20).all fun off => checkKerAt_4 (0 + off)) = true :=
  kernelBlock0 4 (by decide)
private theorem ker4_c1 : ((List.range 20).all fun off => checkKerAt_4 (20 + off)) = true :=
  kernelBlock1 4 (by decide)
private theorem ker4_c2 : ((List.range 20).all fun off => checkKerAt_4 (40 + off)) = true :=
  kernelBlock2 4 (by decide)
private theorem ker4_c3 : ((List.range 20).all fun off => checkKerAt_4 (60 + off)) = true :=
  kernelBlock3 4 (by decide)
private theorem ker4_c4 : ((List.range 20).all fun off => checkKerAt_4 (80 + off)) = true :=
  kernelBlock4 4 (by decide)
private theorem ker4_c5 : ((List.range 20).all fun off => checkKerAt_4 (100 + off)) = true :=
  kernelBlock5 4 (by decide)
private theorem ker4_c6 : ((List.range 12).all fun off => checkKerAt_4 (120 + off)) = true :=
  kernelBlock6 4 (by decide)
theorem kernel4_ok : reduceMat 1009 rowMatrix *ᵥ kernel4 = 0 := by
  apply kernel_of_checkKernelSpec 22 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel4List kernel4List_len
  intro i
  have hok : checkKerAt_4 i.val = true := by
    by_cases h_0_6 : i.val < 80
    ·
      by_cases h_0_3 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker4_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker4_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        by_cases h_2_3 : i.val < 60
        ·
          have h := List.all_eq_true.mp ker4_c2 (i.val - 40) (List.mem_range.mpr (by omega))
          rw [show 40 + (i.val - 40) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker4_c3 (i.val - 60) (List.mem_range.mpr (by omega))
          rw [show 60 + (i.val - 60) = i.val by omega] at h
          exact h
    ·
      by_cases h_4_6 : i.val < 120
      ·
        by_cases h_4_5 : i.val < 100
        ·
          have h := List.all_eq_true.mp ker4_c4 (i.val - 80) (List.mem_range.mpr (by omega))
          rw [show 80 + (i.val - 80) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker4_c5 (i.val - 100) (List.mem_range.mpr (by omega))
          rw [show 100 + (i.val - 100) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker4_c6 (i.val - 120) (List.mem_range.mpr (by omega))
        rw [show 120 + (i.val - 120) = i.val by omega] at h
        exact h
  unfold checkKerAt_4 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.kernel4_ok
