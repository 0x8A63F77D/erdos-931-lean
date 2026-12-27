module
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KKerProducts
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel2List : List Nat := [976, 831, 774, 593, 49, 163, 192, 640, 294, 606, 183, 701, 459, 472, 311, 608, 749, 480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 752, 270, 879, 604, 509, 138, 382, 293, 5, 789, 854, 240, 153, 186, 0, 0, 0, 0, 0, 0, 0, 831, 317, 618, 836, 754, 104, 137, 722, 530, 260, 892, 128, 411, 957, 413, 576, 15, 580, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 509, 408, 589, 87, 231, 798, 198, 189, 459, 974, 434, 868, 301, 0, 0, 0, 0, 0, 0, 0, 736, 212, 222, 127, 125, 773, 925, 695, 606, 612, 870, 243, 916, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel2List_len : kernel2List.length = 141 := by decide +kernel
def kernel2 : Fin 141 → ZMod 1009 := fun i => (kernel2List.getD i.val 0 : ZMod 1009)
private def checkKerAt_2 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) rs colsList kernel2List % 1009) 0
private theorem ker2_c0 : ((List.range 20).all fun off => checkKerAt_2 (0 + off)) = true :=
  kernelBlock0 2 (by decide)
private theorem ker2_c1 : ((List.range 20).all fun off => checkKerAt_2 (20 + off)) = true :=
  kernelBlock1 2 (by decide)
private theorem ker2_c2 : ((List.range 20).all fun off => checkKerAt_2 (40 + off)) = true :=
  kernelBlock2 2 (by decide)
private theorem ker2_c3 : ((List.range 20).all fun off => checkKerAt_2 (60 + off)) = true :=
  kernelBlock3 2 (by decide)
private theorem ker2_c4 : ((List.range 20).all fun off => checkKerAt_2 (80 + off)) = true :=
  kernelBlock4 2 (by decide)
private theorem ker2_c5 : ((List.range 20).all fun off => checkKerAt_2 (100 + off)) = true :=
  kernelBlock5 2 (by decide)
private theorem ker2_c6 : ((List.range 12).all fun off => checkKerAt_2 (120 + off)) = true :=
  kernelBlock6 2 (by decide)
theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2 = 0 := by
  apply kernel_of_checkKernelSpec 22 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel2List kernel2List_len
  intro i
  have hok : checkKerAt_2 i.val = true := by
    by_cases h_0_6 : i.val < 80
    ·
      by_cases h_0_3 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker2_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker2_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        by_cases h_2_3 : i.val < 60
        ·
          have h := List.all_eq_true.mp ker2_c2 (i.val - 40) (List.mem_range.mpr (by omega))
          rw [show 40 + (i.val - 40) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker2_c3 (i.val - 60) (List.mem_range.mpr (by omega))
          rw [show 60 + (i.val - 60) = i.val by omega] at h
          exact h
    ·
      by_cases h_4_6 : i.val < 120
      ·
        by_cases h_4_5 : i.val < 100
        ·
          have h := List.all_eq_true.mp ker2_c4 (i.val - 80) (List.mem_range.mpr (by omega))
          rw [show 80 + (i.val - 80) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker2_c5 (i.val - 100) (List.mem_range.mpr (by omega))
          rw [show 100 + (i.val - 100) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker2_c6 (i.val - 120) (List.mem_range.mpr (by omega))
        rw [show 120 + (i.val - 120) = i.val by omega] at h
        exact h
  unfold checkKerAt_2 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.kernel2_ok
