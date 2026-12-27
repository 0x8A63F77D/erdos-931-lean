module
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FKerProducts
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel0List : List Nat := [756, 598, 758, 300, 323, 769, 667, 946, 805, 340, 899, 467, 184, 633, 283, 377, 152, 723, 61, 385, 853, 713, 295, 291, 988, 498, 575, 977, 408, 851, 338, 541, 900, 686, 691, 158, 233, 491, 975, 624, 551, 537, 848, 726, 407, 531, 642, 182, 658, 571, 829, 405, 899, 599, 244, 182, 701, 286, 688, 591, 697, 682, 558, 302, 788, 662, 236, 381, 648, 329, 466, 221, 667, 735, 472, 127, 491, 422, 204, 195, 849, 989, 663, 3, 975, 657, 500, 282, 206, 837, 869, 766, 391, 351, 492, 280, 228, 656, 317, 923, 15, 796, 949, 470, 776, 983, 210, 309, 874, 165, 884, 399, 787, 538, 852, 889, 669, 856, 957, 119, 976, 688, 721, 18, 903, 605, 23, 835, 155, 278, 726, 148, 190, 116, 2, 933, 155, 314, 511, 469, 565, 649, 819, 517, 204, 105, 678, 829, 420, 617, 207, 809, 881, 64, 2, 303, 1, 0, 0, 0, 0, 0]
private theorem kernel0List_len : kernel0List.length = 162 := by decide +kernel
def kernel0 : Fin 162 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private def checkKerAt_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 8 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 8 rs.i) (tagModNat 3 rs.j) rs colsList kernel0List % 1009) 0
private theorem ker0_c0 : ((List.range 15).all fun off => checkKerAt_0 (0 + off)) = true :=
  kernelBlock0 0 (by decide)
private theorem ker0_c1 : ((List.range 15).all fun off => checkKerAt_0 (15 + off)) = true :=
  kernelBlock1 0 (by decide)
private theorem ker0_c2 : ((List.range 15).all fun off => checkKerAt_0 (30 + off)) = true :=
  kernelBlock2 0 (by decide)
private theorem ker0_c3 : ((List.range 15).all fun off => checkKerAt_0 (45 + off)) = true :=
  kernelBlock3 0 (by decide)
private theorem ker0_c4 : ((List.range 15).all fun off => checkKerAt_0 (60 + off)) = true :=
  kernelBlock4 0 (by decide)
private theorem ker0_c5 : ((List.range 15).all fun off => checkKerAt_0 (75 + off)) = true :=
  kernelBlock5 0 (by decide)
private theorem ker0_c6 : ((List.range 15).all fun off => checkKerAt_0 (90 + off)) = true :=
  kernelBlock6 0 (by decide)
private theorem ker0_c7 : ((List.range 15).all fun off => checkKerAt_0 (105 + off)) = true :=
  kernelBlock7 0 (by decide)
private theorem ker0_c8 : ((List.range 15).all fun off => checkKerAt_0 (120 + off)) = true :=
  kernelBlock8 0 (by decide)
private theorem ker0_c9 : ((List.range 15).all fun off => checkKerAt_0 (135 + off)) = true :=
  kernelBlock9 0 (by decide)
private theorem ker0_c10 : ((List.range 6).all fun off => checkKerAt_0 (150 + off)) = true :=
  kernelBlock10 0 (by decide)
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 8 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
  intro i
  have hok : checkKerAt_0 i.val = true := by
    by_cases h_0_10 : i.val < 90
    ·
      by_cases h_0_5 : i.val < 45
      ·
        by_cases h_0_2 : i.val < 30
        ·
          by_cases h_0_1 : i.val < 15
          ·
            have h := List.all_eq_true.mp ker0_c0 (i.val - 0) (List.mem_range.mpr (by omega))
            rw [show 0 + (i.val - 0) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker0_c1 (i.val - 15) (List.mem_range.mpr (by omega))
            rw [show 15 + (i.val - 15) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker0_c2 (i.val - 30) (List.mem_range.mpr (by omega))
          rw [show 30 + (i.val - 30) = i.val by omega] at h
          exact h
      ·
        by_cases h_3_5 : i.val < 75
        ·
          by_cases h_3_4 : i.val < 60
          ·
            have h := List.all_eq_true.mp ker0_c3 (i.val - 45) (List.mem_range.mpr (by omega))
            rw [show 45 + (i.val - 45) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker0_c4 (i.val - 60) (List.mem_range.mpr (by omega))
            rw [show 60 + (i.val - 60) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker0_c5 (i.val - 75) (List.mem_range.mpr (by omega))
          rw [show 75 + (i.val - 75) = i.val by omega] at h
          exact h
    ·
      by_cases h_6_10 : i.val < 135
      ·
        by_cases h_6_8 : i.val < 120
        ·
          by_cases h_6_7 : i.val < 105
          ·
            have h := List.all_eq_true.mp ker0_c6 (i.val - 90) (List.mem_range.mpr (by omega))
            rw [show 90 + (i.val - 90) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker0_c7 (i.val - 105) (List.mem_range.mpr (by omega))
            rw [show 105 + (i.val - 105) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker0_c8 (i.val - 120) (List.mem_range.mpr (by omega))
          rw [show 120 + (i.val - 120) = i.val by omega] at h
          exact h
      ·
        by_cases h_9_10 : i.val < 150
        ·
          have h := List.all_eq_true.mp ker0_c9 (i.val - 135) (List.mem_range.mpr (by omega))
          rw [show 135 + (i.val - 135) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker0_c10 (i.val - 150) (List.mem_range.mpr (by omega))
          rw [show 150 + (i.val - 150) = i.val by omega] at h
          exact h
  unfold checkKerAt_0 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F

#print axioms Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F.kernel0_ok
