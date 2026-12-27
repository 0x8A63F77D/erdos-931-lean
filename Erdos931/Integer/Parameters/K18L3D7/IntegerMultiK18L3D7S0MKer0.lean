module
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S0MKerProducts
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S0MBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel0List : List Nat := [274, 333, 17, 230, 799, 481, 434, 299, 639, 129, 273, 574, 91, 286, 499, 994, 674, 794, 874, 816, 840, 178, 744, 317, 994, 550, 366, 534, 519, 453, 554, 386, 880, 8, 683, 507, 924, 903, 732, 196, 405, 327, 924, 216, 289, 499, 976, 388, 48, 206, 614, 866, 954, 711, 358, 448, 377, 532, 850, 198, 922, 285, 764, 16, 879, 672, 844, 576, 246, 234, 728, 515, 885, 909, 686, 703, 770, 900, 465, 584, 115, 978, 905, 912, 705, 869, 196, 24, 948, 2, 565, 605, 469, 63, 175, 468, 150, 746, 96, 759, 739, 714, 95, 630, 693, 469, 155, 432, 937, 60, 899, 96, 207, 177, 170, 645, 806, 162, 490, 493, 11, 68, 889, 304, 120, 287, 564, 370, 758, 23, 257, 338, 760, 219, 852, 418, 893, 810, 133, 527, 260, 620, 905, 320, 965, 938, 554, 136, 318, 524, 562, 821, 984, 494, 787, 468, 73, 550, 605, 85, 800, 526, 147, 265, 616, 767, 446, 808, 440, 51, 492, 1]
private theorem kernel0List_len : kernel0List.length = 172 := by decide +kernel
def kernel0 : Fin 172 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private def checkKerAt_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 18 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 18 rs.i) (tagModNat 3 rs.j) rs colsList kernel0List % 1009) 0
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
private theorem ker0_c10 : ((List.range 15).all fun off => checkKerAt_0 (150 + off)) = true :=
  kernelBlock10 0 (by decide)
private theorem ker0_c11 : ((List.range 6).all fun off => checkKerAt_0 (165 + off)) = true :=
  kernelBlock11 0 (by decide)
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 18 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
  intro i
  have hok : checkKerAt_0 i.val = true := by
    by_cases h_0_11 : i.val < 90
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
      by_cases h_6_11 : i.val < 135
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
        by_cases h_9_11 : i.val < 165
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
        ·
          have h := List.all_eq_true.mp ker0_c11 (i.val - 165) (List.mem_range.mpr (by omega))
          rw [show 165 + (i.val - 165) = i.val by omega] at h
          exact h
  unfold checkKerAt_0 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M.kernel0_ok
