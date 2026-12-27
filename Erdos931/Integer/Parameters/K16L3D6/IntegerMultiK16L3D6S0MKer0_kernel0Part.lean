module
public import Erdos931.Integer.Parameters.K16L3D6.IntegerMultiK16L3D6S0MKerProducts
public import Erdos931.Integer.Parameters.K16L3D6.IntegerMultiK16L3D6S0MBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK16L3D6.Sys0_M
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel0List : List Nat := [169, 372, 265, 86, 214, 259, 625, 391, 811, 775, 733, 328, 330, 557, 262, 855, 931, 497, 366, 734, 309, 699, 731, 69, 907, 230, 326, 190, 1006, 772, 470, 429, 482, 443, 801, 811, 541, 786, 896, 182, 306, 307, 635, 938, 67, 581, 407, 306, 751, 206, 429, 580, 780, 962, 941, 578, 646, 867, 29, 371, 524, 481, 696, 379, 573, 491, 986, 650, 309, 377, 250, 296, 1008, 616, 194, 683, 330, 797, 184, 899, 672, 880, 67, 516, 152, 674, 917, 450, 284, 605, 334, 720, 471, 632, 805, 268, 854, 627, 478, 863, 14, 668, 525, 881, 0, 208, 694, 914, 24, 348, 73, 262, 395, 657, 211, 809, 482, 913, 640, 110, 340, 952, 256, 835, 238, 755, 532, 515, 464, 15, 330, 979, 359, 422, 323, 945, 487, 704, 106, 296, 827, 260, 545, 815, 126, 688, 765, 825, 909, 887, 11, 83, 1, 0]
private theorem kernel0List_len : kernel0List.length = 154 := by decide +kernel
def kernel0 : Fin 154 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private def checkKerAt_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 16 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 16 rs.i) (tagModNat 3 rs.j) rs colsList kernel0List % 1009) 0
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
private theorem ker0_c10 : ((List.range 2).all fun off => checkKerAt_0 (150 + off)) = true :=
  kernelBlock10 0 (by decide)
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 16 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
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
end Conjectures.Erdos.P931.IntegerMultiK16L3D6.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK16L3D6.Sys0_M.kernel0_ok
