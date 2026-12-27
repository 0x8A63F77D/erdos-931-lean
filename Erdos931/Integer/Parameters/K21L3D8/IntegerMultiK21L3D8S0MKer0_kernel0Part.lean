module
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MKerProducts
public import Erdos931.Integer.Parameters.K21L3D8.IntegerMultiK21L3D8S0MBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel0List : List Nat := [948, 606, 862, 545, 94, 486, 215, 953, 818, 120, 114, 855, 854, 313, 382, 373, 654, 657, 297, 572, 393, 534, 994, 209, 349, 241, 384, 345, 979, 636, 836, 126, 840, 70, 893, 671, 890, 336, 988, 325, 0, 0, 0, 0, 0, 0, 0, 0, 225, 292, 688, 602, 479, 426, 428, 666, 220, 380, 908, 214, 613, 114, 446, 455, 747, 270, 438, 440, 150, 102, 988, 677, 421, 711, 165, 560, 171, 280, 726, 479, 820, 417, 174, 141, 0, 0, 0, 0, 0, 0, 726, 374, 966, 847, 130, 491, 721, 958, 673, 76, 909, 752, 776, 7, 177, 422, 449, 487, 694, 36, 463, 141, 865, 28, 607, 130, 514, 237, 194, 169, 276, 247, 0, 0, 0, 0, 368, 147, 764, 289, 958, 336, 983, 759, 531, 428, 128, 586, 666, 799, 123, 965, 824, 183, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 598, 854, 182, 408, 514, 56, 487, 693, 967, 82, 401, 230, 517, 404, 918, 554, 0, 0, 0, 0, 0, 0, 0, 0, 304, 755, 312, 237, 488, 865, 716, 633, 14, 207, 150, 627, 93, 1, 0, 0, 0, 0, 0, 0]
private theorem kernel0List_len : kernel0List.length = 200 := by decide +kernel
def kernel0 : Fin 200 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private def checkKerAt_0 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 21 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 21 rs.i) (tagModNat 3 rs.j) rs colsList kernel0List % 1009) 0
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
private theorem ker0_c11 : ((List.range 15).all fun off => checkKerAt_0 (165 + off)) = true :=
  kernelBlock11 0 (by decide)
private theorem ker0_c12 : ((List.range 15).all fun off => checkKerAt_0 (180 + off)) = true :=
  kernelBlock12 0 (by decide)
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 21 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
  intro i
  have hok : checkKerAt_0 i.val = true := by
    by_cases h_0_12 : i.val < 105
    ·
      by_cases h_0_6 : i.val < 60
      ·
        by_cases h_0_3 : i.val < 30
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
          by_cases h_2_3 : i.val < 45
          ·
            have h := List.all_eq_true.mp ker0_c2 (i.val - 30) (List.mem_range.mpr (by omega))
            rw [show 30 + (i.val - 30) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker0_c3 (i.val - 45) (List.mem_range.mpr (by omega))
            rw [show 45 + (i.val - 45) = i.val by omega] at h
            exact h
      ·
        by_cases h_4_6 : i.val < 90
        ·
          by_cases h_4_5 : i.val < 75
          ·
            have h := List.all_eq_true.mp ker0_c4 (i.val - 60) (List.mem_range.mpr (by omega))
            rw [show 60 + (i.val - 60) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker0_c5 (i.val - 75) (List.mem_range.mpr (by omega))
            rw [show 75 + (i.val - 75) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker0_c6 (i.val - 90) (List.mem_range.mpr (by omega))
          rw [show 90 + (i.val - 90) = i.val by omega] at h
          exact h
    ·
      by_cases h_7_12 : i.val < 150
      ·
        by_cases h_7_9 : i.val < 135
        ·
          by_cases h_7_8 : i.val < 120
          ·
            have h := List.all_eq_true.mp ker0_c7 (i.val - 105) (List.mem_range.mpr (by omega))
            rw [show 105 + (i.val - 105) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker0_c8 (i.val - 120) (List.mem_range.mpr (by omega))
            rw [show 120 + (i.val - 120) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker0_c9 (i.val - 135) (List.mem_range.mpr (by omega))
          rw [show 135 + (i.val - 135) = i.val by omega] at h
          exact h
      ·
        by_cases h_10_12 : i.val < 180
        ·
          by_cases h_10_11 : i.val < 165
          ·
            have h := List.all_eq_true.mp ker0_c10 (i.val - 150) (List.mem_range.mpr (by omega))
            rw [show 150 + (i.val - 150) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker0_c11 (i.val - 165) (List.mem_range.mpr (by omega))
            rw [show 165 + (i.val - 165) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker0_c12 (i.val - 180) (List.mem_range.mpr (by omega))
          rw [show 180 + (i.val - 180) = i.val by omega] at h
          exact h
  unfold checkKerAt_0 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.kernel0_ok
