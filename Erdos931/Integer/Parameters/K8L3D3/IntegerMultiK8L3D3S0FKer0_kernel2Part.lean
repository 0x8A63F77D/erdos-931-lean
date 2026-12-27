module
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FKerProducts
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel2List : List Nat := [966, 722, 813, 274, 43, 520, 327, 827, 687, 839, 936, 511, 372, 894, 624, 545, 191, 562, 322, 845, 754, 841, 955, 404, 399, 530, 583, 531, 248, 631, 523, 46, 66, 319, 554, 295, 726, 473, 595, 434, 462, 46, 564, 786, 28, 271, 90, 430, 929, 422, 393, 208, 395, 74, 739, 40, 57, 111, 653, 592, 540, 369, 6, 446, 273, 466, 404, 823, 206, 125, 560, 489, 647, 870, 872, 380, 272, 356, 514, 105, 593, 771, 960, 270, 889, 752, 768, 168, 326, 869, 537, 356, 291, 100, 34, 859, 237, 901, 933, 12, 123, 793, 684, 454, 999, 238, 764, 425, 886, 270, 105, 255, 606, 164, 62, 833, 44, 810, 860, 309, 548, 855, 338, 850, 751, 51, 450, 755, 247, 599, 784, 766, 262, 592, 950, 364, 931, 806, 571, 123, 533, 185, 685, 864, 428, 284, 962, 580, 893, 733, 707, 748, 417, 745, 616, 405, 0, 0, 1, 0, 0, 0]
private theorem kernel2List_len : kernel2List.length = 162 := by decide +kernel
def kernel2 : Fin 162 → ZMod 1009 := fun i => (kernel2List.getD i.val 0 : ZMod 1009)
private def checkKerAt_2 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 8 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 8 rs.i) (tagModNat 3 rs.j) rs colsList kernel2List % 1009) 0
private theorem ker2_c0 : ((List.range 15).all fun off => checkKerAt_2 (0 + off)) = true :=
  kernelBlock0 2 (by decide)
private theorem ker2_c1 : ((List.range 15).all fun off => checkKerAt_2 (15 + off)) = true :=
  kernelBlock1 2 (by decide)
private theorem ker2_c2 : ((List.range 15).all fun off => checkKerAt_2 (30 + off)) = true :=
  kernelBlock2 2 (by decide)
private theorem ker2_c3 : ((List.range 15).all fun off => checkKerAt_2 (45 + off)) = true :=
  kernelBlock3 2 (by decide)
private theorem ker2_c4 : ((List.range 15).all fun off => checkKerAt_2 (60 + off)) = true :=
  kernelBlock4 2 (by decide)
private theorem ker2_c5 : ((List.range 15).all fun off => checkKerAt_2 (75 + off)) = true :=
  kernelBlock5 2 (by decide)
private theorem ker2_c6 : ((List.range 15).all fun off => checkKerAt_2 (90 + off)) = true :=
  kernelBlock6 2 (by decide)
private theorem ker2_c7 : ((List.range 15).all fun off => checkKerAt_2 (105 + off)) = true :=
  kernelBlock7 2 (by decide)
private theorem ker2_c8 : ((List.range 15).all fun off => checkKerAt_2 (120 + off)) = true :=
  kernelBlock8 2 (by decide)
private theorem ker2_c9 : ((List.range 15).all fun off => checkKerAt_2 (135 + off)) = true :=
  kernelBlock9 2 (by decide)
private theorem ker2_c10 : ((List.range 6).all fun off => checkKerAt_2 (150 + off)) = true :=
  kernelBlock10 2 (by decide)
theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2 = 0 := by
  apply kernel_of_checkKernelSpec 8 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel2List kernel2List_len
  intro i
  have hok : checkKerAt_2 i.val = true := by
    by_cases h_0_10 : i.val < 90
    ·
      by_cases h_0_5 : i.val < 45
      ·
        by_cases h_0_2 : i.val < 30
        ·
          by_cases h_0_1 : i.val < 15
          ·
            have h := List.all_eq_true.mp ker2_c0 (i.val - 0) (List.mem_range.mpr (by omega))
            rw [show 0 + (i.val - 0) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker2_c1 (i.val - 15) (List.mem_range.mpr (by omega))
            rw [show 15 + (i.val - 15) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker2_c2 (i.val - 30) (List.mem_range.mpr (by omega))
          rw [show 30 + (i.val - 30) = i.val by omega] at h
          exact h
      ·
        by_cases h_3_5 : i.val < 75
        ·
          by_cases h_3_4 : i.val < 60
          ·
            have h := List.all_eq_true.mp ker2_c3 (i.val - 45) (List.mem_range.mpr (by omega))
            rw [show 45 + (i.val - 45) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker2_c4 (i.val - 60) (List.mem_range.mpr (by omega))
            rw [show 60 + (i.val - 60) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker2_c5 (i.val - 75) (List.mem_range.mpr (by omega))
          rw [show 75 + (i.val - 75) = i.val by omega] at h
          exact h
    ·
      by_cases h_6_10 : i.val < 135
      ·
        by_cases h_6_8 : i.val < 120
        ·
          by_cases h_6_7 : i.val < 105
          ·
            have h := List.all_eq_true.mp ker2_c6 (i.val - 90) (List.mem_range.mpr (by omega))
            rw [show 90 + (i.val - 90) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker2_c7 (i.val - 105) (List.mem_range.mpr (by omega))
            rw [show 105 + (i.val - 105) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker2_c8 (i.val - 120) (List.mem_range.mpr (by omega))
          rw [show 120 + (i.val - 120) = i.val by omega] at h
          exact h
      ·
        by_cases h_9_10 : i.val < 150
        ·
          have h := List.all_eq_true.mp ker2_c9 (i.val - 135) (List.mem_range.mpr (by omega))
          rw [show 135 + (i.val - 135) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker2_c10 (i.val - 150) (List.mem_range.mpr (by omega))
          rw [show 150 + (i.val - 150) = i.val by omega] at h
          exact h
  unfold checkKerAt_2 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F

#print axioms Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F.kernel2_ok
