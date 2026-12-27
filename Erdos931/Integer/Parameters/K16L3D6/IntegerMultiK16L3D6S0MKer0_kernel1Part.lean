module
public import Erdos931.Integer.Parameters.K16L3D6.IntegerMultiK16L3D6S0MKerProducts
public import Erdos931.Integer.Parameters.K16L3D6.IntegerMultiK16L3D6S0MBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK16L3D6.Sys0_M
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel1List : List Nat := [544, 662, 580, 410, 842, 763, 689, 439, 974, 471, 958, 128, 866, 36, 545, 12, 867, 630, 811, 659, 499, 977, 777, 266, 144, 8, 448, 534, 470, 718, 347, 265, 838, 514, 831, 778, 886, 450, 559, 688, 723, 118, 58, 873, 970, 705, 988, 214, 333, 749, 689, 453, 205, 717, 802, 881, 697, 43, 877, 722, 894, 518, 460, 570, 909, 405, 453, 47, 895, 972, 639, 274, 877, 198, 143, 487, 284, 248, 807, 202, 310, 154, 960, 108, 557, 925, 467, 757, 836, 620, 906, 807, 510, 828, 409, 471, 708, 409, 68, 270, 341, 1006, 506, 99, 738, 307, 877, 680, 61, 587, 517, 427, 889, 337, 325, 430, 27, 386, 216, 110, 830, 680, 898, 704, 136, 970, 236, 199, 760, 11, 593, 195, 446, 748, 895, 500, 390, 513, 895, 914, 848, 554, 332, 851, 221, 952, 492, 373, 302, 670, 947, 230, 0, 1]
private theorem kernel1List_len : kernel1List.length = 154 := by decide +kernel
def kernel1 : Fin 154 → ZMod 1009 := fun i => (kernel1List.getD i.val 0 : ZMod 1009)
private def checkKerAt_1 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 16 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 16 rs.i) (tagModNat 3 rs.j) rs colsList kernel1List % 1009) 0
private theorem ker1_c0 : ((List.range 15).all fun off => checkKerAt_1 (0 + off)) = true :=
  kernelBlock0 1 (by decide)
private theorem ker1_c1 : ((List.range 15).all fun off => checkKerAt_1 (15 + off)) = true :=
  kernelBlock1 1 (by decide)
private theorem ker1_c2 : ((List.range 15).all fun off => checkKerAt_1 (30 + off)) = true :=
  kernelBlock2 1 (by decide)
private theorem ker1_c3 : ((List.range 15).all fun off => checkKerAt_1 (45 + off)) = true :=
  kernelBlock3 1 (by decide)
private theorem ker1_c4 : ((List.range 15).all fun off => checkKerAt_1 (60 + off)) = true :=
  kernelBlock4 1 (by decide)
private theorem ker1_c5 : ((List.range 15).all fun off => checkKerAt_1 (75 + off)) = true :=
  kernelBlock5 1 (by decide)
private theorem ker1_c6 : ((List.range 15).all fun off => checkKerAt_1 (90 + off)) = true :=
  kernelBlock6 1 (by decide)
private theorem ker1_c7 : ((List.range 15).all fun off => checkKerAt_1 (105 + off)) = true :=
  kernelBlock7 1 (by decide)
private theorem ker1_c8 : ((List.range 15).all fun off => checkKerAt_1 (120 + off)) = true :=
  kernelBlock8 1 (by decide)
private theorem ker1_c9 : ((List.range 15).all fun off => checkKerAt_1 (135 + off)) = true :=
  kernelBlock9 1 (by decide)
private theorem ker1_c10 : ((List.range 2).all fun off => checkKerAt_1 (150 + off)) = true :=
  kernelBlock10 1 (by decide)
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1 = 0 := by
  apply kernel_of_checkKernelSpec 16 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel1List kernel1List_len
  intro i
  have hok : checkKerAt_1 i.val = true := by
    by_cases h_0_10 : i.val < 90
    ·
      by_cases h_0_5 : i.val < 45
      ·
        by_cases h_0_2 : i.val < 30
        ·
          by_cases h_0_1 : i.val < 15
          ·
            have h := List.all_eq_true.mp ker1_c0 (i.val - 0) (List.mem_range.mpr (by omega))
            rw [show 0 + (i.val - 0) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker1_c1 (i.val - 15) (List.mem_range.mpr (by omega))
            rw [show 15 + (i.val - 15) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker1_c2 (i.val - 30) (List.mem_range.mpr (by omega))
          rw [show 30 + (i.val - 30) = i.val by omega] at h
          exact h
      ·
        by_cases h_3_5 : i.val < 75
        ·
          by_cases h_3_4 : i.val < 60
          ·
            have h := List.all_eq_true.mp ker1_c3 (i.val - 45) (List.mem_range.mpr (by omega))
            rw [show 45 + (i.val - 45) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker1_c4 (i.val - 60) (List.mem_range.mpr (by omega))
            rw [show 60 + (i.val - 60) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker1_c5 (i.val - 75) (List.mem_range.mpr (by omega))
          rw [show 75 + (i.val - 75) = i.val by omega] at h
          exact h
    ·
      by_cases h_6_10 : i.val < 135
      ·
        by_cases h_6_8 : i.val < 120
        ·
          by_cases h_6_7 : i.val < 105
          ·
            have h := List.all_eq_true.mp ker1_c6 (i.val - 90) (List.mem_range.mpr (by omega))
            rw [show 90 + (i.val - 90) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker1_c7 (i.val - 105) (List.mem_range.mpr (by omega))
            rw [show 105 + (i.val - 105) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker1_c8 (i.val - 120) (List.mem_range.mpr (by omega))
          rw [show 120 + (i.val - 120) = i.val by omega] at h
          exact h
      ·
        by_cases h_9_10 : i.val < 150
        ·
          have h := List.all_eq_true.mp ker1_c9 (i.val - 135) (List.mem_range.mpr (by omega))
          rw [show 135 + (i.val - 135) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker1_c10 (i.val - 150) (List.mem_range.mpr (by omega))
          rw [show 150 + (i.val - 150) = i.val by omega] at h
          exact h
  unfold checkKerAt_1 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK16L3D6.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK16L3D6.Sys0_M.kernel1_ok
