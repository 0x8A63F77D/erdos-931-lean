module
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FKerProducts
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel1List : List Nat := [687, 435, 18, 274, 572, 263, 821, 571, 768, 16, 949, 515, 323, 223, 384, 699, 379, 960, 373, 146, 759, 869, 761, 644, 867, 252, 856, 53, 705, 871, 1002, 340, 584, 725, 507, 461, 389, 758, 81, 70, 291, 246, 875, 357, 519, 853, 561, 317, 623, 627, 945, 799, 75, 266, 604, 336, 546, 289, 990, 425, 51, 126, 351, 169, 530, 80, 565, 838, 341, 301, 9, 104, 412, 628, 258, 933, 520, 702, 823, 598, 973, 520, 899, 900, 947, 143, 821, 93, 819, 834, 319, 610, 845, 372, 464, 171, 586, 214, 611, 250, 838, 995, 54, 128, 489, 23, 222, 903, 579, 659, 503, 523, 712, 368, 632, 175, 870, 357, 26, 279, 132, 922, 729, 321, 244, 202, 513, 124, 1008, 490, 673, 625, 880, 90, 910, 588, 238, 351, 752, 869, 719, 910, 904, 129, 445, 140, 935, 340, 331, 844, 66, 755, 889, 301, 694, 962, 0, 1, 0, 0, 0, 0]
private theorem kernel1List_len : kernel1List.length = 162 := by decide +kernel
def kernel1 : Fin 162 → ZMod 1009 := fun i => (kernel1List.getD i.val 0 : ZMod 1009)
private def checkKerAt_1 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 8 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 8 rs.i) (tagModNat 3 rs.j) rs colsList kernel1List % 1009) 0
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
private theorem ker1_c10 : ((List.range 6).all fun off => checkKerAt_1 (150 + off)) = true :=
  kernelBlock10 1 (by decide)
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1 = 0 := by
  apply kernel_of_checkKernelSpec 8 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel1List kernel1List_len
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
end Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F

#print axioms Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F.kernel1_ok
