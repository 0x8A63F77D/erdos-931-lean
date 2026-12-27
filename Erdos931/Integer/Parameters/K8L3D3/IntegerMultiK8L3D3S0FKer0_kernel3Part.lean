module
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FKerProducts
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel3List : List Nat := [668, 743, 61, 181, 967, 700, 778, 700, 556, 101, 50, 835, 507, 951, 253, 361, 145, 611, 567, 63, 893, 167, 741, 99, 541, 21, 752, 354, 44, 408, 296, 8, 640, 569, 557, 636, 748, 427, 205, 157, 283, 551, 568, 509, 255, 818, 503, 83, 656, 144, 457, 747, 546, 553, 570, 753, 746, 148, 244, 809, 596, 408, 161, 340, 767, 396, 685, 512, 251, 865, 110, 417, 843, 629, 591, 331, 672, 952, 471, 945, 943, 735, 240, 795, 949, 877, 802, 221, 201, 215, 924, 358, 750, 594, 213, 779, 689, 667, 333, 242, 428, 960, 259, 446, 46, 639, 425, 49, 899, 912, 67, 454, 155, 533, 468, 552, 977, 646, 11, 839, 259, 996, 426, 596, 72, 544, 274, 160, 785, 376, 593, 244, 90, 886, 491, 760, 991, 472, 800, 337, 984, 656, 480, 92, 955, 863, 503, 600, 723, 301, 575, 410, 553, 420, 602, 971, 0, 0, 0, 1, 0, 0]
private theorem kernel3List_len : kernel3List.length = 162 := by decide +kernel
def kernel3 : Fin 162 → ZMod 1009 := fun i => (kernel3List.getD i.val 0 : ZMod 1009)
private def checkKerAt_3 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 8 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 8 rs.i) (tagModNat 3 rs.j) rs colsList kernel3List % 1009) 0
private theorem ker3_c0 : ((List.range 15).all fun off => checkKerAt_3 (0 + off)) = true :=
  kernelBlock0 3 (by decide)
private theorem ker3_c1 : ((List.range 15).all fun off => checkKerAt_3 (15 + off)) = true :=
  kernelBlock1 3 (by decide)
private theorem ker3_c2 : ((List.range 15).all fun off => checkKerAt_3 (30 + off)) = true :=
  kernelBlock2 3 (by decide)
private theorem ker3_c3 : ((List.range 15).all fun off => checkKerAt_3 (45 + off)) = true :=
  kernelBlock3 3 (by decide)
private theorem ker3_c4 : ((List.range 15).all fun off => checkKerAt_3 (60 + off)) = true :=
  kernelBlock4 3 (by decide)
private theorem ker3_c5 : ((List.range 15).all fun off => checkKerAt_3 (75 + off)) = true :=
  kernelBlock5 3 (by decide)
private theorem ker3_c6 : ((List.range 15).all fun off => checkKerAt_3 (90 + off)) = true :=
  kernelBlock6 3 (by decide)
private theorem ker3_c7 : ((List.range 15).all fun off => checkKerAt_3 (105 + off)) = true :=
  kernelBlock7 3 (by decide)
private theorem ker3_c8 : ((List.range 15).all fun off => checkKerAt_3 (120 + off)) = true :=
  kernelBlock8 3 (by decide)
private theorem ker3_c9 : ((List.range 15).all fun off => checkKerAt_3 (135 + off)) = true :=
  kernelBlock9 3 (by decide)
private theorem ker3_c10 : ((List.range 6).all fun off => checkKerAt_3 (150 + off)) = true :=
  kernelBlock10 3 (by decide)
theorem kernel3_ok : reduceMat 1009 rowMatrix *ᵥ kernel3 = 0 := by
  apply kernel_of_checkKernelSpec 8 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel3List kernel3List_len
  intro i
  have hok : checkKerAt_3 i.val = true := by
    by_cases h_0_10 : i.val < 90
    ·
      by_cases h_0_5 : i.val < 45
      ·
        by_cases h_0_2 : i.val < 30
        ·
          by_cases h_0_1 : i.val < 15
          ·
            have h := List.all_eq_true.mp ker3_c0 (i.val - 0) (List.mem_range.mpr (by omega))
            rw [show 0 + (i.val - 0) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker3_c1 (i.val - 15) (List.mem_range.mpr (by omega))
            rw [show 15 + (i.val - 15) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker3_c2 (i.val - 30) (List.mem_range.mpr (by omega))
          rw [show 30 + (i.val - 30) = i.val by omega] at h
          exact h
      ·
        by_cases h_3_5 : i.val < 75
        ·
          by_cases h_3_4 : i.val < 60
          ·
            have h := List.all_eq_true.mp ker3_c3 (i.val - 45) (List.mem_range.mpr (by omega))
            rw [show 45 + (i.val - 45) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker3_c4 (i.val - 60) (List.mem_range.mpr (by omega))
            rw [show 60 + (i.val - 60) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker3_c5 (i.val - 75) (List.mem_range.mpr (by omega))
          rw [show 75 + (i.val - 75) = i.val by omega] at h
          exact h
    ·
      by_cases h_6_10 : i.val < 135
      ·
        by_cases h_6_8 : i.val < 120
        ·
          by_cases h_6_7 : i.val < 105
          ·
            have h := List.all_eq_true.mp ker3_c6 (i.val - 90) (List.mem_range.mpr (by omega))
            rw [show 90 + (i.val - 90) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker3_c7 (i.val - 105) (List.mem_range.mpr (by omega))
            rw [show 105 + (i.val - 105) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker3_c8 (i.val - 120) (List.mem_range.mpr (by omega))
          rw [show 120 + (i.val - 120) = i.val by omega] at h
          exact h
      ·
        by_cases h_9_10 : i.val < 150
        ·
          have h := List.all_eq_true.mp ker3_c9 (i.val - 135) (List.mem_range.mpr (by omega))
          rw [show 135 + (i.val - 135) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker3_c10 (i.val - 150) (List.mem_range.mpr (by omega))
          rw [show 150 + (i.val - 150) = i.val by omega] at h
          exact h
  unfold checkKerAt_3 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F

#print axioms Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F.kernel3_ok
