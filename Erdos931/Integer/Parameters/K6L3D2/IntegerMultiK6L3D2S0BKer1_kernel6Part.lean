module
public import Erdos931.Integer.Parameters.K6L3D2.IntegerMultiK6L3D2S0BKerProducts
public import Erdos931.Integer.Parameters.K6L3D2.IntegerMultiK6L3D2S0BBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel6List : List Nat := [518, 329, 486, 340, 872, 1000, 988, 429, 83, 17, 394, 452, 712, 549, 136, 306, 130, 204, 79, 901, 182, 788, 417, 518, 0, 329, 620, 230, 241, 95, 115, 408, 989, 95, 37, 159, 611, 128, 349, 510, 465, 436, 67, 968, 242, 460, 124, 330, 723, 6, 191, 422, 771, 118, 564, 861, 3, 316, 990, 578, 928, 908, 170, 545, 887, 787, 482, 204, 2, 60, 894, 598, 971, 524, 292, 747, 326, 952, 738, 934, 556, 182, 510, 168, 873, 283, 474, 537, 182, 467, 710, 981, 101, 862, 93, 464, 710, 505, 45, 101, 846, 220, 301, 473, 686, 354, 80, 629, 638, 5, 100, 542, 196, 793, 382, 621, 498, 628, 712, 256, 96, 969, 504, 885, 47, 622, 163, 630, 982, 890, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private theorem kernel6List_len : kernel6List.length = 139 := by decide +kernel
def kernel6 : Fin 139 → ZMod 1009 := fun i => (kernel6List.getD i.val 0 : ZMod 1009)
private def checkKerAt_6 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 6 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 6 rs.i) (tagModNat 3 rs.j) rs colsList kernel6List % 1009) 0
private theorem ker6_c0 : ((List.range 20).all fun off => checkKerAt_6 (0 + off)) = true :=
  kernelBlock0 6 (by decide)
private theorem ker6_c1 : ((List.range 20).all fun off => checkKerAt_6 (20 + off)) = true :=
  kernelBlock1 6 (by decide)
private theorem ker6_c2 : ((List.range 20).all fun off => checkKerAt_6 (40 + off)) = true :=
  kernelBlock2 6 (by decide)
private theorem ker6_c3 : ((List.range 20).all fun off => checkKerAt_6 (60 + off)) = true :=
  kernelBlock3 6 (by decide)
private theorem ker6_c4 : ((List.range 20).all fun off => checkKerAt_6 (80 + off)) = true :=
  kernelBlock4 6 (by decide)
private theorem ker6_c5 : ((List.range 20).all fun off => checkKerAt_6 (100 + off)) = true :=
  kernelBlock5 6 (by decide)
private theorem ker6_c6 : ((List.range 12).all fun off => checkKerAt_6 (120 + off)) = true :=
  kernelBlock6 6 (by decide)
theorem kernel6_ok : reduceMat 1009 rowMatrix *ᵥ kernel6 = 0 := by
  apply kernel_of_checkKernelSpec 6 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel6List kernel6List_len
  intro i
  have hok : checkKerAt_6 i.val = true := by
    by_cases h_0_6 : i.val < 80
    ·
      by_cases h_0_3 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker6_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker6_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        by_cases h_2_3 : i.val < 60
        ·
          have h := List.all_eq_true.mp ker6_c2 (i.val - 40) (List.mem_range.mpr (by omega))
          rw [show 40 + (i.val - 40) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker6_c3 (i.val - 60) (List.mem_range.mpr (by omega))
          rw [show 60 + (i.val - 60) = i.val by omega] at h
          exact h
    ·
      by_cases h_4_6 : i.val < 120
      ·
        by_cases h_4_5 : i.val < 100
        ·
          have h := List.all_eq_true.mp ker6_c4 (i.val - 80) (List.mem_range.mpr (by omega))
          rw [show 80 + (i.val - 80) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker6_c5 (i.val - 100) (List.mem_range.mpr (by omega))
          rw [show 100 + (i.val - 100) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker6_c6 (i.val - 120) (List.mem_range.mpr (by omega))
        rw [show 120 + (i.val - 120) = i.val by omega] at h
        exact h
  unfold checkKerAt_6 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B

#print axioms Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B.kernel6_ok
