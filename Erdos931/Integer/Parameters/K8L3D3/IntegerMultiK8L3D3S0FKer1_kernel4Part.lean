module
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FKerProducts
public import Erdos931.Integer.Parameters.K8L3D3.IntegerMultiK8L3D3S0FBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel4List : List Nat := [915, 281, 35, 875, 726, 197, 524, 221, 815, 33, 252, 427, 72, 51, 710, 553, 491, 423, 314, 248, 725, 507, 555, 514, 848, 235, 323, 302, 199, 141, 778, 172, 503, 563, 53, 772, 503, 486, 871, 316, 890, 831, 25, 926, 458, 646, 548, 259, 833, 470, 638, 87, 114, 247, 830, 223, 101, 76, 874, 796, 991, 285, 829, 191, 183, 7, 163, 733, 119, 300, 842, 526, 145, 803, 679, 463, 814, 900, 152, 380, 120, 979, 339, 627, 732, 142, 752, 787, 168, 309, 621, 570, 718, 879, 722, 124, 223, 270, 169, 952, 8, 565, 208, 846, 16, 751, 998, 9, 238, 577, 215, 34, 659, 992, 433, 715, 323, 415, 441, 995, 450, 633, 264, 378, 828, 184, 212, 550, 427, 329, 668, 652, 645, 960, 368, 904, 549, 38, 101, 43, 90, 907, 289, 520, 930, 341, 263, 642, 454, 856, 515, 17, 791, 794, 421, 387, 0, 0, 0, 0, 1, 0]
private theorem kernel4List_len : kernel4List.length = 162 := by decide +kernel
def kernel4 : Fin 162 → ZMod 1009 := fun i => (kernel4List.getD i.val 0 : ZMod 1009)
private def checkKerAt_4 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 8 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 8 rs.i) (tagModNat 3 rs.j) rs colsList kernel4List % 1009) 0
private theorem ker4_c0 : ((List.range 15).all fun off => checkKerAt_4 (0 + off)) = true :=
  kernelBlock0 4 (by decide)
private theorem ker4_c1 : ((List.range 15).all fun off => checkKerAt_4 (15 + off)) = true :=
  kernelBlock1 4 (by decide)
private theorem ker4_c2 : ((List.range 15).all fun off => checkKerAt_4 (30 + off)) = true :=
  kernelBlock2 4 (by decide)
private theorem ker4_c3 : ((List.range 15).all fun off => checkKerAt_4 (45 + off)) = true :=
  kernelBlock3 4 (by decide)
private theorem ker4_c4 : ((List.range 15).all fun off => checkKerAt_4 (60 + off)) = true :=
  kernelBlock4 4 (by decide)
private theorem ker4_c5 : ((List.range 15).all fun off => checkKerAt_4 (75 + off)) = true :=
  kernelBlock5 4 (by decide)
private theorem ker4_c6 : ((List.range 15).all fun off => checkKerAt_4 (90 + off)) = true :=
  kernelBlock6 4 (by decide)
private theorem ker4_c7 : ((List.range 15).all fun off => checkKerAt_4 (105 + off)) = true :=
  kernelBlock7 4 (by decide)
private theorem ker4_c8 : ((List.range 15).all fun off => checkKerAt_4 (120 + off)) = true :=
  kernelBlock8 4 (by decide)
private theorem ker4_c9 : ((List.range 15).all fun off => checkKerAt_4 (135 + off)) = true :=
  kernelBlock9 4 (by decide)
private theorem ker4_c10 : ((List.range 6).all fun off => checkKerAt_4 (150 + off)) = true :=
  kernelBlock10 4 (by decide)
theorem kernel4_ok : reduceMat 1009 rowMatrix *ᵥ kernel4 = 0 := by
  apply kernel_of_checkKernelSpec 8 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel4List kernel4List_len
  intro i
  have hok : checkKerAt_4 i.val = true := by
    by_cases h_0_10 : i.val < 90
    ·
      by_cases h_0_5 : i.val < 45
      ·
        by_cases h_0_2 : i.val < 30
        ·
          by_cases h_0_1 : i.val < 15
          ·
            have h := List.all_eq_true.mp ker4_c0 (i.val - 0) (List.mem_range.mpr (by omega))
            rw [show 0 + (i.val - 0) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker4_c1 (i.val - 15) (List.mem_range.mpr (by omega))
            rw [show 15 + (i.val - 15) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker4_c2 (i.val - 30) (List.mem_range.mpr (by omega))
          rw [show 30 + (i.val - 30) = i.val by omega] at h
          exact h
      ·
        by_cases h_3_5 : i.val < 75
        ·
          by_cases h_3_4 : i.val < 60
          ·
            have h := List.all_eq_true.mp ker4_c3 (i.val - 45) (List.mem_range.mpr (by omega))
            rw [show 45 + (i.val - 45) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker4_c4 (i.val - 60) (List.mem_range.mpr (by omega))
            rw [show 60 + (i.val - 60) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker4_c5 (i.val - 75) (List.mem_range.mpr (by omega))
          rw [show 75 + (i.val - 75) = i.val by omega] at h
          exact h
    ·
      by_cases h_6_10 : i.val < 135
      ·
        by_cases h_6_8 : i.val < 120
        ·
          by_cases h_6_7 : i.val < 105
          ·
            have h := List.all_eq_true.mp ker4_c6 (i.val - 90) (List.mem_range.mpr (by omega))
            rw [show 90 + (i.val - 90) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp ker4_c7 (i.val - 105) (List.mem_range.mpr (by omega))
            rw [show 105 + (i.val - 105) = i.val by omega] at h
            exact h
        ·
          have h := List.all_eq_true.mp ker4_c8 (i.val - 120) (List.mem_range.mpr (by omega))
          rw [show 120 + (i.val - 120) = i.val by omega] at h
          exact h
      ·
        by_cases h_9_10 : i.val < 150
        ·
          have h := List.all_eq_true.mp ker4_c9 (i.val - 135) (List.mem_range.mpr (by omega))
          rw [show 135 + (i.val - 135) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker4_c10 (i.val - 150) (List.mem_range.mpr (by omega))
          rw [show 150 + (i.val - 150) = i.val by omega] at h
          exact h
  unfold checkKerAt_4 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F

#print axioms Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F.kernel4_ok
