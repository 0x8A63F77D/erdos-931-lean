module
public import Erdos931.Integer.Parameters.K6L3D2.IntegerMultiK6L3D2S0BKerProducts
public import Erdos931.Integer.Parameters.K6L3D2.IntegerMultiK6L3D2S0BBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel3List : List Nat := [472, 346, 188, 822, 916, 583, 58, 365, 286, 235, 390, 860, 656, 839, 390, 428, 100, 522, 947, 822, 738, 321, 991, 30, 0, 822, 223, 349, 148, 484, 426, 962, 622, 379, 893, 259, 776, 12, 296, 901, 525, 380, 923, 257, 843, 83, 482, 412, 174, 456, 405, 589, 426, 895, 231, 918, 559, 383, 355, 705, 682, 424, 722, 1002, 738, 307, 933, 332, 864, 236, 257, 98, 234, 607, 308, 885, 788, 682, 125, 714, 737, 185, 724, 712, 707, 713, 460, 535, 441, 195, 379, 280, 318, 37, 192, 260, 570, 592, 780, 279, 299, 983, 94, 165, 911, 0, 700, 679, 996, 222, 170, 877, 231, 181, 337, 232, 672, 263, 2, 44, 473, 294, 850, 16, 835, 23, 337, 662, 750, 716, 0, 0, 0, 0, 0, 1, 0, 0, 0]
private theorem kernel3List_len : kernel3List.length = 139 := by decide +kernel
def kernel3 : Fin 139 → ZMod 1009 := fun i => (kernel3List.getD i.val 0 : ZMod 1009)
private def checkKerAt_3 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 6 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 6 rs.i) (tagModNat 3 rs.j) rs colsList kernel3List % 1009) 0
private theorem ker3_c0 : ((List.range 20).all fun off => checkKerAt_3 (0 + off)) = true :=
  kernelBlock0 3 (by decide)
private theorem ker3_c1 : ((List.range 20).all fun off => checkKerAt_3 (20 + off)) = true :=
  kernelBlock1 3 (by decide)
private theorem ker3_c2 : ((List.range 20).all fun off => checkKerAt_3 (40 + off)) = true :=
  kernelBlock2 3 (by decide)
private theorem ker3_c3 : ((List.range 20).all fun off => checkKerAt_3 (60 + off)) = true :=
  kernelBlock3 3 (by decide)
private theorem ker3_c4 : ((List.range 20).all fun off => checkKerAt_3 (80 + off)) = true :=
  kernelBlock4 3 (by decide)
private theorem ker3_c5 : ((List.range 20).all fun off => checkKerAt_3 (100 + off)) = true :=
  kernelBlock5 3 (by decide)
private theorem ker3_c6 : ((List.range 12).all fun off => checkKerAt_3 (120 + off)) = true :=
  kernelBlock6 3 (by decide)
theorem kernel3_ok : reduceMat 1009 rowMatrix *ᵥ kernel3 = 0 := by
  apply kernel_of_checkKernelSpec 6 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel3List kernel3List_len
  intro i
  have hok : checkKerAt_3 i.val = true := by
    by_cases h_0_6 : i.val < 80
    ·
      by_cases h_0_3 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker3_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker3_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        by_cases h_2_3 : i.val < 60
        ·
          have h := List.all_eq_true.mp ker3_c2 (i.val - 40) (List.mem_range.mpr (by omega))
          rw [show 40 + (i.val - 40) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker3_c3 (i.val - 60) (List.mem_range.mpr (by omega))
          rw [show 60 + (i.val - 60) = i.val by omega] at h
          exact h
    ·
      by_cases h_4_6 : i.val < 120
      ·
        by_cases h_4_5 : i.val < 100
        ·
          have h := List.all_eq_true.mp ker3_c4 (i.val - 80) (List.mem_range.mpr (by omega))
          rw [show 80 + (i.val - 80) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker3_c5 (i.val - 100) (List.mem_range.mpr (by omega))
          rw [show 100 + (i.val - 100) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker3_c6 (i.val - 120) (List.mem_range.mpr (by omega))
        rw [show 120 + (i.val - 120) = i.val by omega] at h
        exact h
  unfold checkKerAt_3 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B

#print axioms Conjectures.Erdos.P931.IntegerMultiK6L3D2.Sys0_B.kernel3_ok
