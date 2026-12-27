module
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JKerProducts
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel4List : List Nat := [279, 616, 209, 30, 746, 546, 149, 12, 192, 695, 240, 304, 957, 926, 777, 161, 307, 639, 934, 452, 339, 413, 141, 493, 108, 998, 502, 498, 911, 408, 316, 415, 655, 387, 265, 160, 959, 517, 62, 789, 809, 289, 672, 567, 134, 495, 683, 508, 998, 708, 760, 22, 566, 470, 649, 170, 592, 383, 671, 101, 583, 876, 999, 780, 279, 120, 356, 521, 735, 18, 110, 501, 736, 429, 812, 455, 693, 610, 803, 177, 341, 756, 40, 541, 370, 937, 981, 103, 948, 198, 514, 19, 228, 647, 302, 653, 499, 723, 161, 549, 659, 642, 547, 130, 632, 941, 223, 592, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel4List_len : kernel4List.length = 120 := by decide +kernel
def kernel4 : Fin 120 → ZMod 1009 := fun i => (kernel4List.getD i.val 0 : ZMod 1009)
private def checkKerAt_4 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 24 rs.i) (tagModNat 3 rs.j) rs colsList kernel4List % 1009) 0
private theorem ker4_c0 : ((List.range 20).all fun off => checkKerAt_4 (0 + off)) = true :=
  kernelBlock0 4 (by decide)
private theorem ker4_c1 : ((List.range 20).all fun off => checkKerAt_4 (20 + off)) = true :=
  kernelBlock1 4 (by decide)
private theorem ker4_c2 : ((List.range 20).all fun off => checkKerAt_4 (40 + off)) = true :=
  kernelBlock2 4 (by decide)
private theorem ker4_c3 : ((List.range 20).all fun off => checkKerAt_4 (60 + off)) = true :=
  kernelBlock3 4 (by decide)
private theorem ker4_c4 : ((List.range 20).all fun off => checkKerAt_4 (80 + off)) = true :=
  kernelBlock4 4 (by decide)
private theorem ker4_c5 : ((List.range 8).all fun off => checkKerAt_4 (100 + off)) = true :=
  kernelBlock5 4 (by decide)
theorem kernel4_ok : reduceMat 1009 rowMatrix *ᵥ kernel4 = 0 := by
  apply kernel_of_checkKernelSpec 24 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel4List kernel4List_len
  intro i
  have hok : checkKerAt_4 i.val = true := by
    by_cases h_0_5 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker4_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker4_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker4_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_5 : i.val < 100
      ·
        by_cases h_3_4 : i.val < 80
        ·
          have h := List.all_eq_true.mp ker4_c3 (i.val - 60) (List.mem_range.mpr (by omega))
          rw [show 60 + (i.val - 60) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker4_c4 (i.val - 80) (List.mem_range.mpr (by omega))
          rw [show 80 + (i.val - 80) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker4_c5 (i.val - 100) (List.mem_range.mpr (by omega))
        rw [show 100 + (i.val - 100) = i.val by omega] at h
        exact h
  unfold checkKerAt_4 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J.kernel4_ok
