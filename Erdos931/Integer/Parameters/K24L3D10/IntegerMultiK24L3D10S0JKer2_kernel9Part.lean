module
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JKerProducts
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel9List : List Nat := [884, 355, 293, 502, 749, 536, 842, 25, 388, 398, 84, 699, 735, 119, 936, 110, 907, 236, 1003, 668, 253, 680, 511, 920, 507, 750, 748, 134, 651, 686, 527, 132, 217, 987, 367, 699, 594, 439, 482, 3, 599, 621, 498, 838, 687, 354, 115, 218, 814, 51, 275, 650, 157, 970, 360, 288, 735, 792, 330, 647, 411, 122, 775, 170, 648, 819, 897, 699, 861, 73, 485, 914, 540, 363, 718, 422, 544, 918, 523, 186, 419, 578, 626, 779, 534, 332, 227, 170, 259, 921, 872, 765, 932, 305, 375, 177, 405, 482, 929, 519, 212, 458, 333, 81, 554, 110, 272, 673, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
private theorem kernel9List_len : kernel9List.length = 120 := by decide +kernel
def kernel9 : Fin 120 → ZMod 1009 := fun i => (kernel9List.getD i.val 0 : ZMod 1009)
private def checkKerAt_9 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 24 rs.i) (tagModNat 3 rs.j) rs colsList kernel9List % 1009) 0
private theorem ker9_c0 : ((List.range 20).all fun off => checkKerAt_9 (0 + off)) = true :=
  kernelBlock0 9 (by decide)
private theorem ker9_c1 : ((List.range 20).all fun off => checkKerAt_9 (20 + off)) = true :=
  kernelBlock1 9 (by decide)
private theorem ker9_c2 : ((List.range 20).all fun off => checkKerAt_9 (40 + off)) = true :=
  kernelBlock2 9 (by decide)
private theorem ker9_c3 : ((List.range 20).all fun off => checkKerAt_9 (60 + off)) = true :=
  kernelBlock3 9 (by decide)
private theorem ker9_c4 : ((List.range 20).all fun off => checkKerAt_9 (80 + off)) = true :=
  kernelBlock4 9 (by decide)
private theorem ker9_c5 : ((List.range 8).all fun off => checkKerAt_9 (100 + off)) = true :=
  kernelBlock5 9 (by decide)
theorem kernel9_ok : reduceMat 1009 rowMatrix *ᵥ kernel9 = 0 := by
  apply kernel_of_checkKernelSpec 24 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel9List kernel9List_len
  intro i
  have hok : checkKerAt_9 i.val = true := by
    by_cases h_0_5 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker9_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker9_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker9_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_5 : i.val < 100
      ·
        by_cases h_3_4 : i.val < 80
        ·
          have h := List.all_eq_true.mp ker9_c3 (i.val - 60) (List.mem_range.mpr (by omega))
          rw [show 60 + (i.val - 60) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker9_c4 (i.val - 80) (List.mem_range.mpr (by omega))
          rw [show 80 + (i.val - 80) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker9_c5 (i.val - 100) (List.mem_range.mpr (by omega))
        rw [show 100 + (i.val - 100) = i.val by omega] at h
        exact h
  unfold checkKerAt_9 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J.kernel9_ok
