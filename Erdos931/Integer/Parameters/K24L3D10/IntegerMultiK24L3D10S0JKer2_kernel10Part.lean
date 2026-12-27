module
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JKerProducts
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel10List : List Nat := [661, 843, 718, 736, 472, 259, 875, 344, 655, 931, 109, 12, 553, 1, 69, 1003, 783, 70, 799, 164, 142, 835, 41, 96, 245, 501, 858, 71, 664, 577, 341, 772, 154, 9, 150, 66, 157, 320, 2, 731, 136, 801, 626, 121, 441, 589, 122, 135, 855, 675, 999, 343, 155, 631, 273, 311, 57, 41, 172, 531, 693, 683, 199, 812, 960, 979, 130, 537, 590, 793, 420, 505, 909, 20, 258, 950, 368, 407, 981, 405, 374, 141, 349, 387, 773, 133, 309, 303, 617, 915, 234, 631, 900, 95, 936, 736, 1002, 716, 599, 904, 717, 338, 114, 330, 108, 754, 936, 44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
private theorem kernel10List_len : kernel10List.length = 120 := by decide +kernel
def kernel10 : Fin 120 → ZMod 1009 := fun i => (kernel10List.getD i.val 0 : ZMod 1009)
private def checkKerAt_10 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 24 rs.i) (tagModNat 3 rs.j) rs colsList kernel10List % 1009) 0
private theorem ker10_c0 : ((List.range 20).all fun off => checkKerAt_10 (0 + off)) = true :=
  kernelBlock0 10 (by decide)
private theorem ker10_c1 : ((List.range 20).all fun off => checkKerAt_10 (20 + off)) = true :=
  kernelBlock1 10 (by decide)
private theorem ker10_c2 : ((List.range 20).all fun off => checkKerAt_10 (40 + off)) = true :=
  kernelBlock2 10 (by decide)
private theorem ker10_c3 : ((List.range 20).all fun off => checkKerAt_10 (60 + off)) = true :=
  kernelBlock3 10 (by decide)
private theorem ker10_c4 : ((List.range 20).all fun off => checkKerAt_10 (80 + off)) = true :=
  kernelBlock4 10 (by decide)
private theorem ker10_c5 : ((List.range 8).all fun off => checkKerAt_10 (100 + off)) = true :=
  kernelBlock5 10 (by decide)
theorem kernel10_ok : reduceMat 1009 rowMatrix *ᵥ kernel10 = 0 := by
  apply kernel_of_checkKernelSpec 24 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel10List kernel10List_len
  intro i
  have hok : checkKerAt_10 i.val = true := by
    by_cases h_0_5 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker10_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker10_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker10_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_5 : i.val < 100
      ·
        by_cases h_3_4 : i.val < 80
        ·
          have h := List.all_eq_true.mp ker10_c3 (i.val - 60) (List.mem_range.mpr (by omega))
          rw [show 60 + (i.val - 60) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker10_c4 (i.val - 80) (List.mem_range.mpr (by omega))
          rw [show 80 + (i.val - 80) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker10_c5 (i.val - 100) (List.mem_range.mpr (by omega))
        rw [show 100 + (i.val - 100) = i.val by omega] at h
        exact h
  unfold checkKerAt_10 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J.kernel10_ok
