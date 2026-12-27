module
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JKerProducts
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel13List : List Nat := [306, 522, 237, 563, 565, 483, 129, 944, 737, 723, 958, 290, 586, 150, 532, 195, 957, 628, 666, 185, 64, 1007, 786, 698, 978, 536, 496, 573, 611, 514, 121, 723, 288, 948, 807, 504, 752, 799, 488, 848, 363, 461, 408, 228, 191, 120, 431, 148, 663, 2, 29, 22, 727, 774, 892, 425, 521, 294, 407, 258, 259, 61, 935, 212, 803, 493, 119, 847, 293, 795, 810, 803, 470, 4, 576, 878, 227, 67, 700, 873, 348, 717, 498, 615, 509, 170, 479, 491, 643, 314, 782, 682, 663, 39, 345, 835, 219, 167, 129, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
private theorem kernel13List_len : kernel13List.length = 114 := by decide +kernel
def kernel13 : Fin 114 → ZMod 1009 := fun i => (kernel13List.getD i.val 0 : ZMod 1009)
private def checkKerAt_13 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 22 rs.i) (tagModNat 3 rs.j) rs colsList kernel13List % 1009) 0
private theorem ker13_c0 : ((List.range 20).all fun off => checkKerAt_13 (0 + off)) = true :=
  kernelBlock0 13 (by decide)
private theorem ker13_c1 : ((List.range 20).all fun off => checkKerAt_13 (20 + off)) = true :=
  kernelBlock1 13 (by decide)
private theorem ker13_c2 : ((List.range 20).all fun off => checkKerAt_13 (40 + off)) = true :=
  kernelBlock2 13 (by decide)
private theorem ker13_c3 : ((List.range 20).all fun off => checkKerAt_13 (60 + off)) = true :=
  kernelBlock3 13 (by decide)
private theorem ker13_c4 : ((List.range 19).all fun off => checkKerAt_13 (80 + off)) = true :=
  kernelBlock4 13 (by decide)
theorem kernel13_ok : reduceMat 1009 rowMatrix *ᵥ kernel13 = 0 := by
  apply kernel_of_checkKernelSpec 22 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel13List kernel13List_len
  intro i
  have hok : checkKerAt_13 i.val = true := by
    by_cases h_0_4 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker13_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker13_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker13_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_4 : i.val < 80
      ·
        have h := List.all_eq_true.mp ker13_c3 (i.val - 60) (List.mem_range.mpr (by omega))
        rw [show 60 + (i.val - 60) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp ker13_c4 (i.val - 80) (List.mem_range.mpr (by omega))
        rw [show 80 + (i.val - 80) = i.val by omega] at h
        exact h
  unfold checkKerAt_13 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J.kernel13_ok
