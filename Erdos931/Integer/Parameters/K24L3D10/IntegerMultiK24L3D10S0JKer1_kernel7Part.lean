module
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JKerProducts
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel7List : List Nat := [164, 319, 684, 558, 641, 153, 205, 317, 731, 880, 679, 769, 456, 384, 641, 448, 616, 131, 938, 390, 577, 751, 428, 769, 181, 919, 72, 54, 413, 245, 985, 227, 405, 867, 702, 210, 934, 889, 441, 260, 268, 509, 363, 925, 890, 173, 744, 748, 317, 222, 437, 506, 163, 251, 681, 301, 711, 844, 908, 37, 960, 323, 166, 897, 791, 480, 202, 653, 626, 192, 565, 76, 354, 119, 589, 752, 938, 323, 862, 929, 566, 968, 137, 913, 618, 488, 528, 320, 709, 1007, 22, 616, 488, 147, 956, 658, 286, 996, 184, 799, 421, 674, 103, 550, 614, 508, 930, 873, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
private theorem kernel7List_len : kernel7List.length = 120 := by decide +kernel
def kernel7 : Fin 120 → ZMod 1009 := fun i => (kernel7List.getD i.val 0 : ZMod 1009)
private def checkKerAt_7 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 24 rs.i) (tagModNat 3 rs.j) rs colsList kernel7List % 1009) 0
private theorem ker7_c0 : ((List.range 20).all fun off => checkKerAt_7 (0 + off)) = true :=
  kernelBlock0 7 (by decide)
private theorem ker7_c1 : ((List.range 20).all fun off => checkKerAt_7 (20 + off)) = true :=
  kernelBlock1 7 (by decide)
private theorem ker7_c2 : ((List.range 20).all fun off => checkKerAt_7 (40 + off)) = true :=
  kernelBlock2 7 (by decide)
private theorem ker7_c3 : ((List.range 20).all fun off => checkKerAt_7 (60 + off)) = true :=
  kernelBlock3 7 (by decide)
private theorem ker7_c4 : ((List.range 20).all fun off => checkKerAt_7 (80 + off)) = true :=
  kernelBlock4 7 (by decide)
private theorem ker7_c5 : ((List.range 8).all fun off => checkKerAt_7 (100 + off)) = true :=
  kernelBlock5 7 (by decide)
theorem kernel7_ok : reduceMat 1009 rowMatrix *ᵥ kernel7 = 0 := by
  apply kernel_of_checkKernelSpec 24 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel7List kernel7List_len
  intro i
  have hok : checkKerAt_7 i.val = true := by
    by_cases h_0_5 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker7_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker7_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker7_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_5 : i.val < 100
      ·
        by_cases h_3_4 : i.val < 80
        ·
          have h := List.all_eq_true.mp ker7_c3 (i.val - 60) (List.mem_range.mpr (by omega))
          rw [show 60 + (i.val - 60) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker7_c4 (i.val - 80) (List.mem_range.mpr (by omega))
          rw [show 80 + (i.val - 80) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker7_c5 (i.val - 100) (List.mem_range.mpr (by omega))
        rw [show 100 + (i.val - 100) = i.val by omega] at h
        exact h
  unfold checkKerAt_7 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J.kernel7_ok
