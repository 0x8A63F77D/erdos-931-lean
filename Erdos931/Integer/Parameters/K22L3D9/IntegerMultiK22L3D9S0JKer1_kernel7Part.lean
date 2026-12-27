module
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JKerProducts
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel7List : List Nat := [66, 1007, 505, 344, 29, 29, 193, 358, 465, 20, 205, 202, 945, 88, 859, 583, 282, 501, 232, 45, 189, 401, 723, 30, 271, 960, 39, 334, 100, 870, 961, 284, 25, 736, 229, 104, 280, 549, 1005, 2, 931, 618, 1001, 729, 641, 722, 441, 337, 674, 874, 367, 967, 546, 330, 52, 842, 63, 703, 977, 340, 224, 539, 941, 826, 494, 297, 77, 336, 782, 396, 730, 46, 875, 129, 910, 157, 220, 31, 55, 205, 996, 569, 318, 140, 601, 357, 511, 416, 81, 577, 921, 248, 53, 756, 550, 468, 370, 855, 625, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel7List_len : kernel7List.length = 114 := by decide +kernel
def kernel7 : Fin 114 → ZMod 1009 := fun i => (kernel7List.getD i.val 0 : ZMod 1009)
private def checkKerAt_7 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 22 rs.i) (tagModNat 3 rs.j) rs colsList kernel7List % 1009) 0
private theorem ker7_c0 : ((List.range 20).all fun off => checkKerAt_7 (0 + off)) = true :=
  kernelBlock0 7 (by decide)
private theorem ker7_c1 : ((List.range 20).all fun off => checkKerAt_7 (20 + off)) = true :=
  kernelBlock1 7 (by decide)
private theorem ker7_c2 : ((List.range 20).all fun off => checkKerAt_7 (40 + off)) = true :=
  kernelBlock2 7 (by decide)
private theorem ker7_c3 : ((List.range 20).all fun off => checkKerAt_7 (60 + off)) = true :=
  kernelBlock3 7 (by decide)
private theorem ker7_c4 : ((List.range 19).all fun off => checkKerAt_7 (80 + off)) = true :=
  kernelBlock4 7 (by decide)
theorem kernel7_ok : reduceMat 1009 rowMatrix *ᵥ kernel7 = 0 := by
  apply kernel_of_checkKernelSpec 22 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel7List kernel7List_len
  intro i
  have hok : checkKerAt_7 i.val = true := by
    by_cases h_0_4 : i.val < 60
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
      by_cases h_3_4 : i.val < 80
      ·
        have h := List.all_eq_true.mp ker7_c3 (i.val - 60) (List.mem_range.mpr (by omega))
        rw [show 60 + (i.val - 60) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp ker7_c4 (i.val - 80) (List.mem_range.mpr (by omega))
        rw [show 80 + (i.val - 80) = i.val by omega] at h
        exact h
  unfold checkKerAt_7 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J.kernel7_ok
