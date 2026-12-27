module
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JKerProducts
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel1List : List Nat := [419, 418, 138, 730, 324, 698, 50, 699, 831, 970, 779, 234, 690, 14, 98, 964, 897, 256, 287, 969, 284, 952, 140, 575, 302, 324, 728, 412, 303, 648, 53, 148, 863, 719, 188, 789, 112, 410, 700, 732, 152, 981, 803, 208, 510, 932, 271, 201, 327, 670, 460, 15, 106, 179, 423, 667, 237, 336, 860, 872, 422, 322, 958, 173, 794, 50, 515, 333, 472, 737, 905, 110, 508, 296, 208, 935, 195, 424, 400, 282, 925, 132, 888, 140, 12, 128, 409, 355, 106, 500, 360, 903, 832, 569, 41, 898, 184, 116, 410, 10, 148, 629, 836, 851, 119, 903, 676, 59, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel1List_len : kernel1List.length = 120 := by decide +kernel
def kernel1 : Fin 120 → ZMod 1009 := fun i => (kernel1List.getD i.val 0 : ZMod 1009)
private def checkKerAt_1 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 24 rs.i) (tagModNat 3 rs.j) rs colsList kernel1List % 1009) 0
private theorem ker1_c0 : ((List.range 20).all fun off => checkKerAt_1 (0 + off)) = true :=
  kernelBlock0 1 (by decide)
private theorem ker1_c1 : ((List.range 20).all fun off => checkKerAt_1 (20 + off)) = true :=
  kernelBlock1 1 (by decide)
private theorem ker1_c2 : ((List.range 20).all fun off => checkKerAt_1 (40 + off)) = true :=
  kernelBlock2 1 (by decide)
private theorem ker1_c3 : ((List.range 20).all fun off => checkKerAt_1 (60 + off)) = true :=
  kernelBlock3 1 (by decide)
private theorem ker1_c4 : ((List.range 20).all fun off => checkKerAt_1 (80 + off)) = true :=
  kernelBlock4 1 (by decide)
private theorem ker1_c5 : ((List.range 8).all fun off => checkKerAt_1 (100 + off)) = true :=
  kernelBlock5 1 (by decide)
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1 = 0 := by
  apply kernel_of_checkKernelSpec 24 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel1List kernel1List_len
  intro i
  have hok : checkKerAt_1 i.val = true := by
    by_cases h_0_5 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker1_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker1_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker1_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_5 : i.val < 100
      ·
        by_cases h_3_4 : i.val < 80
        ·
          have h := List.all_eq_true.mp ker1_c3 (i.val - 60) (List.mem_range.mpr (by omega))
          rw [show 60 + (i.val - 60) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker1_c4 (i.val - 80) (List.mem_range.mpr (by omega))
          rw [show 80 + (i.val - 80) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker1_c5 (i.val - 100) (List.mem_range.mpr (by omega))
        rw [show 100 + (i.val - 100) = i.val by omega] at h
        exact h
  unfold checkKerAt_1 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J.kernel1_ok
