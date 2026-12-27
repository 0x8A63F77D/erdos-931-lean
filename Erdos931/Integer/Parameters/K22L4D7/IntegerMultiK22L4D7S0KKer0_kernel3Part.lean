module
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KKerProducts
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel3List : List Nat := [898, 116, 24, 914, 927, 956, 897, 464, 932, 508, 150, 569, 984, 47, 937, 505, 976, 295, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 487, 725, 909, 445, 980, 843, 595, 878, 476, 344, 136, 688, 615, 960, 0, 0, 0, 0, 0, 0, 0, 717, 517, 551, 215, 318, 462, 237, 340, 284, 261, 280, 144, 802, 406, 463, 48, 51, 967, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 348, 554, 834, 588, 405, 854, 204, 502, 421, 912, 338, 359, 788, 965, 0, 0, 0, 0, 0, 0, 0, 426, 175, 296, 502, 280, 996, 460, 659, 728, 531, 322, 21, 657, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel3List_len : kernel3List.length = 141 := by decide +kernel
def kernel3 : Fin 141 → ZMod 1009 := fun i => (kernel3List.getD i.val 0 : ZMod 1009)
private def checkKerAt_3 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) rs colsList kernel3List % 1009) 0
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
  apply kernel_of_checkKernelSpec 22 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel3List kernel3List_len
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
end Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.kernel3_ok
