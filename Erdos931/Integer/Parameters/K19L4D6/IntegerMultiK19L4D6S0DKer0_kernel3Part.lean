module
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DKerProducts
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel3List : List Nat := [336, 36, 755, 395, 998, 514, 99, 409, 188, 421, 648, 830, 496, 79, 550, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 311, 349, 127, 580, 784, 304, 220, 836, 533, 460, 786, 323, 0, 0, 0, 0, 0, 0, 502, 390, 558, 30, 872, 808, 457, 394, 852, 128, 682, 416, 597, 594, 833, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 50, 840, 728, 715, 426, 715, 534, 450, 322, 654, 276, 691, 0, 0, 0, 0, 0, 0, 125, 371, 414, 428, 536, 416, 180, 669, 881, 296, 134, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel3List_len : kernel3List.length = 117 := by decide +kernel
def kernel3 : Fin 117 → ZMod 1009 := fun i => (kernel3List.getD i.val 0 : ZMod 1009)
private def checkKerAt_3 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 19 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 19 rs.i) (tagModNat 4 rs.j) rs colsList kernel3List % 1009) 0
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
private theorem ker3_c5 : ((List.range 10).all fun off => checkKerAt_3 (100 + off)) = true :=
  kernelBlock5 3 (by decide)
theorem kernel3_ok : reduceMat 1009 rowMatrix *ᵥ kernel3 = 0 := by
  apply kernel_of_checkKernelSpec 19 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel3List kernel3List_len
  intro i
  have hok : checkKerAt_3 i.val = true := by
    by_cases h_0_5 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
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
        have h := List.all_eq_true.mp ker3_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_5 : i.val < 100
      ·
        by_cases h_3_4 : i.val < 80
        ·
          have h := List.all_eq_true.mp ker3_c3 (i.val - 60) (List.mem_range.mpr (by omega))
          rw [show 60 + (i.val - 60) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker3_c4 (i.val - 80) (List.mem_range.mpr (by omega))
          rw [show 80 + (i.val - 80) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker3_c5 (i.val - 100) (List.mem_range.mpr (by omega))
        rw [show 100 + (i.val - 100) = i.val by omega] at h
        exact h
  unfold checkKerAt_3 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D

#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D.kernel3_ok
