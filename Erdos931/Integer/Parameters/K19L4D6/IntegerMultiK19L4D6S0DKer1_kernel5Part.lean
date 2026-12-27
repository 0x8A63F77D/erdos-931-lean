module
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DKerProducts
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel5List : List Nat := [942, 583, 985, 436, 397, 930, 365, 93, 428, 68, 351, 14, 258, 319, 753, 844, 218, 554, 835, 185, 409, 945, 443, 461, 513, 319, 401, 158, 287, 155, 687, 264, 762, 56, 1003, 809, 106, 544, 320, 253, 498, 978, 229, 677, 346, 1001, 428, 443, 145, 944, 464, 291, 86, 655, 169, 888, 456, 871, 949, 470, 817, 298, 536, 611, 429, 306, 740, 446, 851, 140, 521, 733, 993, 578, 91, 839, 562, 224, 912, 301, 391, 93, 907, 8, 292, 585, 327, 27, 918, 858, 198, 631, 689, 2, 288, 332, 1005, 715, 602, 557, 880, 0, 0, 0, 0, 616, 447, 340, 142, 483, 972, 521, 945, 624, 0, 1, 0]
private theorem kernel5List_len : kernel5List.length = 117 := by decide +kernel
def kernel5 : Fin 117 → ZMod 1009 := fun i => (kernel5List.getD i.val 0 : ZMod 1009)
private def checkKerAt_5 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 19 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 19 rs.i) (tagModNat 4 rs.j) rs colsList kernel5List % 1009) 0
private theorem ker5_c0 : ((List.range 20).all fun off => checkKerAt_5 (0 + off)) = true :=
  kernelBlock0 5 (by decide)
private theorem ker5_c1 : ((List.range 20).all fun off => checkKerAt_5 (20 + off)) = true :=
  kernelBlock1 5 (by decide)
private theorem ker5_c2 : ((List.range 20).all fun off => checkKerAt_5 (40 + off)) = true :=
  kernelBlock2 5 (by decide)
private theorem ker5_c3 : ((List.range 20).all fun off => checkKerAt_5 (60 + off)) = true :=
  kernelBlock3 5 (by decide)
private theorem ker5_c4 : ((List.range 20).all fun off => checkKerAt_5 (80 + off)) = true :=
  kernelBlock4 5 (by decide)
private theorem ker5_c5 : ((List.range 10).all fun off => checkKerAt_5 (100 + off)) = true :=
  kernelBlock5 5 (by decide)
theorem kernel5_ok : reduceMat 1009 rowMatrix *ᵥ kernel5 = 0 := by
  apply kernel_of_checkKernelSpec 19 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel5List kernel5List_len
  intro i
  have hok : checkKerAt_5 i.val = true := by
    by_cases h_0_5 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker5_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker5_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker5_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_5 : i.val < 100
      ·
        by_cases h_3_4 : i.val < 80
        ·
          have h := List.all_eq_true.mp ker5_c3 (i.val - 60) (List.mem_range.mpr (by omega))
          rw [show 60 + (i.val - 60) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker5_c4 (i.val - 80) (List.mem_range.mpr (by omega))
          rw [show 80 + (i.val - 80) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker5_c5 (i.val - 100) (List.mem_range.mpr (by omega))
        rw [show 100 + (i.val - 100) = i.val by omega] at h
        exact h
  unfold checkKerAt_5 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D

#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D.kernel5_ok
