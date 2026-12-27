module
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DKerProducts
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel4List : List Nat := [917, 205, 41, 650, 16, 602, 819, 336, 340, 42, 529, 117, 36, 554, 228, 148, 940, 779, 900, 990, 598, 713, 21, 562, 430, 535, 709, 654, 355, 215, 0, 652, 703, 810, 10, 285, 890, 941, 322, 354, 187, 910, 673, 611, 418, 794, 283, 468, 247, 717, 747, 165, 482, 512, 494, 86, 121, 375, 347, 791, 803, 1005, 33, 1006, 37, 667, 1006, 988, 975, 9, 391, 942, 1004, 977, 481, 721, 779, 822, 635, 72, 91, 590, 224, 548, 594, 709, 690, 299, 358, 439, 198, 198, 220, 220, 243, 375, 138, 995, 769, 889, 256, 0, 0, 0, 0, 616, 130, 355, 939, 848, 573, 380, 857, 552, 1, 0, 0]
private theorem kernel4List_len : kernel4List.length = 117 := by decide +kernel
def kernel4 : Fin 117 → ZMod 1009 := fun i => (kernel4List.getD i.val 0 : ZMod 1009)
private def checkKerAt_4 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 19 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 19 rs.i) (tagModNat 4 rs.j) rs colsList kernel4List % 1009) 0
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
private theorem ker4_c5 : ((List.range 10).all fun off => checkKerAt_4 (100 + off)) = true :=
  kernelBlock5 4 (by decide)
theorem kernel4_ok : reduceMat 1009 rowMatrix *ᵥ kernel4 = 0 := by
  apply kernel_of_checkKernelSpec 19 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel4List kernel4List_len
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
end Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D

#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D.kernel4_ok
