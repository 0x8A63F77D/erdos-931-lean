module
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DKerProducts
public import Erdos931.Integer.Parameters.K19L4D6.IntegerMultiK19L4D6S0DBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel1List : List Nat := [684, 865, 616, 873, 578, 308, 633, 478, 754, 682, 200, 607, 238, 261, 942, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 757, 71, 952, 149, 232, 922, 620, 651, 350, 987, 994, 211, 0, 0, 0, 0, 0, 0, 247, 254, 623, 398, 42, 570, 589, 192, 968, 86, 535, 19, 382, 499, 949, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 645, 663, 74, 494, 599, 200, 976, 885, 736, 136, 364, 595, 0, 0, 0, 0, 0, 0, 233, 479, 256, 76, 818, 503, 35, 351, 758, 628, 680, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel1List_len : kernel1List.length = 117 := by decide +kernel
def kernel1 : Fin 117 → ZMod 1009 := fun i => (kernel1List.getD i.val 0 : ZMod 1009)
private def checkKerAt_1 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 19 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 19 rs.i) (tagModNat 4 rs.j) rs colsList kernel1List % 1009) 0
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
private theorem ker1_c5 : ((List.range 10).all fun off => checkKerAt_1 (100 + off)) = true :=
  kernelBlock5 1 (by decide)
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1 = 0 := by
  apply kernel_of_checkKernelSpec 19 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel1List kernel1List_len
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
end Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D

#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D.kernel1_ok
