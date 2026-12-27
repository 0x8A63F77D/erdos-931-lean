module
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KKerProducts
public import Erdos931.Integer.Parameters.K22L4D7.IntegerMultiK22L4D7S0KBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel6List : List Nat := [83, 729, 566, 571, 992, 990, 752, 612, 146, 801, 979, 631, 5, 245, 155, 663, 585, 976, 896, 9, 529, 211, 69, 438, 61, 38, 798, 960, 851, 355, 558, 244, 242, 513, 107, 638, 366, 490, 604, 515, 642, 854, 200, 498, 685, 300, 538, 681, 308, 650, 119, 701, 137, 52, 670, 607, 791, 663, 863, 414, 615, 330, 599, 43, 622, 255, 151, 279, 82, 470, 360, 823, 72, 37, 55, 905, 412, 219, 96, 493, 358, 217, 558, 644, 153, 940, 192, 23, 853, 349, 368, 970, 210, 455, 919, 523, 965, 483, 486, 607, 412, 292, 884, 999, 947, 334, 311, 505, 612, 15, 478, 326, 605, 930, 398, 425, 543, 752, 387, 811, 583, 0, 0, 0, 0, 0, 518, 176, 377, 931, 647, 317, 307, 716, 574, 757, 650, 0, 1, 0, 0]
private theorem kernel6List_len : kernel6List.length = 141 := by decide +kernel
def kernel6 : Fin 141 → ZMod 1009 := fun i => (kernel6List.getD i.val 0 : ZMod 1009)
private def checkKerAt_6 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 4 rs.j))
    (tagModNat 22 rs.i) (tagModNat 4 rs.j) rs colsList kernel6List % 1009) 0
private theorem ker6_c0 : ((List.range 20).all fun off => checkKerAt_6 (0 + off)) = true :=
  kernelBlock0 6 (by decide)
private theorem ker6_c1 : ((List.range 20).all fun off => checkKerAt_6 (20 + off)) = true :=
  kernelBlock1 6 (by decide)
private theorem ker6_c2 : ((List.range 20).all fun off => checkKerAt_6 (40 + off)) = true :=
  kernelBlock2 6 (by decide)
private theorem ker6_c3 : ((List.range 20).all fun off => checkKerAt_6 (60 + off)) = true :=
  kernelBlock3 6 (by decide)
private theorem ker6_c4 : ((List.range 20).all fun off => checkKerAt_6 (80 + off)) = true :=
  kernelBlock4 6 (by decide)
private theorem ker6_c5 : ((List.range 20).all fun off => checkKerAt_6 (100 + off)) = true :=
  kernelBlock5 6 (by decide)
private theorem ker6_c6 : ((List.range 12).all fun off => checkKerAt_6 (120 + off)) = true :=
  kernelBlock6 6 (by decide)
theorem kernel6_ok : reduceMat 1009 rowMatrix *ᵥ kernel6 = 0 := by
  apply kernel_of_checkKernelSpec 22 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel6List kernel6List_len
  intro i
  have hok : checkKerAt_6 i.val = true := by
    by_cases h_0_6 : i.val < 80
    ·
      by_cases h_0_3 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker6_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker6_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        by_cases h_2_3 : i.val < 60
        ·
          have h := List.all_eq_true.mp ker6_c2 (i.val - 40) (List.mem_range.mpr (by omega))
          rw [show 40 + (i.val - 40) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker6_c3 (i.val - 60) (List.mem_range.mpr (by omega))
          rw [show 60 + (i.val - 60) = i.val by omega] at h
          exact h
    ·
      by_cases h_4_6 : i.val < 120
      ·
        by_cases h_4_5 : i.val < 100
        ·
          have h := List.all_eq_true.mp ker6_c4 (i.val - 80) (List.mem_range.mpr (by omega))
          rw [show 80 + (i.val - 80) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker6_c5 (i.val - 100) (List.mem_range.mpr (by omega))
          rw [show 100 + (i.val - 100) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker6_c6 (i.val - 120) (List.mem_range.mpr (by omega))
        rw [show 120 + (i.val - 120) = i.val by omega] at h
        exact h
  unfold checkKerAt_6 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.kernel6_ok
