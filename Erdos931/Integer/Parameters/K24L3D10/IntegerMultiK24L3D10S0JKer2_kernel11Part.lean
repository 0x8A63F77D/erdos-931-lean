module
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JKerProducts
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel11List : List Nat := [108, 304, 841, 113, 404, 214, 167, 542, 998, 585, 85, 861, 497, 439, 185, 2, 110, 932, 370, 691, 973, 272, 790, 490, 567, 641, 501, 669, 403, 839, 420, 417, 44, 700, 775, 984, 650, 87, 491, 113, 813, 584, 867, 286, 770, 326, 62, 829, 756, 741, 690, 200, 464, 338, 381, 549, 420, 444, 956, 22, 444, 713, 330, 350, 141, 130, 1004, 1002, 481, 443, 545, 206, 429, 200, 784, 835, 376, 162, 0, 442, 604, 818, 284, 426, 421, 875, 658, 637, 197, 109, 475, 857, 148, 467, 343, 911, 914, 188, 890, 418, 415, 581, 807, 396, 826, 924, 501, 963, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private theorem kernel11List_len : kernel11List.length = 120 := by decide +kernel
def kernel11 : Fin 120 → ZMod 1009 := fun i => (kernel11List.getD i.val 0 : ZMod 1009)
private def checkKerAt_11 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 24 rs.i) (tagModNat 3 rs.j) rs colsList kernel11List % 1009) 0
private theorem ker11_c0 : ((List.range 20).all fun off => checkKerAt_11 (0 + off)) = true :=
  kernelBlock0 11 (by decide)
private theorem ker11_c1 : ((List.range 20).all fun off => checkKerAt_11 (20 + off)) = true :=
  kernelBlock1 11 (by decide)
private theorem ker11_c2 : ((List.range 20).all fun off => checkKerAt_11 (40 + off)) = true :=
  kernelBlock2 11 (by decide)
private theorem ker11_c3 : ((List.range 20).all fun off => checkKerAt_11 (60 + off)) = true :=
  kernelBlock3 11 (by decide)
private theorem ker11_c4 : ((List.range 20).all fun off => checkKerAt_11 (80 + off)) = true :=
  kernelBlock4 11 (by decide)
private theorem ker11_c5 : ((List.range 8).all fun off => checkKerAt_11 (100 + off)) = true :=
  kernelBlock5 11 (by decide)
theorem kernel11_ok : reduceMat 1009 rowMatrix *ᵥ kernel11 = 0 := by
  apply kernel_of_checkKernelSpec 24 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel11List kernel11List_len
  intro i
  have hok : checkKerAt_11 i.val = true := by
    by_cases h_0_5 : i.val < 60
    ·
      by_cases h_0_2 : i.val < 40
      ·
        by_cases h_0_1 : i.val < 20
        ·
          have h := List.all_eq_true.mp ker11_c0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker11_c1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker11_c2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
    ·
      by_cases h_3_5 : i.val < 100
      ·
        by_cases h_3_4 : i.val < 80
        ·
          have h := List.all_eq_true.mp ker11_c3 (i.val - 60) (List.mem_range.mpr (by omega))
          rw [show 60 + (i.val - 60) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp ker11_c4 (i.val - 80) (List.mem_range.mpr (by omega))
          rw [show 80 + (i.val - 80) = i.val by omega] at h
          exact h
      ·
        have h := List.all_eq_true.mp ker11_c5 (i.val - 100) (List.mem_range.mpr (by omega))
        rw [show 100 + (i.val - 100) = i.val by omega] at h
        exact h
  unfold checkKerAt_11 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J.kernel11_ok
