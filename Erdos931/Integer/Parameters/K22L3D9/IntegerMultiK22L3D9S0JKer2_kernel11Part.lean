module
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JKerProducts
public import Erdos931.Integer.Parameters.K22L3D9.IntegerMultiK22L3D9S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel11List : List Nat := [917, 407, 660, 743, 751, 752, 912, 374, 843, 436, 560, 541, 207, 737, 508, 955, 603, 941, 783, 822, 328, 504, 249, 953, 90, 292, 753, 745, 911, 959, 10, 479, 576, 247, 145, 10, 345, 643, 799, 121, 466, 728, 520, 413, 694, 944, 901, 25, 802, 552, 361, 211, 493, 878, 306, 171, 695, 850, 803, 338, 643, 197, 407, 571, 710, 926, 181, 313, 407, 927, 130, 409, 241, 954, 894, 58, 692, 935, 413, 322, 355, 615, 626, 633, 647, 968, 435, 298, 386, 244, 497, 197, 107, 528, 502, 259, 136, 339, 178, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
private theorem kernel11List_len : kernel11List.length = 114 := by decide +kernel
def kernel11 : Fin 114 → ZMod 1009 := fun i => (kernel11List.getD i.val 0 : ZMod 1009)
private def checkKerAt_11 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 22 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 22 rs.i) (tagModNat 3 rs.j) rs colsList kernel11List % 1009) 0
private theorem ker11_c0 : ((List.range 20).all fun off => checkKerAt_11 (0 + off)) = true :=
  kernelBlock0 11 (by decide)
private theorem ker11_c1 : ((List.range 20).all fun off => checkKerAt_11 (20 + off)) = true :=
  kernelBlock1 11 (by decide)
private theorem ker11_c2 : ((List.range 20).all fun off => checkKerAt_11 (40 + off)) = true :=
  kernelBlock2 11 (by decide)
private theorem ker11_c3 : ((List.range 20).all fun off => checkKerAt_11 (60 + off)) = true :=
  kernelBlock3 11 (by decide)
private theorem ker11_c4 : ((List.range 19).all fun off => checkKerAt_11 (80 + off)) = true :=
  kernelBlock4 11 (by decide)
theorem kernel11_ok : reduceMat 1009 rowMatrix *ᵥ kernel11 = 0 := by
  apply kernel_of_checkKernelSpec 22 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel11List kernel11List_len
  intro i
  have hok : checkKerAt_11 i.val = true := by
    by_cases h_0_4 : i.val < 60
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
      by_cases h_3_4 : i.val < 80
      ·
        have h := List.all_eq_true.mp ker11_c3 (i.val - 60) (List.mem_range.mpr (by omega))
        rw [show 60 + (i.val - 60) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp ker11_c4 (i.val - 80) (List.mem_range.mpr (by omega))
        rw [show 80 + (i.val - 80) = i.val by omega] at h
        exact h
  unfold checkKerAt_11 at hok
  exact Nat.beq_eq.mp hok

end
end Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L3D9.Sys0_J.kernel11_ok
