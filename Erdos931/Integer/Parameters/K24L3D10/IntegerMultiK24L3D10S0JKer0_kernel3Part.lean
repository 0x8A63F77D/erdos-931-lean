module
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JKerProducts
public import Erdos931.Integer.Parameters.K24L3D10.IntegerMultiK24L3D10S0JBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J
open Matrix GeneralFirstOrder IntegerCommonProjective IntegerKernelLift IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

def kernel3List : List Nat := [727, 635, 698, 162, 169, 613, 476, 914, 859, 144, 518, 503, 626, 668, 420, 334, 932, 657, 417, 448, 885, 250, 159, 345, 662, 508, 587, 243, 6, 977, 757, 212, 308, 402, 254, 775, 725, 409, 545, 965, 77, 799, 118, 277, 557, 447, 61, 441, 596, 895, 840, 551, 316, 47, 202, 947, 1008, 40, 228, 591, 410, 654, 486, 52, 609, 509, 332, 401, 842, 369, 361, 164, 650, 694, 941, 989, 588, 789, 238, 55, 187, 206, 565, 694, 731, 68, 30, 859, 597, 387, 259, 891, 536, 28, 504, 271, 588, 177, 386, 73, 349, 484, 813, 877, 736, 974, 809, 987, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem kernel3List_len : kernel3List.length = 120 := by decide +kernel
def kernel3 : Fin 120 → ZMod 1009 := fun i => (kernel3List.getD i.val 0 : ZMod 1009)
private def checkKerAt_3 (i : Nat) : Bool :=
  let rs := repSpecsList.getD i ⟨0,0,0,0,0,0,0⟩
  Nat.beq (dotSpecRow (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 3 rs.j))
    (tagModNat 24 rs.i) (tagModNat 3 rs.j) rs colsList kernel3List % 1009) 0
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
private theorem ker3_c5 : ((List.range 8).all fun off => checkKerAt_3 (100 + off)) = true :=
  kernelBlock5 3 (by decide)
theorem kernel3_ok : reduceMat 1009 rowMatrix *ᵥ kernel3 = 0 := by
  apply kernel_of_checkKernelSpec 24 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel3List kernel3List_len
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
end Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J

#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D10.Sys0_J.kernel3_ok
