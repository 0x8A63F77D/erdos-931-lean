module
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7S0MBase
public import Erdos931.Integer.IntegerMultiProducts

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M
open GeneralFirstOrder IntegerMultiChecks IntegerPackedChecks
noncomputable section

def packedKernels : List (List Nat) := [
  [274, 333, 17, 230, 799, 481, 434, 299, 639, 129, 273, 574, 91, 286, 499, 994, 674, 794, 874, 816, 840, 178, 744, 317, 994, 550, 366, 534, 519, 453, 554, 386, 880, 8, 683, 507, 924, 903, 732, 196, 405, 327, 924, 216, 289, 499, 976, 388, 48, 206, 614, 866, 954, 711, 358, 448, 377, 532, 850, 198, 922, 285, 764, 16, 879, 672, 844, 576, 246, 234, 728, 515, 885, 909, 686, 703, 770, 900, 465, 584, 115, 978, 905, 912, 705, 869, 196, 24, 948, 2, 565, 605, 469, 63, 175, 468, 150, 746, 96, 759, 739, 714, 95, 630, 693, 469, 155, 432, 937, 60, 899, 96, 207, 177, 170, 645, 806, 162, 490, 493, 11, 68, 889, 304, 120, 287, 564, 370, 758, 23, 257, 338, 760, 219, 852, 418, 893, 810, 133, 527, 260, 620, 905, 320, 965, 938, 554, 136, 318, 524, 562, 821, 984, 494, 787, 468, 73, 550, 605, 85, 800, 526, 147, 265, 616, 767, 446, 808, 440, 51, 492, 1]
]
private def packedValues : List Nat := [274, 333, 17, 230, 799, 481, 434, 299, 639, 129, 273, 574, 91, 286, 499, 994, 674, 794, 874, 816, 840, 178, 744, 317, 994, 550, 366, 534, 519, 453, 554, 386, 880, 8, 683, 507, 924, 903, 732, 196, 405, 327, 924, 216, 289, 499, 976, 388, 48, 206, 614, 866, 954, 711, 358, 448, 377, 532, 850, 198, 922, 285, 764, 16, 879, 672, 844, 576, 246, 234, 728, 515, 885, 909, 686, 703, 770, 900, 465, 584, 115, 978, 905, 912, 705, 869, 196, 24, 948, 2, 565, 605, 469, 63, 175, 468, 150, 746, 96, 759, 739, 714, 95, 630, 693, 469, 155, 432, 937, 60, 899, 96, 207, 177, 170, 645, 806, 162, 490, 493, 11, 68, 889, 304, 120, 287, 564, 370, 758, 23, 257, 338, 760, 219, 852, 418, 893, 810, 133, 527, 260, 620, 905, 320, 965, 938, 554, 136, 318, 524, 562, 821, 984, 494, 787, 468, 73, 550, 605, 85, 800, 526, 147, 265, 616, 767, 446, 808, 440, 51, 492, 1]

private theorem packedValues_ok : encode 172 packedKernels = packedValues := by decide +kernel
private theorem packedVectors_ok :
    (packedKernels.all fun z => Nat.beq z.length 172 && z.all (fun x => decide (x < 1009))) = true := by decide +kernel
private theorem packedColumnsBound :
    (colsList.all fun m => decide (m.u < 65536 ∧ m.v < 65536)) = true := by decide +kernel

theorem kernelBlock0 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 18 3 colsList packedKernels[j] (repSpecsList.getD (0 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 18 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (0 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 172 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock1 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 18 3 colsList packedKernels[j] (repSpecsList.getD (15 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 18 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (15 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 172 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock2 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 18 3 colsList packedKernels[j] (repSpecsList.getD (30 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 18 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (30 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 172 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock3 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 18 3 colsList packedKernels[j] (repSpecsList.getD (45 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 18 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (45 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 172 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock4 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 18 3 colsList packedKernels[j] (repSpecsList.getD (60 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 18 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (60 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 172 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock5 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 18 3 colsList packedKernels[j] (repSpecsList.getD (75 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 18 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (75 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 172 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock6 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 18 3 colsList packedKernels[j] (repSpecsList.getD (90 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 18 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (90 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 172 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock7 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 18 3 colsList packedKernels[j] (repSpecsList.getD (105 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 18 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (105 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 172 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock8 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 18 3 colsList packedKernels[j] (repSpecsList.getD (120 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 18 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (120 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 172 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock9 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 18 3 colsList packedKernels[j] (repSpecsList.getD (135 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 18 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (135 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 172 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock10 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 18 3 colsList packedKernels[j] (repSpecsList.getD (150 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 18 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (150 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 172 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock11 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 6).all fun off => IntegerMultiProducts.rowOK 18 3 colsList packedKernels[j] (repSpecsList.getD (165 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 18 3 colsList packedValues packedKernels (List.range 6)
    (fun off => (repSpecsList.getD (165 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 172 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

end
end Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M.kernelBlock0
