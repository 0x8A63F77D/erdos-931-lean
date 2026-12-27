module
public import Erdos931.Integer.Parameters.K24L3D9.IntegerMultiK24L3D9S1PBase
public import Erdos931.Integer.IntegerMultiProducts

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys1_P
open GeneralFirstOrder IntegerMultiChecks IntegerPackedChecks
noncomputable section

def packedKernels : List (List Nat) := [
  [604, 613, 815, 850, 903, 891, 33, 588, 278, 250, 953, 245, 318, 229, 746, 159, 10, 212, 744, 540, 179, 403, 259, 984, 497, 628, 781, 392, 1, 86, 933, 690, 899, 637, 496, 833, 213, 632, 462, 150, 954, 522, 514, 192, 272, 863, 130, 127, 395, 295, 38, 327, 929, 322, 637, 147, 46, 957, 154, 502, 882, 156, 99, 545, 289, 667, 650, 332, 583, 300, 391, 661, 505, 391, 866, 681, 483, 888, 996, 664, 396, 796, 565, 3, 680, 834, 730, 334, 97, 630, 469, 301, 867, 143, 361, 150, 807, 98, 765, 918, 331, 872, 754, 934, 610, 365, 112, 29, 713, 790, 982, 991, 72, 262, 585, 165, 692, 358, 74, 489, 856, 21, 471, 919, 137, 531, 793, 199, 941, 958, 843, 203, 304, 726, 462, 21, 463, 211, 292, 610, 730, 613, 17, 46, 261, 618, 180, 745, 43, 872, 677, 723, 38, 524, 661, 998, 447, 4, 889, 401, 132, 778, 837, 139, 167, 0, 830, 254, 177, 239, 281, 728, 714, 54, 699, 672, 98, 463, 707, 889, 720, 236, 36, 559, 783, 471, 760, 268, 489, 529, 148, 438, 403, 787, 434, 785, 121, 639, 690, 460, 277, 361, 599, 217, 660, 649, 671, 16, 670, 223, 334, 551, 747, 203, 546, 143, 137, 505, 890, 305, 134, 272, 606, 89, 616, 435, 148, 676, 1]
]
private def packedValues : List Nat := [604, 613, 815, 850, 903, 891, 33, 588, 278, 250, 953, 245, 318, 229, 746, 159, 10, 212, 744, 540, 179, 403, 259, 984, 497, 628, 781, 392, 1, 86, 933, 690, 899, 637, 496, 833, 213, 632, 462, 150, 954, 522, 514, 192, 272, 863, 130, 127, 395, 295, 38, 327, 929, 322, 637, 147, 46, 957, 154, 502, 882, 156, 99, 545, 289, 667, 650, 332, 583, 300, 391, 661, 505, 391, 866, 681, 483, 888, 996, 664, 396, 796, 565, 3, 680, 834, 730, 334, 97, 630, 469, 301, 867, 143, 361, 150, 807, 98, 765, 918, 331, 872, 754, 934, 610, 365, 112, 29, 713, 790, 982, 991, 72, 262, 585, 165, 692, 358, 74, 489, 856, 21, 471, 919, 137, 531, 793, 199, 941, 958, 843, 203, 304, 726, 462, 21, 463, 211, 292, 610, 730, 613, 17, 46, 261, 618, 180, 745, 43, 872, 677, 723, 38, 524, 661, 998, 447, 4, 889, 401, 132, 778, 837, 139, 167, 0, 830, 254, 177, 239, 281, 728, 714, 54, 699, 672, 98, 463, 707, 889, 720, 236, 36, 559, 783, 471, 760, 268, 489, 529, 148, 438, 403, 787, 434, 785, 121, 639, 690, 460, 277, 361, 599, 217, 660, 649, 671, 16, 670, 223, 334, 551, 747, 203, 546, 143, 137, 505, 890, 305, 134, 272, 606, 89, 616, 435, 148, 676, 1]

private theorem packedValues_ok : encode 229 packedKernels = packedValues := by decide +kernel
private theorem packedVectors_ok :
    (packedKernels.all fun z => Nat.beq z.length 229 && z.all (fun x => decide (x < 1009))) = true := by decide +kernel
private theorem packedColumnsBound :
    (colsList.all fun m => decide (m.u < 65536 ∧ m.v < 65536)) = true := by decide +kernel

theorem kernelBlock0 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 24 3 colsList packedKernels[j] (repSpecsList.getD (0 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 24 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (0 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 229 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock1 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 24 3 colsList packedKernels[j] (repSpecsList.getD (15 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 24 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (15 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 229 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock2 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 24 3 colsList packedKernels[j] (repSpecsList.getD (30 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 24 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (30 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 229 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock3 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 24 3 colsList packedKernels[j] (repSpecsList.getD (45 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 24 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (45 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 229 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock4 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 24 3 colsList packedKernels[j] (repSpecsList.getD (60 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 24 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (60 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 229 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock5 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 24 3 colsList packedKernels[j] (repSpecsList.getD (75 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 24 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (75 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 229 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock6 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 24 3 colsList packedKernels[j] (repSpecsList.getD (90 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 24 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (90 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 229 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock7 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 24 3 colsList packedKernels[j] (repSpecsList.getD (105 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 24 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (105 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 229 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock8 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 24 3 colsList packedKernels[j] (repSpecsList.getD (120 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 24 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (120 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 229 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock9 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 24 3 colsList packedKernels[j] (repSpecsList.getD (135 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 24 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (135 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 229 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock10 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 24 3 colsList packedKernels[j] (repSpecsList.getD (150 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 24 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (150 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 229 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock11 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 24 3 colsList packedKernels[j] (repSpecsList.getD (165 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 24 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (165 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 229 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock12 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 24 3 colsList packedKernels[j] (repSpecsList.getD (180 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 24 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (180 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 229 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock13 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 24 3 colsList packedKernels[j] (repSpecsList.getD (195 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 24 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (195 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 229 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock14 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 24 3 colsList packedKernels[j] (repSpecsList.getD (210 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 24 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (210 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 229 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock15 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 3).all fun off => IntegerMultiProducts.rowOK 24 3 colsList packedKernels[j] (repSpecsList.getD (225 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 24 3 colsList packedValues packedKernels (List.range 3)
    (fun off => (repSpecsList.getD (225 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 229 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

end
end Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys1_P

#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys1_P.kernelBlock0
