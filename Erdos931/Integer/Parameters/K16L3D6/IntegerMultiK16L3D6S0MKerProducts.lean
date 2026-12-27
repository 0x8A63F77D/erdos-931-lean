module
public import Erdos931.Integer.Parameters.K16L3D6.IntegerMultiK16L3D6S0MBase
public import Erdos931.Integer.IntegerMultiProducts

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK16L3D6.Sys0_M
open GeneralFirstOrder IntegerMultiChecks IntegerPackedChecks
noncomputable section

def packedKernels : List (List Nat) := [
  [169, 372, 265, 86, 214, 259, 625, 391, 811, 775, 733, 328, 330, 557, 262, 855, 931, 497, 366, 734, 309, 699, 731, 69, 907, 230, 326, 190, 1006, 772, 470, 429, 482, 443, 801, 811, 541, 786, 896, 182, 306, 307, 635, 938, 67, 581, 407, 306, 751, 206, 429, 580, 780, 962, 941, 578, 646, 867, 29, 371, 524, 481, 696, 379, 573, 491, 986, 650, 309, 377, 250, 296, 1008, 616, 194, 683, 330, 797, 184, 899, 672, 880, 67, 516, 152, 674, 917, 450, 284, 605, 334, 720, 471, 632, 805, 268, 854, 627, 478, 863, 14, 668, 525, 881, 0, 208, 694, 914, 24, 348, 73, 262, 395, 657, 211, 809, 482, 913, 640, 110, 340, 952, 256, 835, 238, 755, 532, 515, 464, 15, 330, 979, 359, 422, 323, 945, 487, 704, 106, 296, 827, 260, 545, 815, 126, 688, 765, 825, 909, 887, 11, 83, 1, 0],
  [544, 662, 580, 410, 842, 763, 689, 439, 974, 471, 958, 128, 866, 36, 545, 12, 867, 630, 811, 659, 499, 977, 777, 266, 144, 8, 448, 534, 470, 718, 347, 265, 838, 514, 831, 778, 886, 450, 559, 688, 723, 118, 58, 873, 970, 705, 988, 214, 333, 749, 689, 453, 205, 717, 802, 881, 697, 43, 877, 722, 894, 518, 460, 570, 909, 405, 453, 47, 895, 972, 639, 274, 877, 198, 143, 487, 284, 248, 807, 202, 310, 154, 960, 108, 557, 925, 467, 757, 836, 620, 906, 807, 510, 828, 409, 471, 708, 409, 68, 270, 341, 1006, 506, 99, 738, 307, 877, 680, 61, 587, 517, 427, 889, 337, 325, 430, 27, 386, 216, 110, 830, 680, 898, 704, 136, 970, 236, 199, 760, 11, 593, 195, 446, 748, 895, 500, 390, 513, 895, 914, 848, 554, 332, 851, 221, 952, 492, 373, 302, 670, 947, 230, 0, 1]
]
private def packedValues : List Nat := [584115552425, 710817087860, 622770258185, 440234147926, 904090616022, 819265011971, 739808117361, 471372661127, 1045824537387, 505732399879, 1028644668125, 137438953800, 929860419914, 38654706221, 585189294342, 12884902743, 930934162339, 676457349617, 870804619630, 707595862750, 535797170485, 1049045762747, 834297397979, 285615325253, 154618823563, 8589934822, 481036337478, 573378134206, 504658658286, 770946630404, 372588413398, 284541583789, 899795648994, 551903297979, 892279456545, 835371139883, 951335256605, 483183821586, 600221680512, 738734375094, 776315339058, 126701535539, 62277026427, 937376613290, 1041529569347, 756987986501, 1060856922519, 229780750642, 357556028143, 804232626382, 739808117165, 486405046852, 220117074700, 769872888770, 861140943789, 945966547522, 748398051974, 46170899299, 941671579677, 775241597299, 959925191180, 556198265313, 493921239736, 612032840059, 976031318589, 434865439211, 486405047258, 50465866378, 960998932789, 1043677053305, 686121025786, 294205260072, 941671580656, 212600881768, 153545081026, 522912268971, 304942678346, 266287973149, 866509652152, 216895849347, 332859966112, 165356241776, 1030792151107, 115964117508, 598074196120, 993211187874, 501437432725, 812822561218, 897648165148, 665719931485, 972810092878, 866509652688, 547608330711, 889058230904, 439160406821, 505732399372, 760209212246, 439160406643, 73014444510, 289910293343, 366145961998, 1080184275612, 543313363469, 106300441457, 792421466112, 329638740176, 941671580342, 730144441234, 65498251288, 630286451036, 555124523081, 458487759110, 954556481931, 361850995345, 348966093011, 461708985129, 28991029730, 414464344977, 231928234624, 118111600750, 891205714260, 730144441272, 964220158208, 755914244931, 146028888302, 1041529570035, 253403070996, 213674623491, 816043786704, 11811160079, 636728901962, 209379656659, 478888853863, 803158884774, 960998932803, 536870912945, 418759311847, 550829556416, 960998932586, 981400027432, 910533067579, 594852970756, 356482286113, 913754293039, 237296943230, 1022202217136, 528280978173, 400505701177, 324270031757, 719407022967, 1016833507339, 246960619603, 1, 1073741824]

private theorem packedValues_ok : encode 154 packedKernels = packedValues := by decide +kernel
private theorem packedVectors_ok :
    (packedKernels.all fun z => Nat.beq z.length 154 && z.all (fun x => decide (x < 1009))) = true := by decide +kernel
private theorem packedColumnsBound :
    (colsList.all fun m => decide (m.u < 65536 ∧ m.v < 65536)) = true := by decide +kernel

theorem kernelBlock0 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 16 3 colsList packedKernels[j] (repSpecsList.getD (0 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 16 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (0 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 154 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock1 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 16 3 colsList packedKernels[j] (repSpecsList.getD (15 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 16 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (15 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 154 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock2 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 16 3 colsList packedKernels[j] (repSpecsList.getD (30 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 16 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (30 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 154 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock3 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 16 3 colsList packedKernels[j] (repSpecsList.getD (45 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 16 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (45 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 154 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock4 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 16 3 colsList packedKernels[j] (repSpecsList.getD (60 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 16 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (60 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 154 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock5 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 16 3 colsList packedKernels[j] (repSpecsList.getD (75 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 16 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (75 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 154 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock6 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 16 3 colsList packedKernels[j] (repSpecsList.getD (90 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 16 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (90 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 154 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock7 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 16 3 colsList packedKernels[j] (repSpecsList.getD (105 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 16 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (105 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 154 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock8 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 16 3 colsList packedKernels[j] (repSpecsList.getD (120 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 16 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (120 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 154 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock9 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 15).all fun off => IntegerMultiProducts.rowOK 16 3 colsList packedKernels[j] (repSpecsList.getD (135 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 16 3 colsList packedValues packedKernels (List.range 15)
    (fun off => (repSpecsList.getD (135 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 154 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

theorem kernelBlock10 (j : Nat) (hj : j < packedKernels.length) :
    ((List.range 2).all fun off => IntegerMultiProducts.rowOK 16 3 colsList packedKernels[j] (repSpecsList.getD (150 + off) ⟨0,0,0,0,0,0,0⟩)) = true :=
  IntegerMultiProducts.block 16 3 colsList packedValues packedKernels (List.range 2)
    (fun off => (repSpecsList.getD (150 + off) ⟨0,0,0,0,0,0,0⟩)) (by decide) (by decide : 154 ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj

end
end Conjectures.Erdos.P931.IntegerMultiK16L3D6.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK16L3D6.Sys0_M.kernelBlock0
