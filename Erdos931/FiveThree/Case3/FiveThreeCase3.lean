module
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check0
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check1
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check2
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check3
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check4
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check5
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check6
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check7
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check8
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check9
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check10
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check11
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check12
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check13
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check14
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check15
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check16
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check17
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check18
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check19
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check20
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check21
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check22
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check23
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check24
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check25
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check26
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check27
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check28
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check29
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check30
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check31
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check32
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check33
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check34
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check35
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check36
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check37
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check38
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check39
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check40
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check41
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check42
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check43
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check44
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check45
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check46
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check47
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check48
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check49
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check50
public import Erdos931.FiveThree.Case3.FiveThreeCase3Check51

@[expose] public section

/-!
# Verified Case 3 (`(3/2, 5/3)`) of Proposition 5.1 for Erdős #931 (5+3)

Assembles 52 adaptive kernel-checked mod-1009 inverse chunks
(1649×1649, `B=32`-bit limbs) with `FiveThreeGenBridge`,
`FiveThreeFirstOrder`, and `FiveThreeWeights`. Zero `sorry`, zero
`native_decide`, zero extra axioms.
-/

namespace Conjectures.Erdos.P931
open Polynomial

private def case3MTree_1_3 : List (List ℕ) := case3MRows_1 ++ case3MRows_2
private theorem case3MTree_1_3_len : case3MTree_1_3.length = 90 := by simp only [case3MTree_1_3, List.length_append, case3MRows_1_len, case3MRows_2_len]
private def case3MTree_0_3 : List (List ℕ) := case3MRows_0 ++ case3MTree_1_3
private theorem case3MTree_0_3_len : case3MTree_0_3.length = 135 := by simp only [case3MTree_0_3, List.length_append, case3MRows_0_len, case3MTree_1_3_len]
private def case3MTree_4_6 : List (List ℕ) := case3MRows_4 ++ case3MRows_5
private theorem case3MTree_4_6_len : case3MTree_4_6.length = 90 := by simp only [case3MTree_4_6, List.length_append, case3MRows_4_len, case3MRows_5_len]
private def case3MTree_3_6 : List (List ℕ) := case3MRows_3 ++ case3MTree_4_6
private theorem case3MTree_3_6_len : case3MTree_3_6.length = 135 := by simp only [case3MTree_3_6, List.length_append, case3MRows_3_len, case3MTree_4_6_len]
private def case3MTree_0_6 : List (List ℕ) := case3MTree_0_3 ++ case3MTree_3_6
private theorem case3MTree_0_6_len : case3MTree_0_6.length = 270 := by simp only [case3MTree_0_6, List.length_append, case3MTree_0_3_len, case3MTree_3_6_len]
private def case3MTree_7_9 : List (List ℕ) := case3MRows_7 ++ case3MRows_8
private theorem case3MTree_7_9_len : case3MTree_7_9.length = 62 := by simp only [case3MTree_7_9, List.length_append, case3MRows_7_len, case3MRows_8_len]
private def case3MTree_6_9 : List (List ℕ) := case3MRows_6 ++ case3MTree_7_9
private theorem case3MTree_6_9_len : case3MTree_6_9.length = 107 := by simp only [case3MTree_6_9, List.length_append, case3MRows_6_len, case3MTree_7_9_len]
private def case3MTree_9_11 : List (List ℕ) := case3MRows_9 ++ case3MRows_10
private theorem case3MTree_9_11_len : case3MTree_9_11.length = 42 := by simp only [case3MTree_9_11, List.length_append, case3MRows_9_len, case3MRows_10_len]
private def case3MTree_11_13 : List (List ℕ) := case3MRows_11 ++ case3MRows_12
private theorem case3MTree_11_13_len : case3MTree_11_13.length = 90 := by simp only [case3MTree_11_13, List.length_append, case3MRows_11_len, case3MRows_12_len]
private def case3MTree_9_13 : List (List ℕ) := case3MTree_9_11 ++ case3MTree_11_13
private theorem case3MTree_9_13_len : case3MTree_9_13.length = 132 := by simp only [case3MTree_9_13, List.length_append, case3MTree_9_11_len, case3MTree_11_13_len]
private def case3MTree_6_13 : List (List ℕ) := case3MTree_6_9 ++ case3MTree_9_13
private theorem case3MTree_6_13_len : case3MTree_6_13.length = 239 := by simp only [case3MTree_6_13, List.length_append, case3MTree_6_9_len, case3MTree_9_13_len]
private def case3MTree_0_13 : List (List ℕ) := case3MTree_0_6 ++ case3MTree_6_13
private theorem case3MTree_0_13_len : case3MTree_0_13.length = 509 := by simp only [case3MTree_0_13, List.length_append, case3MTree_0_6_len, case3MTree_6_13_len]
private def case3MTree_14_16 : List (List ℕ) := case3MRows_14 ++ case3MRows_15
private theorem case3MTree_14_16_len : case3MTree_14_16.length = 40 := by simp only [case3MTree_14_16, List.length_append, case3MRows_14_len, case3MRows_15_len]
private def case3MTree_13_16 : List (List ℕ) := case3MRows_13 ++ case3MTree_14_16
private theorem case3MTree_13_16_len : case3MTree_13_16.length = 65 := by simp only [case3MTree_13_16, List.length_append, case3MRows_13_len, case3MTree_14_16_len]
private def case3MTree_17_19 : List (List ℕ) := case3MRows_17 ++ case3MRows_18
private theorem case3MTree_17_19_len : case3MTree_17_19.length = 60 := by simp only [case3MTree_17_19, List.length_append, case3MRows_17_len, case3MRows_18_len]
private def case3MTree_16_19 : List (List ℕ) := case3MRows_16 ++ case3MTree_17_19
private theorem case3MTree_16_19_len : case3MTree_16_19.length = 105 := by simp only [case3MTree_16_19, List.length_append, case3MRows_16_len, case3MTree_17_19_len]
private def case3MTree_13_19 : List (List ℕ) := case3MTree_13_16 ++ case3MTree_16_19
private theorem case3MTree_13_19_len : case3MTree_13_19.length = 170 := by simp only [case3MTree_13_19, List.length_append, case3MTree_13_16_len, case3MTree_16_19_len]
private def case3MTree_20_22 : List (List ℕ) := case3MRows_20 ++ case3MRows_21
private theorem case3MTree_20_22_len : case3MTree_20_22.length = 61 := by simp only [case3MTree_20_22, List.length_append, case3MRows_20_len, case3MRows_21_len]
private def case3MTree_19_22 : List (List ℕ) := case3MRows_19 ++ case3MTree_20_22
private theorem case3MTree_19_22_len : case3MTree_19_22.length = 82 := by simp only [case3MTree_19_22, List.length_append, case3MRows_19_len, case3MTree_20_22_len]
private def case3MTree_22_24 : List (List ℕ) := case3MRows_22 ++ case3MRows_23
private theorem case3MTree_22_24_len : case3MTree_22_24.length = 56 := by simp only [case3MTree_22_24, List.length_append, case3MRows_22_len, case3MRows_23_len]
private def case3MTree_24_26 : List (List ℕ) := case3MRows_24 ++ case3MRows_25
private theorem case3MTree_24_26_len : case3MTree_24_26.length = 56 := by simp only [case3MTree_24_26, List.length_append, case3MRows_24_len, case3MRows_25_len]
private def case3MTree_22_26 : List (List ℕ) := case3MTree_22_24 ++ case3MTree_24_26
private theorem case3MTree_22_26_len : case3MTree_22_26.length = 112 := by simp only [case3MTree_22_26, List.length_append, case3MTree_22_24_len, case3MTree_24_26_len]
private def case3MTree_19_26 : List (List ℕ) := case3MTree_19_22 ++ case3MTree_22_26
private theorem case3MTree_19_26_len : case3MTree_19_26.length = 194 := by simp only [case3MTree_19_26, List.length_append, case3MTree_19_22_len, case3MTree_22_26_len]
private def case3MTree_13_26 : List (List ℕ) := case3MTree_13_19 ++ case3MTree_19_26
private theorem case3MTree_13_26_len : case3MTree_13_26.length = 364 := by simp only [case3MTree_13_26, List.length_append, case3MTree_13_19_len, case3MTree_19_26_len]
private def case3MTree_0_26 : List (List ℕ) := case3MTree_0_13 ++ case3MTree_13_26
private theorem case3MTree_0_26_len : case3MTree_0_26.length = 873 := by simp only [case3MTree_0_26, List.length_append, case3MTree_0_13_len, case3MTree_13_26_len]
private def case3MTree_27_29 : List (List ℕ) := case3MRows_27 ++ case3MRows_28
private theorem case3MTree_27_29_len : case3MTree_27_29.length = 76 := by simp only [case3MTree_27_29, List.length_append, case3MRows_27_len, case3MRows_28_len]
private def case3MTree_26_29 : List (List ℕ) := case3MRows_26 ++ case3MTree_27_29
private theorem case3MTree_26_29_len : case3MTree_26_29.length = 107 := by simp only [case3MTree_26_29, List.length_append, case3MRows_26_len, case3MTree_27_29_len]
private def case3MTree_30_32 : List (List ℕ) := case3MRows_30 ++ case3MRows_31
private theorem case3MTree_30_32_len : case3MTree_30_32.length = 47 := by simp only [case3MTree_30_32, List.length_append, case3MRows_30_len, case3MRows_31_len]
private def case3MTree_29_32 : List (List ℕ) := case3MRows_29 ++ case3MTree_30_32
private theorem case3MTree_29_32_len : case3MTree_29_32.length = 92 := by simp only [case3MTree_29_32, List.length_append, case3MRows_29_len, case3MTree_30_32_len]
private def case3MTree_26_32 : List (List ℕ) := case3MTree_26_29 ++ case3MTree_29_32
private theorem case3MTree_26_32_len : case3MTree_26_32.length = 199 := by simp only [case3MTree_26_32, List.length_append, case3MTree_26_29_len, case3MTree_29_32_len]
private def case3MTree_33_35 : List (List ℕ) := case3MRows_33 ++ case3MRows_34
private theorem case3MTree_33_35_len : case3MTree_33_35.length = 90 := by simp only [case3MTree_33_35, List.length_append, case3MRows_33_len, case3MRows_34_len]
private def case3MTree_32_35 : List (List ℕ) := case3MRows_32 ++ case3MTree_33_35
private theorem case3MTree_32_35_len : case3MTree_32_35.length = 111 := by simp only [case3MTree_32_35, List.length_append, case3MRows_32_len, case3MTree_33_35_len]
private def case3MTree_35_37 : List (List ℕ) := case3MRows_35 ++ case3MRows_36
private theorem case3MTree_35_37_len : case3MTree_35_37.length = 49 := by simp only [case3MTree_35_37, List.length_append, case3MRows_35_len, case3MRows_36_len]
private def case3MTree_37_39 : List (List ℕ) := case3MRows_37 ++ case3MRows_38
private theorem case3MTree_37_39_len : case3MTree_37_39.length = 64 := by simp only [case3MTree_37_39, List.length_append, case3MRows_37_len, case3MRows_38_len]
private def case3MTree_35_39 : List (List ℕ) := case3MTree_35_37 ++ case3MTree_37_39
private theorem case3MTree_35_39_len : case3MTree_35_39.length = 113 := by simp only [case3MTree_35_39, List.length_append, case3MTree_35_37_len, case3MTree_37_39_len]
private def case3MTree_32_39 : List (List ℕ) := case3MTree_32_35 ++ case3MTree_35_39
private theorem case3MTree_32_39_len : case3MTree_32_39.length = 224 := by simp only [case3MTree_32_39, List.length_append, case3MTree_32_35_len, case3MTree_35_39_len]
private def case3MTree_26_39 : List (List ℕ) := case3MTree_26_32 ++ case3MTree_32_39
private theorem case3MTree_26_39_len : case3MTree_26_39.length = 423 := by simp only [case3MTree_26_39, List.length_append, case3MTree_26_32_len, case3MTree_32_39_len]
private def case3MTree_40_42 : List (List ℕ) := case3MRows_40 ++ case3MRows_41
private theorem case3MTree_40_42_len : case3MTree_40_42.length = 44 := by simp only [case3MTree_40_42, List.length_append, case3MRows_40_len, case3MRows_41_len]
private def case3MTree_39_42 : List (List ℕ) := case3MRows_39 ++ case3MTree_40_42
private theorem case3MTree_39_42_len : case3MTree_39_42.length = 83 := by simp only [case3MTree_39_42, List.length_append, case3MRows_39_len, case3MTree_40_42_len]
private def case3MTree_43_45 : List (List ℕ) := case3MRows_43 ++ case3MRows_44
private theorem case3MTree_43_45_len : case3MTree_43_45.length = 46 := by simp only [case3MTree_43_45, List.length_append, case3MRows_43_len, case3MRows_44_len]
private def case3MTree_42_45 : List (List ℕ) := case3MRows_42 ++ case3MTree_43_45
private theorem case3MTree_42_45_len : case3MTree_42_45.length = 83 := by simp only [case3MTree_42_45, List.length_append, case3MRows_42_len, case3MTree_43_45_len]
private def case3MTree_39_45 : List (List ℕ) := case3MTree_39_42 ++ case3MTree_42_45
private theorem case3MTree_39_45_len : case3MTree_39_45.length = 166 := by simp only [case3MTree_39_45, List.length_append, case3MTree_39_42_len, case3MTree_42_45_len]
private def case3MTree_46_48 : List (List ℕ) := case3MRows_46 ++ case3MRows_47
private theorem case3MTree_46_48_len : case3MTree_46_48.length = 56 := by simp only [case3MTree_46_48, List.length_append, case3MRows_46_len, case3MRows_47_len]
private def case3MTree_45_48 : List (List ℕ) := case3MRows_45 ++ case3MTree_46_48
private theorem case3MTree_45_48_len : case3MTree_45_48.length = 90 := by simp only [case3MTree_45_48, List.length_append, case3MRows_45_len, case3MTree_46_48_len]
private def case3MTree_48_50 : List (List ℕ) := case3MRows_48 ++ case3MRows_49
private theorem case3MTree_48_50_len : case3MTree_48_50.length = 62 := by simp only [case3MTree_48_50, List.length_append, case3MRows_48_len, case3MRows_49_len]
private def case3MTree_50_52 : List (List ℕ) := case3MRows_50 ++ case3MRows_51
private theorem case3MTree_50_52_len : case3MTree_50_52.length = 35 := by simp only [case3MTree_50_52, List.length_append, case3MRows_50_len, case3MRows_51_len]
private def case3MTree_48_52 : List (List ℕ) := case3MTree_48_50 ++ case3MTree_50_52
private theorem case3MTree_48_52_len : case3MTree_48_52.length = 97 := by simp only [case3MTree_48_52, List.length_append, case3MTree_48_50_len, case3MTree_50_52_len]
private def case3MTree_45_52 : List (List ℕ) := case3MTree_45_48 ++ case3MTree_48_52
private theorem case3MTree_45_52_len : case3MTree_45_52.length = 187 := by simp only [case3MTree_45_52, List.length_append, case3MTree_45_48_len, case3MTree_48_52_len]
private def case3MTree_39_52 : List (List ℕ) := case3MTree_39_45 ++ case3MTree_45_52
private theorem case3MTree_39_52_len : case3MTree_39_52.length = 353 := by simp only [case3MTree_39_52, List.length_append, case3MTree_39_45_len, case3MTree_45_52_len]
private def case3MTree_26_52 : List (List ℕ) := case3MTree_26_39 ++ case3MTree_39_52
private theorem case3MTree_26_52_len : case3MTree_26_52.length = 776 := by simp only [case3MTree_26_52, List.length_append, case3MTree_26_39_len, case3MTree_39_52_len]
private def case3MTree_0_52 : List (List ℕ) := case3MTree_0_26 ++ case3MTree_26_52
private theorem case3MTree_0_52_len : case3MTree_0_52.length = 1649 := by simp only [case3MTree_0_52, List.length_append, case3MTree_0_26_len, case3MTree_26_52_len]

private abbrev case3MRows : List (List ℕ) := case3MTree_0_52
private theorem case3MRows_length : case3MRows.length = 1649 := case3MTree_0_52_len

private theorem case3MTree_1_3_nb (i : ℕ) (h1 : 45 ≤ i) (h2 : i < 135) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 90 then case3NBound_c1 i h1 h else case3NBound_c2 i (by omega) h2

private theorem case3MTree_1_3_mb (i : ℕ) (h1 : 45 ≤ i) (h2 : i < 135) :
    case3MTree_1_3.getD (i - 45) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_1_3
  by_cases h : i < 90
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_1_len]; omega)]; exact case3MRow_bind_c1 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_1_len]; omega), case3MRows_1_len, Nat.sub_sub]
    simpa [show 45 + (90 - 45) = 90 by omega] using case3MRow_bind_c2 i (by omega) h2

private theorem case3MTree_1_3_rk (i : ℕ) (h1 : 45 ≤ i) (h2 : i < 135) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_1_3.getD (i - 45) []) case3NPacked) = true := by
  unfold case3MTree_1_3
  by_cases h : i < 90
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_1_len]; omega)]; exact case3Row_ok_c1 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_1_len]; omega), case3MRows_1_len, Nat.sub_sub]
    simpa [show 45 + (90 - 45) = 90 by omega] using case3Row_ok_c2 i (by omega) h2

private theorem case3MTree_0_3_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 135) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 45 then case3NBound_c0 i h1 h else case3MTree_1_3_nb i (by omega) h2

private theorem case3MTree_0_3_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 135) :
    case3MTree_0_3.getD (i - 0) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_0_3
  by_cases h : i < 45
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_0_len]; omega)]; exact case3MRow_bind_c0 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_0_len]; omega), case3MRows_0_len, Nat.sub_sub]
    simpa [show 0 + (45 - 0) = 45 by omega] using case3MTree_1_3_mb i (by omega) h2

private theorem case3MTree_0_3_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 135) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_0_3.getD (i - 0) []) case3NPacked) = true := by
  unfold case3MTree_0_3
  by_cases h : i < 45
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_0_len]; omega)]; exact case3Row_ok_c0 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_0_len]; omega), case3MRows_0_len, Nat.sub_sub]
    simpa [show 0 + (45 - 0) = 45 by omega] using case3MTree_1_3_rk i (by omega) h2

private theorem case3MTree_4_6_nb (i : ℕ) (h1 : 180 ≤ i) (h2 : i < 270) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 225 then case3NBound_c4 i h1 h else case3NBound_c5 i (by omega) h2

private theorem case3MTree_4_6_mb (i : ℕ) (h1 : 180 ≤ i) (h2 : i < 270) :
    case3MTree_4_6.getD (i - 180) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_4_6
  by_cases h : i < 225
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_4_len]; omega)]; exact case3MRow_bind_c4 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_4_len]; omega), case3MRows_4_len, Nat.sub_sub]
    simpa [show 180 + (225 - 180) = 225 by omega] using case3MRow_bind_c5 i (by omega) h2

private theorem case3MTree_4_6_rk (i : ℕ) (h1 : 180 ≤ i) (h2 : i < 270) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_4_6.getD (i - 180) []) case3NPacked) = true := by
  unfold case3MTree_4_6
  by_cases h : i < 225
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_4_len]; omega)]; exact case3Row_ok_c4 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_4_len]; omega), case3MRows_4_len, Nat.sub_sub]
    simpa [show 180 + (225 - 180) = 225 by omega] using case3Row_ok_c5 i (by omega) h2

private theorem case3MTree_3_6_nb (i : ℕ) (h1 : 135 ≤ i) (h2 : i < 270) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 180 then case3NBound_c3 i h1 h else case3MTree_4_6_nb i (by omega) h2

private theorem case3MTree_3_6_mb (i : ℕ) (h1 : 135 ≤ i) (h2 : i < 270) :
    case3MTree_3_6.getD (i - 135) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_3_6
  by_cases h : i < 180
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_3_len]; omega)]; exact case3MRow_bind_c3 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_3_len]; omega), case3MRows_3_len, Nat.sub_sub]
    simpa [show 135 + (180 - 135) = 180 by omega] using case3MTree_4_6_mb i (by omega) h2

private theorem case3MTree_3_6_rk (i : ℕ) (h1 : 135 ≤ i) (h2 : i < 270) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_3_6.getD (i - 135) []) case3NPacked) = true := by
  unfold case3MTree_3_6
  by_cases h : i < 180
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_3_len]; omega)]; exact case3Row_ok_c3 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_3_len]; omega), case3MRows_3_len, Nat.sub_sub]
    simpa [show 135 + (180 - 135) = 180 by omega] using case3MTree_4_6_rk i (by omega) h2

private theorem case3MTree_0_6_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 270) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 135 then case3MTree_0_3_nb i h1 h else case3MTree_3_6_nb i (by omega) h2

private theorem case3MTree_0_6_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 270) :
    case3MTree_0_6.getD (i - 0) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_0_6
  by_cases h : i < 135
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_0_3_len]; omega)]; exact case3MTree_0_3_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_0_3_len]; omega), case3MTree_0_3_len, Nat.sub_sub]
    simpa [show 0 + (135 - 0) = 135 by omega] using case3MTree_3_6_mb i (by omega) h2

private theorem case3MTree_0_6_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 270) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_0_6.getD (i - 0) []) case3NPacked) = true := by
  unfold case3MTree_0_6
  by_cases h : i < 135
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_0_3_len]; omega)]; exact case3MTree_0_3_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_0_3_len]; omega), case3MTree_0_3_len, Nat.sub_sub]
    simpa [show 0 + (135 - 0) = 135 by omega] using case3MTree_3_6_rk i (by omega) h2

private theorem case3MTree_7_9_nb (i : ℕ) (h1 : 315 ≤ i) (h2 : i < 377) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 353 then case3NBound_c7 i h1 h else case3NBound_c8 i (by omega) h2

private theorem case3MTree_7_9_mb (i : ℕ) (h1 : 315 ≤ i) (h2 : i < 377) :
    case3MTree_7_9.getD (i - 315) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_7_9
  by_cases h : i < 353
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_7_len]; omega)]; exact case3MRow_bind_c7 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_7_len]; omega), case3MRows_7_len, Nat.sub_sub]
    simpa [show 315 + (353 - 315) = 353 by omega] using case3MRow_bind_c8 i (by omega) h2

private theorem case3MTree_7_9_rk (i : ℕ) (h1 : 315 ≤ i) (h2 : i < 377) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_7_9.getD (i - 315) []) case3NPacked) = true := by
  unfold case3MTree_7_9
  by_cases h : i < 353
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_7_len]; omega)]; exact case3Row_ok_c7 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_7_len]; omega), case3MRows_7_len, Nat.sub_sub]
    simpa [show 315 + (353 - 315) = 353 by omega] using case3Row_ok_c8 i (by omega) h2

private theorem case3MTree_6_9_nb (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 377) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 315 then case3NBound_c6 i h1 h else case3MTree_7_9_nb i (by omega) h2

private theorem case3MTree_6_9_mb (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 377) :
    case3MTree_6_9.getD (i - 270) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_6_9
  by_cases h : i < 315
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_6_len]; omega)]; exact case3MRow_bind_c6 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_6_len]; omega), case3MRows_6_len, Nat.sub_sub]
    simpa [show 270 + (315 - 270) = 315 by omega] using case3MTree_7_9_mb i (by omega) h2

private theorem case3MTree_6_9_rk (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 377) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_6_9.getD (i - 270) []) case3NPacked) = true := by
  unfold case3MTree_6_9
  by_cases h : i < 315
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_6_len]; omega)]; exact case3Row_ok_c6 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_6_len]; omega), case3MRows_6_len, Nat.sub_sub]
    simpa [show 270 + (315 - 270) = 315 by omega] using case3MTree_7_9_rk i (by omega) h2

private theorem case3MTree_9_11_nb (i : ℕ) (h1 : 377 ≤ i) (h2 : i < 419) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 399 then case3NBound_c9 i h1 h else case3NBound_c10 i (by omega) h2

private theorem case3MTree_9_11_mb (i : ℕ) (h1 : 377 ≤ i) (h2 : i < 419) :
    case3MTree_9_11.getD (i - 377) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_9_11
  by_cases h : i < 399
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_9_len]; omega)]; exact case3MRow_bind_c9 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_9_len]; omega), case3MRows_9_len, Nat.sub_sub]
    simpa [show 377 + (399 - 377) = 399 by omega] using case3MRow_bind_c10 i (by omega) h2

private theorem case3MTree_9_11_rk (i : ℕ) (h1 : 377 ≤ i) (h2 : i < 419) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_9_11.getD (i - 377) []) case3NPacked) = true := by
  unfold case3MTree_9_11
  by_cases h : i < 399
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_9_len]; omega)]; exact case3Row_ok_c9 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_9_len]; omega), case3MRows_9_len, Nat.sub_sub]
    simpa [show 377 + (399 - 377) = 399 by omega] using case3Row_ok_c10 i (by omega) h2

private theorem case3MTree_11_13_nb (i : ℕ) (h1 : 419 ≤ i) (h2 : i < 509) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 464 then case3NBound_c11 i h1 h else case3NBound_c12 i (by omega) h2

private theorem case3MTree_11_13_mb (i : ℕ) (h1 : 419 ≤ i) (h2 : i < 509) :
    case3MTree_11_13.getD (i - 419) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_11_13
  by_cases h : i < 464
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_11_len]; omega)]; exact case3MRow_bind_c11 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_11_len]; omega), case3MRows_11_len, Nat.sub_sub]
    simpa [show 419 + (464 - 419) = 464 by omega] using case3MRow_bind_c12 i (by omega) h2

private theorem case3MTree_11_13_rk (i : ℕ) (h1 : 419 ≤ i) (h2 : i < 509) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_11_13.getD (i - 419) []) case3NPacked) = true := by
  unfold case3MTree_11_13
  by_cases h : i < 464
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_11_len]; omega)]; exact case3Row_ok_c11 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_11_len]; omega), case3MRows_11_len, Nat.sub_sub]
    simpa [show 419 + (464 - 419) = 464 by omega] using case3Row_ok_c12 i (by omega) h2

private theorem case3MTree_9_13_nb (i : ℕ) (h1 : 377 ≤ i) (h2 : i < 509) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 419 then case3MTree_9_11_nb i h1 h else case3MTree_11_13_nb i (by omega) h2

private theorem case3MTree_9_13_mb (i : ℕ) (h1 : 377 ≤ i) (h2 : i < 509) :
    case3MTree_9_13.getD (i - 377) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_9_13
  by_cases h : i < 419
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_9_11_len]; omega)]; exact case3MTree_9_11_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_9_11_len]; omega), case3MTree_9_11_len, Nat.sub_sub]
    simpa [show 377 + (419 - 377) = 419 by omega] using case3MTree_11_13_mb i (by omega) h2

private theorem case3MTree_9_13_rk (i : ℕ) (h1 : 377 ≤ i) (h2 : i < 509) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_9_13.getD (i - 377) []) case3NPacked) = true := by
  unfold case3MTree_9_13
  by_cases h : i < 419
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_9_11_len]; omega)]; exact case3MTree_9_11_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_9_11_len]; omega), case3MTree_9_11_len, Nat.sub_sub]
    simpa [show 377 + (419 - 377) = 419 by omega] using case3MTree_11_13_rk i (by omega) h2

private theorem case3MTree_6_13_nb (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 509) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 377 then case3MTree_6_9_nb i h1 h else case3MTree_9_13_nb i (by omega) h2

private theorem case3MTree_6_13_mb (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 509) :
    case3MTree_6_13.getD (i - 270) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_6_13
  by_cases h : i < 377
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_6_9_len]; omega)]; exact case3MTree_6_9_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_6_9_len]; omega), case3MTree_6_9_len, Nat.sub_sub]
    simpa [show 270 + (377 - 270) = 377 by omega] using case3MTree_9_13_mb i (by omega) h2

private theorem case3MTree_6_13_rk (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 509) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_6_13.getD (i - 270) []) case3NPacked) = true := by
  unfold case3MTree_6_13
  by_cases h : i < 377
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_6_9_len]; omega)]; exact case3MTree_6_9_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_6_9_len]; omega), case3MTree_6_9_len, Nat.sub_sub]
    simpa [show 270 + (377 - 270) = 377 by omega] using case3MTree_9_13_rk i (by omega) h2

private theorem case3MTree_0_13_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 509) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 270 then case3MTree_0_6_nb i h1 h else case3MTree_6_13_nb i (by omega) h2

private theorem case3MTree_0_13_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 509) :
    case3MTree_0_13.getD (i - 0) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_0_13
  by_cases h : i < 270
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_0_6_len]; omega)]; exact case3MTree_0_6_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_0_6_len]; omega), case3MTree_0_6_len, Nat.sub_sub]
    simpa [show 0 + (270 - 0) = 270 by omega] using case3MTree_6_13_mb i (by omega) h2

private theorem case3MTree_0_13_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 509) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_0_13.getD (i - 0) []) case3NPacked) = true := by
  unfold case3MTree_0_13
  by_cases h : i < 270
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_0_6_len]; omega)]; exact case3MTree_0_6_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_0_6_len]; omega), case3MTree_0_6_len, Nat.sub_sub]
    simpa [show 0 + (270 - 0) = 270 by omega] using case3MTree_6_13_rk i (by omega) h2

private theorem case3MTree_14_16_nb (i : ℕ) (h1 : 534 ≤ i) (h2 : i < 574) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 554 then case3NBound_c14 i h1 h else case3NBound_c15 i (by omega) h2

private theorem case3MTree_14_16_mb (i : ℕ) (h1 : 534 ≤ i) (h2 : i < 574) :
    case3MTree_14_16.getD (i - 534) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_14_16
  by_cases h : i < 554
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_14_len]; omega)]; exact case3MRow_bind_c14 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_14_len]; omega), case3MRows_14_len, Nat.sub_sub]
    simpa [show 534 + (554 - 534) = 554 by omega] using case3MRow_bind_c15 i (by omega) h2

private theorem case3MTree_14_16_rk (i : ℕ) (h1 : 534 ≤ i) (h2 : i < 574) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_14_16.getD (i - 534) []) case3NPacked) = true := by
  unfold case3MTree_14_16
  by_cases h : i < 554
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_14_len]; omega)]; exact case3Row_ok_c14 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_14_len]; omega), case3MRows_14_len, Nat.sub_sub]
    simpa [show 534 + (554 - 534) = 554 by omega] using case3Row_ok_c15 i (by omega) h2

private theorem case3MTree_13_16_nb (i : ℕ) (h1 : 509 ≤ i) (h2 : i < 574) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 534 then case3NBound_c13 i h1 h else case3MTree_14_16_nb i (by omega) h2

private theorem case3MTree_13_16_mb (i : ℕ) (h1 : 509 ≤ i) (h2 : i < 574) :
    case3MTree_13_16.getD (i - 509) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_13_16
  by_cases h : i < 534
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_13_len]; omega)]; exact case3MRow_bind_c13 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_13_len]; omega), case3MRows_13_len, Nat.sub_sub]
    simpa [show 509 + (534 - 509) = 534 by omega] using case3MTree_14_16_mb i (by omega) h2

private theorem case3MTree_13_16_rk (i : ℕ) (h1 : 509 ≤ i) (h2 : i < 574) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_13_16.getD (i - 509) []) case3NPacked) = true := by
  unfold case3MTree_13_16
  by_cases h : i < 534
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_13_len]; omega)]; exact case3Row_ok_c13 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_13_len]; omega), case3MRows_13_len, Nat.sub_sub]
    simpa [show 509 + (534 - 509) = 534 by omega] using case3MTree_14_16_rk i (by omega) h2

private theorem case3MTree_17_19_nb (i : ℕ) (h1 : 619 ≤ i) (h2 : i < 679) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 656 then case3NBound_c17 i h1 h else case3NBound_c18 i (by omega) h2

private theorem case3MTree_17_19_mb (i : ℕ) (h1 : 619 ≤ i) (h2 : i < 679) :
    case3MTree_17_19.getD (i - 619) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_17_19
  by_cases h : i < 656
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_17_len]; omega)]; exact case3MRow_bind_c17 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_17_len]; omega), case3MRows_17_len, Nat.sub_sub]
    simpa [show 619 + (656 - 619) = 656 by omega] using case3MRow_bind_c18 i (by omega) h2

private theorem case3MTree_17_19_rk (i : ℕ) (h1 : 619 ≤ i) (h2 : i < 679) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_17_19.getD (i - 619) []) case3NPacked) = true := by
  unfold case3MTree_17_19
  by_cases h : i < 656
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_17_len]; omega)]; exact case3Row_ok_c17 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_17_len]; omega), case3MRows_17_len, Nat.sub_sub]
    simpa [show 619 + (656 - 619) = 656 by omega] using case3Row_ok_c18 i (by omega) h2

private theorem case3MTree_16_19_nb (i : ℕ) (h1 : 574 ≤ i) (h2 : i < 679) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 619 then case3NBound_c16 i h1 h else case3MTree_17_19_nb i (by omega) h2

private theorem case3MTree_16_19_mb (i : ℕ) (h1 : 574 ≤ i) (h2 : i < 679) :
    case3MTree_16_19.getD (i - 574) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_16_19
  by_cases h : i < 619
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_16_len]; omega)]; exact case3MRow_bind_c16 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_16_len]; omega), case3MRows_16_len, Nat.sub_sub]
    simpa [show 574 + (619 - 574) = 619 by omega] using case3MTree_17_19_mb i (by omega) h2

private theorem case3MTree_16_19_rk (i : ℕ) (h1 : 574 ≤ i) (h2 : i < 679) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_16_19.getD (i - 574) []) case3NPacked) = true := by
  unfold case3MTree_16_19
  by_cases h : i < 619
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_16_len]; omega)]; exact case3Row_ok_c16 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_16_len]; omega), case3MRows_16_len, Nat.sub_sub]
    simpa [show 574 + (619 - 574) = 619 by omega] using case3MTree_17_19_rk i (by omega) h2

private theorem case3MTree_13_19_nb (i : ℕ) (h1 : 509 ≤ i) (h2 : i < 679) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 574 then case3MTree_13_16_nb i h1 h else case3MTree_16_19_nb i (by omega) h2

private theorem case3MTree_13_19_mb (i : ℕ) (h1 : 509 ≤ i) (h2 : i < 679) :
    case3MTree_13_19.getD (i - 509) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_13_19
  by_cases h : i < 574
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_13_16_len]; omega)]; exact case3MTree_13_16_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_13_16_len]; omega), case3MTree_13_16_len, Nat.sub_sub]
    simpa [show 509 + (574 - 509) = 574 by omega] using case3MTree_16_19_mb i (by omega) h2

private theorem case3MTree_13_19_rk (i : ℕ) (h1 : 509 ≤ i) (h2 : i < 679) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_13_19.getD (i - 509) []) case3NPacked) = true := by
  unfold case3MTree_13_19
  by_cases h : i < 574
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_13_16_len]; omega)]; exact case3MTree_13_16_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_13_16_len]; omega), case3MTree_13_16_len, Nat.sub_sub]
    simpa [show 509 + (574 - 509) = 574 by omega] using case3MTree_16_19_rk i (by omega) h2

private theorem case3MTree_20_22_nb (i : ℕ) (h1 : 700 ≤ i) (h2 : i < 761) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 737 then case3NBound_c20 i h1 h else case3NBound_c21 i (by omega) h2

private theorem case3MTree_20_22_mb (i : ℕ) (h1 : 700 ≤ i) (h2 : i < 761) :
    case3MTree_20_22.getD (i - 700) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_20_22
  by_cases h : i < 737
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_20_len]; omega)]; exact case3MRow_bind_c20 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_20_len]; omega), case3MRows_20_len, Nat.sub_sub]
    simpa [show 700 + (737 - 700) = 737 by omega] using case3MRow_bind_c21 i (by omega) h2

private theorem case3MTree_20_22_rk (i : ℕ) (h1 : 700 ≤ i) (h2 : i < 761) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_20_22.getD (i - 700) []) case3NPacked) = true := by
  unfold case3MTree_20_22
  by_cases h : i < 737
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_20_len]; omega)]; exact case3Row_ok_c20 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_20_len]; omega), case3MRows_20_len, Nat.sub_sub]
    simpa [show 700 + (737 - 700) = 737 by omega] using case3Row_ok_c21 i (by omega) h2

private theorem case3MTree_19_22_nb (i : ℕ) (h1 : 679 ≤ i) (h2 : i < 761) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 700 then case3NBound_c19 i h1 h else case3MTree_20_22_nb i (by omega) h2

private theorem case3MTree_19_22_mb (i : ℕ) (h1 : 679 ≤ i) (h2 : i < 761) :
    case3MTree_19_22.getD (i - 679) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_19_22
  by_cases h : i < 700
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_19_len]; omega)]; exact case3MRow_bind_c19 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_19_len]; omega), case3MRows_19_len, Nat.sub_sub]
    simpa [show 679 + (700 - 679) = 700 by omega] using case3MTree_20_22_mb i (by omega) h2

private theorem case3MTree_19_22_rk (i : ℕ) (h1 : 679 ≤ i) (h2 : i < 761) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_19_22.getD (i - 679) []) case3NPacked) = true := by
  unfold case3MTree_19_22
  by_cases h : i < 700
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_19_len]; omega)]; exact case3Row_ok_c19 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_19_len]; omega), case3MRows_19_len, Nat.sub_sub]
    simpa [show 679 + (700 - 679) = 700 by omega] using case3MTree_20_22_rk i (by omega) h2

private theorem case3MTree_22_24_nb (i : ℕ) (h1 : 761 ≤ i) (h2 : i < 817) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 783 then case3NBound_c22 i h1 h else case3NBound_c23 i (by omega) h2

private theorem case3MTree_22_24_mb (i : ℕ) (h1 : 761 ≤ i) (h2 : i < 817) :
    case3MTree_22_24.getD (i - 761) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_22_24
  by_cases h : i < 783
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_22_len]; omega)]; exact case3MRow_bind_c22 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_22_len]; omega), case3MRows_22_len, Nat.sub_sub]
    simpa [show 761 + (783 - 761) = 783 by omega] using case3MRow_bind_c23 i (by omega) h2

private theorem case3MTree_22_24_rk (i : ℕ) (h1 : 761 ≤ i) (h2 : i < 817) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_22_24.getD (i - 761) []) case3NPacked) = true := by
  unfold case3MTree_22_24
  by_cases h : i < 783
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_22_len]; omega)]; exact case3Row_ok_c22 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_22_len]; omega), case3MRows_22_len, Nat.sub_sub]
    simpa [show 761 + (783 - 761) = 783 by omega] using case3Row_ok_c23 i (by omega) h2

private theorem case3MTree_24_26_nb (i : ℕ) (h1 : 817 ≤ i) (h2 : i < 873) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 841 then case3NBound_c24 i h1 h else case3NBound_c25 i (by omega) h2

private theorem case3MTree_24_26_mb (i : ℕ) (h1 : 817 ≤ i) (h2 : i < 873) :
    case3MTree_24_26.getD (i - 817) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_24_26
  by_cases h : i < 841
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_24_len]; omega)]; exact case3MRow_bind_c24 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_24_len]; omega), case3MRows_24_len, Nat.sub_sub]
    simpa [show 817 + (841 - 817) = 841 by omega] using case3MRow_bind_c25 i (by omega) h2

private theorem case3MTree_24_26_rk (i : ℕ) (h1 : 817 ≤ i) (h2 : i < 873) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_24_26.getD (i - 817) []) case3NPacked) = true := by
  unfold case3MTree_24_26
  by_cases h : i < 841
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_24_len]; omega)]; exact case3Row_ok_c24 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_24_len]; omega), case3MRows_24_len, Nat.sub_sub]
    simpa [show 817 + (841 - 817) = 841 by omega] using case3Row_ok_c25 i (by omega) h2

private theorem case3MTree_22_26_nb (i : ℕ) (h1 : 761 ≤ i) (h2 : i < 873) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 817 then case3MTree_22_24_nb i h1 h else case3MTree_24_26_nb i (by omega) h2

private theorem case3MTree_22_26_mb (i : ℕ) (h1 : 761 ≤ i) (h2 : i < 873) :
    case3MTree_22_26.getD (i - 761) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_22_26
  by_cases h : i < 817
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_22_24_len]; omega)]; exact case3MTree_22_24_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_22_24_len]; omega), case3MTree_22_24_len, Nat.sub_sub]
    simpa [show 761 + (817 - 761) = 817 by omega] using case3MTree_24_26_mb i (by omega) h2

private theorem case3MTree_22_26_rk (i : ℕ) (h1 : 761 ≤ i) (h2 : i < 873) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_22_26.getD (i - 761) []) case3NPacked) = true := by
  unfold case3MTree_22_26
  by_cases h : i < 817
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_22_24_len]; omega)]; exact case3MTree_22_24_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_22_24_len]; omega), case3MTree_22_24_len, Nat.sub_sub]
    simpa [show 761 + (817 - 761) = 817 by omega] using case3MTree_24_26_rk i (by omega) h2

private theorem case3MTree_19_26_nb (i : ℕ) (h1 : 679 ≤ i) (h2 : i < 873) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 761 then case3MTree_19_22_nb i h1 h else case3MTree_22_26_nb i (by omega) h2

private theorem case3MTree_19_26_mb (i : ℕ) (h1 : 679 ≤ i) (h2 : i < 873) :
    case3MTree_19_26.getD (i - 679) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_19_26
  by_cases h : i < 761
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_19_22_len]; omega)]; exact case3MTree_19_22_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_19_22_len]; omega), case3MTree_19_22_len, Nat.sub_sub]
    simpa [show 679 + (761 - 679) = 761 by omega] using case3MTree_22_26_mb i (by omega) h2

private theorem case3MTree_19_26_rk (i : ℕ) (h1 : 679 ≤ i) (h2 : i < 873) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_19_26.getD (i - 679) []) case3NPacked) = true := by
  unfold case3MTree_19_26
  by_cases h : i < 761
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_19_22_len]; omega)]; exact case3MTree_19_22_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_19_22_len]; omega), case3MTree_19_22_len, Nat.sub_sub]
    simpa [show 679 + (761 - 679) = 761 by omega] using case3MTree_22_26_rk i (by omega) h2

private theorem case3MTree_13_26_nb (i : ℕ) (h1 : 509 ≤ i) (h2 : i < 873) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 679 then case3MTree_13_19_nb i h1 h else case3MTree_19_26_nb i (by omega) h2

private theorem case3MTree_13_26_mb (i : ℕ) (h1 : 509 ≤ i) (h2 : i < 873) :
    case3MTree_13_26.getD (i - 509) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_13_26
  by_cases h : i < 679
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_13_19_len]; omega)]; exact case3MTree_13_19_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_13_19_len]; omega), case3MTree_13_19_len, Nat.sub_sub]
    simpa [show 509 + (679 - 509) = 679 by omega] using case3MTree_19_26_mb i (by omega) h2

private theorem case3MTree_13_26_rk (i : ℕ) (h1 : 509 ≤ i) (h2 : i < 873) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_13_26.getD (i - 509) []) case3NPacked) = true := by
  unfold case3MTree_13_26
  by_cases h : i < 679
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_13_19_len]; omega)]; exact case3MTree_13_19_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_13_19_len]; omega), case3MTree_13_19_len, Nat.sub_sub]
    simpa [show 509 + (679 - 509) = 679 by omega] using case3MTree_19_26_rk i (by omega) h2

private theorem case3MTree_0_26_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 873) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 509 then case3MTree_0_13_nb i h1 h else case3MTree_13_26_nb i (by omega) h2

private theorem case3MTree_0_26_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 873) :
    case3MTree_0_26.getD (i - 0) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_0_26
  by_cases h : i < 509
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_0_13_len]; omega)]; exact case3MTree_0_13_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_0_13_len]; omega), case3MTree_0_13_len, Nat.sub_sub]
    simpa [show 0 + (509 - 0) = 509 by omega] using case3MTree_13_26_mb i (by omega) h2

private theorem case3MTree_0_26_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 873) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_0_26.getD (i - 0) []) case3NPacked) = true := by
  unfold case3MTree_0_26
  by_cases h : i < 509
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_0_13_len]; omega)]; exact case3MTree_0_13_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_0_13_len]; omega), case3MTree_0_13_len, Nat.sub_sub]
    simpa [show 0 + (509 - 0) = 509 by omega] using case3MTree_13_26_rk i (by omega) h2

private theorem case3MTree_27_29_nb (i : ℕ) (h1 : 904 ≤ i) (h2 : i < 980) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 935 then case3NBound_c27 i h1 h else case3NBound_c28 i (by omega) h2

private theorem case3MTree_27_29_mb (i : ℕ) (h1 : 904 ≤ i) (h2 : i < 980) :
    case3MTree_27_29.getD (i - 904) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_27_29
  by_cases h : i < 935
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_27_len]; omega)]; exact case3MRow_bind_c27 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_27_len]; omega), case3MRows_27_len, Nat.sub_sub]
    simpa [show 904 + (935 - 904) = 935 by omega] using case3MRow_bind_c28 i (by omega) h2

private theorem case3MTree_27_29_rk (i : ℕ) (h1 : 904 ≤ i) (h2 : i < 980) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_27_29.getD (i - 904) []) case3NPacked) = true := by
  unfold case3MTree_27_29
  by_cases h : i < 935
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_27_len]; omega)]; exact case3Row_ok_c27 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_27_len]; omega), case3MRows_27_len, Nat.sub_sub]
    simpa [show 904 + (935 - 904) = 935 by omega] using case3Row_ok_c28 i (by omega) h2

private theorem case3MTree_26_29_nb (i : ℕ) (h1 : 873 ≤ i) (h2 : i < 980) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 904 then case3NBound_c26 i h1 h else case3MTree_27_29_nb i (by omega) h2

private theorem case3MTree_26_29_mb (i : ℕ) (h1 : 873 ≤ i) (h2 : i < 980) :
    case3MTree_26_29.getD (i - 873) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_26_29
  by_cases h : i < 904
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_26_len]; omega)]; exact case3MRow_bind_c26 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_26_len]; omega), case3MRows_26_len, Nat.sub_sub]
    simpa [show 873 + (904 - 873) = 904 by omega] using case3MTree_27_29_mb i (by omega) h2

private theorem case3MTree_26_29_rk (i : ℕ) (h1 : 873 ≤ i) (h2 : i < 980) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_26_29.getD (i - 873) []) case3NPacked) = true := by
  unfold case3MTree_26_29
  by_cases h : i < 904
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_26_len]; omega)]; exact case3Row_ok_c26 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_26_len]; omega), case3MRows_26_len, Nat.sub_sub]
    simpa [show 873 + (904 - 873) = 904 by omega] using case3MTree_27_29_rk i (by omega) h2

private theorem case3MTree_30_32_nb (i : ℕ) (h1 : 1025 ≤ i) (h2 : i < 1072) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 1051 then case3NBound_c30 i h1 h else case3NBound_c31 i (by omega) h2

private theorem case3MTree_30_32_mb (i : ℕ) (h1 : 1025 ≤ i) (h2 : i < 1072) :
    case3MTree_30_32.getD (i - 1025) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_30_32
  by_cases h : i < 1051
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_30_len]; omega)]; exact case3MRow_bind_c30 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_30_len]; omega), case3MRows_30_len, Nat.sub_sub]
    simpa [show 1025 + (1051 - 1025) = 1051 by omega] using case3MRow_bind_c31 i (by omega) h2

private theorem case3MTree_30_32_rk (i : ℕ) (h1 : 1025 ≤ i) (h2 : i < 1072) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_30_32.getD (i - 1025) []) case3NPacked) = true := by
  unfold case3MTree_30_32
  by_cases h : i < 1051
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_30_len]; omega)]; exact case3Row_ok_c30 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_30_len]; omega), case3MRows_30_len, Nat.sub_sub]
    simpa [show 1025 + (1051 - 1025) = 1051 by omega] using case3Row_ok_c31 i (by omega) h2

private theorem case3MTree_29_32_nb (i : ℕ) (h1 : 980 ≤ i) (h2 : i < 1072) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 1025 then case3NBound_c29 i h1 h else case3MTree_30_32_nb i (by omega) h2

private theorem case3MTree_29_32_mb (i : ℕ) (h1 : 980 ≤ i) (h2 : i < 1072) :
    case3MTree_29_32.getD (i - 980) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_29_32
  by_cases h : i < 1025
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_29_len]; omega)]; exact case3MRow_bind_c29 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_29_len]; omega), case3MRows_29_len, Nat.sub_sub]
    simpa [show 980 + (1025 - 980) = 1025 by omega] using case3MTree_30_32_mb i (by omega) h2

private theorem case3MTree_29_32_rk (i : ℕ) (h1 : 980 ≤ i) (h2 : i < 1072) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_29_32.getD (i - 980) []) case3NPacked) = true := by
  unfold case3MTree_29_32
  by_cases h : i < 1025
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_29_len]; omega)]; exact case3Row_ok_c29 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_29_len]; omega), case3MRows_29_len, Nat.sub_sub]
    simpa [show 980 + (1025 - 980) = 1025 by omega] using case3MTree_30_32_rk i (by omega) h2

private theorem case3MTree_26_32_nb (i : ℕ) (h1 : 873 ≤ i) (h2 : i < 1072) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 980 then case3MTree_26_29_nb i h1 h else case3MTree_29_32_nb i (by omega) h2

private theorem case3MTree_26_32_mb (i : ℕ) (h1 : 873 ≤ i) (h2 : i < 1072) :
    case3MTree_26_32.getD (i - 873) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_26_32
  by_cases h : i < 980
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_26_29_len]; omega)]; exact case3MTree_26_29_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_26_29_len]; omega), case3MTree_26_29_len, Nat.sub_sub]
    simpa [show 873 + (980 - 873) = 980 by omega] using case3MTree_29_32_mb i (by omega) h2

private theorem case3MTree_26_32_rk (i : ℕ) (h1 : 873 ≤ i) (h2 : i < 1072) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_26_32.getD (i - 873) []) case3NPacked) = true := by
  unfold case3MTree_26_32
  by_cases h : i < 980
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_26_29_len]; omega)]; exact case3MTree_26_29_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_26_29_len]; omega), case3MTree_26_29_len, Nat.sub_sub]
    simpa [show 873 + (980 - 873) = 980 by omega] using case3MTree_29_32_rk i (by omega) h2

private theorem case3MTree_33_35_nb (i : ℕ) (h1 : 1093 ≤ i) (h2 : i < 1183) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 1138 then case3NBound_c33 i h1 h else case3NBound_c34 i (by omega) h2

private theorem case3MTree_33_35_mb (i : ℕ) (h1 : 1093 ≤ i) (h2 : i < 1183) :
    case3MTree_33_35.getD (i - 1093) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_33_35
  by_cases h : i < 1138
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_33_len]; omega)]; exact case3MRow_bind_c33 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_33_len]; omega), case3MRows_33_len, Nat.sub_sub]
    simpa [show 1093 + (1138 - 1093) = 1138 by omega] using case3MRow_bind_c34 i (by omega) h2

private theorem case3MTree_33_35_rk (i : ℕ) (h1 : 1093 ≤ i) (h2 : i < 1183) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_33_35.getD (i - 1093) []) case3NPacked) = true := by
  unfold case3MTree_33_35
  by_cases h : i < 1138
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_33_len]; omega)]; exact case3Row_ok_c33 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_33_len]; omega), case3MRows_33_len, Nat.sub_sub]
    simpa [show 1093 + (1138 - 1093) = 1138 by omega] using case3Row_ok_c34 i (by omega) h2

private theorem case3MTree_32_35_nb (i : ℕ) (h1 : 1072 ≤ i) (h2 : i < 1183) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 1093 then case3NBound_c32 i h1 h else case3MTree_33_35_nb i (by omega) h2

private theorem case3MTree_32_35_mb (i : ℕ) (h1 : 1072 ≤ i) (h2 : i < 1183) :
    case3MTree_32_35.getD (i - 1072) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_32_35
  by_cases h : i < 1093
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_32_len]; omega)]; exact case3MRow_bind_c32 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_32_len]; omega), case3MRows_32_len, Nat.sub_sub]
    simpa [show 1072 + (1093 - 1072) = 1093 by omega] using case3MTree_33_35_mb i (by omega) h2

private theorem case3MTree_32_35_rk (i : ℕ) (h1 : 1072 ≤ i) (h2 : i < 1183) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_32_35.getD (i - 1072) []) case3NPacked) = true := by
  unfold case3MTree_32_35
  by_cases h : i < 1093
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_32_len]; omega)]; exact case3Row_ok_c32 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_32_len]; omega), case3MRows_32_len, Nat.sub_sub]
    simpa [show 1072 + (1093 - 1072) = 1093 by omega] using case3MTree_33_35_rk i (by omega) h2

private theorem case3MTree_35_37_nb (i : ℕ) (h1 : 1183 ≤ i) (h2 : i < 1232) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 1211 then case3NBound_c35 i h1 h else case3NBound_c36 i (by omega) h2

private theorem case3MTree_35_37_mb (i : ℕ) (h1 : 1183 ≤ i) (h2 : i < 1232) :
    case3MTree_35_37.getD (i - 1183) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_35_37
  by_cases h : i < 1211
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_35_len]; omega)]; exact case3MRow_bind_c35 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_35_len]; omega), case3MRows_35_len, Nat.sub_sub]
    simpa [show 1183 + (1211 - 1183) = 1211 by omega] using case3MRow_bind_c36 i (by omega) h2

private theorem case3MTree_35_37_rk (i : ℕ) (h1 : 1183 ≤ i) (h2 : i < 1232) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_35_37.getD (i - 1183) []) case3NPacked) = true := by
  unfold case3MTree_35_37
  by_cases h : i < 1211
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_35_len]; omega)]; exact case3Row_ok_c35 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_35_len]; omega), case3MRows_35_len, Nat.sub_sub]
    simpa [show 1183 + (1211 - 1183) = 1211 by omega] using case3Row_ok_c36 i (by omega) h2

private theorem case3MTree_37_39_nb (i : ℕ) (h1 : 1232 ≤ i) (h2 : i < 1296) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 1251 then case3NBound_c37 i h1 h else case3NBound_c38 i (by omega) h2

private theorem case3MTree_37_39_mb (i : ℕ) (h1 : 1232 ≤ i) (h2 : i < 1296) :
    case3MTree_37_39.getD (i - 1232) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_37_39
  by_cases h : i < 1251
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_37_len]; omega)]; exact case3MRow_bind_c37 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_37_len]; omega), case3MRows_37_len, Nat.sub_sub]
    simpa [show 1232 + (1251 - 1232) = 1251 by omega] using case3MRow_bind_c38 i (by omega) h2

private theorem case3MTree_37_39_rk (i : ℕ) (h1 : 1232 ≤ i) (h2 : i < 1296) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_37_39.getD (i - 1232) []) case3NPacked) = true := by
  unfold case3MTree_37_39
  by_cases h : i < 1251
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_37_len]; omega)]; exact case3Row_ok_c37 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_37_len]; omega), case3MRows_37_len, Nat.sub_sub]
    simpa [show 1232 + (1251 - 1232) = 1251 by omega] using case3Row_ok_c38 i (by omega) h2

private theorem case3MTree_35_39_nb (i : ℕ) (h1 : 1183 ≤ i) (h2 : i < 1296) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 1232 then case3MTree_35_37_nb i h1 h else case3MTree_37_39_nb i (by omega) h2

private theorem case3MTree_35_39_mb (i : ℕ) (h1 : 1183 ≤ i) (h2 : i < 1296) :
    case3MTree_35_39.getD (i - 1183) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_35_39
  by_cases h : i < 1232
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_35_37_len]; omega)]; exact case3MTree_35_37_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_35_37_len]; omega), case3MTree_35_37_len, Nat.sub_sub]
    simpa [show 1183 + (1232 - 1183) = 1232 by omega] using case3MTree_37_39_mb i (by omega) h2

private theorem case3MTree_35_39_rk (i : ℕ) (h1 : 1183 ≤ i) (h2 : i < 1296) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_35_39.getD (i - 1183) []) case3NPacked) = true := by
  unfold case3MTree_35_39
  by_cases h : i < 1232
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_35_37_len]; omega)]; exact case3MTree_35_37_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_35_37_len]; omega), case3MTree_35_37_len, Nat.sub_sub]
    simpa [show 1183 + (1232 - 1183) = 1232 by omega] using case3MTree_37_39_rk i (by omega) h2

private theorem case3MTree_32_39_nb (i : ℕ) (h1 : 1072 ≤ i) (h2 : i < 1296) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 1183 then case3MTree_32_35_nb i h1 h else case3MTree_35_39_nb i (by omega) h2

private theorem case3MTree_32_39_mb (i : ℕ) (h1 : 1072 ≤ i) (h2 : i < 1296) :
    case3MTree_32_39.getD (i - 1072) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_32_39
  by_cases h : i < 1183
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_32_35_len]; omega)]; exact case3MTree_32_35_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_32_35_len]; omega), case3MTree_32_35_len, Nat.sub_sub]
    simpa [show 1072 + (1183 - 1072) = 1183 by omega] using case3MTree_35_39_mb i (by omega) h2

private theorem case3MTree_32_39_rk (i : ℕ) (h1 : 1072 ≤ i) (h2 : i < 1296) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_32_39.getD (i - 1072) []) case3NPacked) = true := by
  unfold case3MTree_32_39
  by_cases h : i < 1183
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_32_35_len]; omega)]; exact case3MTree_32_35_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_32_35_len]; omega), case3MTree_32_35_len, Nat.sub_sub]
    simpa [show 1072 + (1183 - 1072) = 1183 by omega] using case3MTree_35_39_rk i (by omega) h2

private theorem case3MTree_26_39_nb (i : ℕ) (h1 : 873 ≤ i) (h2 : i < 1296) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 1072 then case3MTree_26_32_nb i h1 h else case3MTree_32_39_nb i (by omega) h2

private theorem case3MTree_26_39_mb (i : ℕ) (h1 : 873 ≤ i) (h2 : i < 1296) :
    case3MTree_26_39.getD (i - 873) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_26_39
  by_cases h : i < 1072
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_26_32_len]; omega)]; exact case3MTree_26_32_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_26_32_len]; omega), case3MTree_26_32_len, Nat.sub_sub]
    simpa [show 873 + (1072 - 873) = 1072 by omega] using case3MTree_32_39_mb i (by omega) h2

private theorem case3MTree_26_39_rk (i : ℕ) (h1 : 873 ≤ i) (h2 : i < 1296) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_26_39.getD (i - 873) []) case3NPacked) = true := by
  unfold case3MTree_26_39
  by_cases h : i < 1072
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_26_32_len]; omega)]; exact case3MTree_26_32_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_26_32_len]; omega), case3MTree_26_32_len, Nat.sub_sub]
    simpa [show 873 + (1072 - 873) = 1072 by omega] using case3MTree_32_39_rk i (by omega) h2

private theorem case3MTree_40_42_nb (i : ℕ) (h1 : 1335 ≤ i) (h2 : i < 1379) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 1358 then case3NBound_c40 i h1 h else case3NBound_c41 i (by omega) h2

private theorem case3MTree_40_42_mb (i : ℕ) (h1 : 1335 ≤ i) (h2 : i < 1379) :
    case3MTree_40_42.getD (i - 1335) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_40_42
  by_cases h : i < 1358
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_40_len]; omega)]; exact case3MRow_bind_c40 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_40_len]; omega), case3MRows_40_len, Nat.sub_sub]
    simpa [show 1335 + (1358 - 1335) = 1358 by omega] using case3MRow_bind_c41 i (by omega) h2

private theorem case3MTree_40_42_rk (i : ℕ) (h1 : 1335 ≤ i) (h2 : i < 1379) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_40_42.getD (i - 1335) []) case3NPacked) = true := by
  unfold case3MTree_40_42
  by_cases h : i < 1358
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_40_len]; omega)]; exact case3Row_ok_c40 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_40_len]; omega), case3MRows_40_len, Nat.sub_sub]
    simpa [show 1335 + (1358 - 1335) = 1358 by omega] using case3Row_ok_c41 i (by omega) h2

private theorem case3MTree_39_42_nb (i : ℕ) (h1 : 1296 ≤ i) (h2 : i < 1379) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 1335 then case3NBound_c39 i h1 h else case3MTree_40_42_nb i (by omega) h2

private theorem case3MTree_39_42_mb (i : ℕ) (h1 : 1296 ≤ i) (h2 : i < 1379) :
    case3MTree_39_42.getD (i - 1296) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_39_42
  by_cases h : i < 1335
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_39_len]; omega)]; exact case3MRow_bind_c39 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_39_len]; omega), case3MRows_39_len, Nat.sub_sub]
    simpa [show 1296 + (1335 - 1296) = 1335 by omega] using case3MTree_40_42_mb i (by omega) h2

private theorem case3MTree_39_42_rk (i : ℕ) (h1 : 1296 ≤ i) (h2 : i < 1379) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_39_42.getD (i - 1296) []) case3NPacked) = true := by
  unfold case3MTree_39_42
  by_cases h : i < 1335
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_39_len]; omega)]; exact case3Row_ok_c39 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_39_len]; omega), case3MRows_39_len, Nat.sub_sub]
    simpa [show 1296 + (1335 - 1296) = 1335 by omega] using case3MTree_40_42_rk i (by omega) h2

private theorem case3MTree_43_45_nb (i : ℕ) (h1 : 1416 ≤ i) (h2 : i < 1462) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 1440 then case3NBound_c43 i h1 h else case3NBound_c44 i (by omega) h2

private theorem case3MTree_43_45_mb (i : ℕ) (h1 : 1416 ≤ i) (h2 : i < 1462) :
    case3MTree_43_45.getD (i - 1416) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_43_45
  by_cases h : i < 1440
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_43_len]; omega)]; exact case3MRow_bind_c43 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_43_len]; omega), case3MRows_43_len, Nat.sub_sub]
    simpa [show 1416 + (1440 - 1416) = 1440 by omega] using case3MRow_bind_c44 i (by omega) h2

private theorem case3MTree_43_45_rk (i : ℕ) (h1 : 1416 ≤ i) (h2 : i < 1462) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_43_45.getD (i - 1416) []) case3NPacked) = true := by
  unfold case3MTree_43_45
  by_cases h : i < 1440
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_43_len]; omega)]; exact case3Row_ok_c43 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_43_len]; omega), case3MRows_43_len, Nat.sub_sub]
    simpa [show 1416 + (1440 - 1416) = 1440 by omega] using case3Row_ok_c44 i (by omega) h2

private theorem case3MTree_42_45_nb (i : ℕ) (h1 : 1379 ≤ i) (h2 : i < 1462) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 1416 then case3NBound_c42 i h1 h else case3MTree_43_45_nb i (by omega) h2

private theorem case3MTree_42_45_mb (i : ℕ) (h1 : 1379 ≤ i) (h2 : i < 1462) :
    case3MTree_42_45.getD (i - 1379) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_42_45
  by_cases h : i < 1416
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_42_len]; omega)]; exact case3MRow_bind_c42 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_42_len]; omega), case3MRows_42_len, Nat.sub_sub]
    simpa [show 1379 + (1416 - 1379) = 1416 by omega] using case3MTree_43_45_mb i (by omega) h2

private theorem case3MTree_42_45_rk (i : ℕ) (h1 : 1379 ≤ i) (h2 : i < 1462) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_42_45.getD (i - 1379) []) case3NPacked) = true := by
  unfold case3MTree_42_45
  by_cases h : i < 1416
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_42_len]; omega)]; exact case3Row_ok_c42 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_42_len]; omega), case3MRows_42_len, Nat.sub_sub]
    simpa [show 1379 + (1416 - 1379) = 1416 by omega] using case3MTree_43_45_rk i (by omega) h2

private theorem case3MTree_39_45_nb (i : ℕ) (h1 : 1296 ≤ i) (h2 : i < 1462) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 1379 then case3MTree_39_42_nb i h1 h else case3MTree_42_45_nb i (by omega) h2

private theorem case3MTree_39_45_mb (i : ℕ) (h1 : 1296 ≤ i) (h2 : i < 1462) :
    case3MTree_39_45.getD (i - 1296) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_39_45
  by_cases h : i < 1379
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_39_42_len]; omega)]; exact case3MTree_39_42_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_39_42_len]; omega), case3MTree_39_42_len, Nat.sub_sub]
    simpa [show 1296 + (1379 - 1296) = 1379 by omega] using case3MTree_42_45_mb i (by omega) h2

private theorem case3MTree_39_45_rk (i : ℕ) (h1 : 1296 ≤ i) (h2 : i < 1462) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_39_45.getD (i - 1296) []) case3NPacked) = true := by
  unfold case3MTree_39_45
  by_cases h : i < 1379
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_39_42_len]; omega)]; exact case3MTree_39_42_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_39_42_len]; omega), case3MTree_39_42_len, Nat.sub_sub]
    simpa [show 1296 + (1379 - 1296) = 1379 by omega] using case3MTree_42_45_rk i (by omega) h2

private theorem case3MTree_46_48_nb (i : ℕ) (h1 : 1496 ≤ i) (h2 : i < 1552) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 1520 then case3NBound_c46 i h1 h else case3NBound_c47 i (by omega) h2

private theorem case3MTree_46_48_mb (i : ℕ) (h1 : 1496 ≤ i) (h2 : i < 1552) :
    case3MTree_46_48.getD (i - 1496) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_46_48
  by_cases h : i < 1520
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_46_len]; omega)]; exact case3MRow_bind_c46 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_46_len]; omega), case3MRows_46_len, Nat.sub_sub]
    simpa [show 1496 + (1520 - 1496) = 1520 by omega] using case3MRow_bind_c47 i (by omega) h2

private theorem case3MTree_46_48_rk (i : ℕ) (h1 : 1496 ≤ i) (h2 : i < 1552) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_46_48.getD (i - 1496) []) case3NPacked) = true := by
  unfold case3MTree_46_48
  by_cases h : i < 1520
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_46_len]; omega)]; exact case3Row_ok_c46 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_46_len]; omega), case3MRows_46_len, Nat.sub_sub]
    simpa [show 1496 + (1520 - 1496) = 1520 by omega] using case3Row_ok_c47 i (by omega) h2

private theorem case3MTree_45_48_nb (i : ℕ) (h1 : 1462 ≤ i) (h2 : i < 1552) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 1496 then case3NBound_c45 i h1 h else case3MTree_46_48_nb i (by omega) h2

private theorem case3MTree_45_48_mb (i : ℕ) (h1 : 1462 ≤ i) (h2 : i < 1552) :
    case3MTree_45_48.getD (i - 1462) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_45_48
  by_cases h : i < 1496
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_45_len]; omega)]; exact case3MRow_bind_c45 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_45_len]; omega), case3MRows_45_len, Nat.sub_sub]
    simpa [show 1462 + (1496 - 1462) = 1496 by omega] using case3MTree_46_48_mb i (by omega) h2

private theorem case3MTree_45_48_rk (i : ℕ) (h1 : 1462 ≤ i) (h2 : i < 1552) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_45_48.getD (i - 1462) []) case3NPacked) = true := by
  unfold case3MTree_45_48
  by_cases h : i < 1496
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_45_len]; omega)]; exact case3Row_ok_c45 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_45_len]; omega), case3MRows_45_len, Nat.sub_sub]
    simpa [show 1462 + (1496 - 1462) = 1496 by omega] using case3MTree_46_48_rk i (by omega) h2

private theorem case3MTree_48_50_nb (i : ℕ) (h1 : 1552 ≤ i) (h2 : i < 1614) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 1583 then case3NBound_c48 i h1 h else case3NBound_c49 i (by omega) h2

private theorem case3MTree_48_50_mb (i : ℕ) (h1 : 1552 ≤ i) (h2 : i < 1614) :
    case3MTree_48_50.getD (i - 1552) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_48_50
  by_cases h : i < 1583
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_48_len]; omega)]; exact case3MRow_bind_c48 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_48_len]; omega), case3MRows_48_len, Nat.sub_sub]
    simpa [show 1552 + (1583 - 1552) = 1583 by omega] using case3MRow_bind_c49 i (by omega) h2

private theorem case3MTree_48_50_rk (i : ℕ) (h1 : 1552 ≤ i) (h2 : i < 1614) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_48_50.getD (i - 1552) []) case3NPacked) = true := by
  unfold case3MTree_48_50
  by_cases h : i < 1583
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_48_len]; omega)]; exact case3Row_ok_c48 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_48_len]; omega), case3MRows_48_len, Nat.sub_sub]
    simpa [show 1552 + (1583 - 1552) = 1583 by omega] using case3Row_ok_c49 i (by omega) h2

private theorem case3MTree_50_52_nb (i : ℕ) (h1 : 1614 ≤ i) (h2 : i < 1649) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 1648 then case3NBound_c50 i h1 h else case3NBound_c51 i (by omega) h2

private theorem case3MTree_50_52_mb (i : ℕ) (h1 : 1614 ≤ i) (h2 : i < 1649) :
    case3MTree_50_52.getD (i - 1614) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_50_52
  by_cases h : i < 1648
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_50_len]; omega)]; exact case3MRow_bind_c50 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_50_len]; omega), case3MRows_50_len, Nat.sub_sub]
    simpa [show 1614 + (1648 - 1614) = 1648 by omega] using case3MRow_bind_c51 i (by omega) h2

private theorem case3MTree_50_52_rk (i : ℕ) (h1 : 1614 ≤ i) (h2 : i < 1649) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_50_52.getD (i - 1614) []) case3NPacked) = true := by
  unfold case3MTree_50_52
  by_cases h : i < 1648
  · rw [getD_append_left_eq _ _ _ (by rw [case3MRows_50_len]; omega)]; exact case3Row_ok_c50 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MRows_50_len]; omega), case3MRows_50_len, Nat.sub_sub]
    simpa [show 1614 + (1648 - 1614) = 1648 by omega] using case3Row_ok_c51 i (by omega) h2

private theorem case3MTree_48_52_nb (i : ℕ) (h1 : 1552 ≤ i) (h2 : i < 1649) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 1614 then case3MTree_48_50_nb i h1 h else case3MTree_50_52_nb i (by omega) h2

private theorem case3MTree_48_52_mb (i : ℕ) (h1 : 1552 ≤ i) (h2 : i < 1649) :
    case3MTree_48_52.getD (i - 1552) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_48_52
  by_cases h : i < 1614
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_48_50_len]; omega)]; exact case3MTree_48_50_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_48_50_len]; omega), case3MTree_48_50_len, Nat.sub_sub]
    simpa [show 1552 + (1614 - 1552) = 1614 by omega] using case3MTree_50_52_mb i (by omega) h2

private theorem case3MTree_48_52_rk (i : ℕ) (h1 : 1552 ≤ i) (h2 : i < 1649) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_48_52.getD (i - 1552) []) case3NPacked) = true := by
  unfold case3MTree_48_52
  by_cases h : i < 1614
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_48_50_len]; omega)]; exact case3MTree_48_50_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_48_50_len]; omega), case3MTree_48_50_len, Nat.sub_sub]
    simpa [show 1552 + (1614 - 1552) = 1614 by omega] using case3MTree_50_52_rk i (by omega) h2

private theorem case3MTree_45_52_nb (i : ℕ) (h1 : 1462 ≤ i) (h2 : i < 1649) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 1552 then case3MTree_45_48_nb i h1 h else case3MTree_48_52_nb i (by omega) h2

private theorem case3MTree_45_52_mb (i : ℕ) (h1 : 1462 ≤ i) (h2 : i < 1649) :
    case3MTree_45_52.getD (i - 1462) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_45_52
  by_cases h : i < 1552
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_45_48_len]; omega)]; exact case3MTree_45_48_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_45_48_len]; omega), case3MTree_45_48_len, Nat.sub_sub]
    simpa [show 1462 + (1552 - 1462) = 1552 by omega] using case3MTree_48_52_mb i (by omega) h2

private theorem case3MTree_45_52_rk (i : ℕ) (h1 : 1462 ≤ i) (h2 : i < 1649) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_45_52.getD (i - 1462) []) case3NPacked) = true := by
  unfold case3MTree_45_52
  by_cases h : i < 1552
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_45_48_len]; omega)]; exact case3MTree_45_48_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_45_48_len]; omega), case3MTree_45_48_len, Nat.sub_sub]
    simpa [show 1462 + (1552 - 1462) = 1552 by omega] using case3MTree_48_52_rk i (by omega) h2

private theorem case3MTree_39_52_nb (i : ℕ) (h1 : 1296 ≤ i) (h2 : i < 1649) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 1462 then case3MTree_39_45_nb i h1 h else case3MTree_45_52_nb i (by omega) h2

private theorem case3MTree_39_52_mb (i : ℕ) (h1 : 1296 ≤ i) (h2 : i < 1649) :
    case3MTree_39_52.getD (i - 1296) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_39_52
  by_cases h : i < 1462
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_39_45_len]; omega)]; exact case3MTree_39_45_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_39_45_len]; omega), case3MTree_39_45_len, Nat.sub_sub]
    simpa [show 1296 + (1462 - 1296) = 1462 by omega] using case3MTree_45_52_mb i (by omega) h2

private theorem case3MTree_39_52_rk (i : ℕ) (h1 : 1296 ≤ i) (h2 : i < 1649) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_39_52.getD (i - 1296) []) case3NPacked) = true := by
  unfold case3MTree_39_52
  by_cases h : i < 1462
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_39_45_len]; omega)]; exact case3MTree_39_45_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_39_45_len]; omega), case3MTree_39_45_len, Nat.sub_sub]
    simpa [show 1296 + (1462 - 1296) = 1462 by omega] using case3MTree_45_52_rk i (by omega) h2

private theorem case3MTree_26_52_nb (i : ℕ) (h1 : 873 ≤ i) (h2 : i < 1649) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 1296 then case3MTree_26_39_nb i h1 h else case3MTree_39_52_nb i (by omega) h2

private theorem case3MTree_26_52_mb (i : ℕ) (h1 : 873 ≤ i) (h2 : i < 1649) :
    case3MTree_26_52.getD (i - 873) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_26_52
  by_cases h : i < 1296
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_26_39_len]; omega)]; exact case3MTree_26_39_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_26_39_len]; omega), case3MTree_26_39_len, Nat.sub_sub]
    simpa [show 873 + (1296 - 873) = 1296 by omega] using case3MTree_39_52_mb i (by omega) h2

private theorem case3MTree_26_52_rk (i : ℕ) (h1 : 873 ≤ i) (h2 : i < 1649) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_26_52.getD (i - 873) []) case3NPacked) = true := by
  unfold case3MTree_26_52
  by_cases h : i < 1296
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_26_39_len]; omega)]; exact case3MTree_26_39_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_26_39_len]; omega), case3MTree_26_39_len, Nat.sub_sub]
    simpa [show 873 + (1296 - 873) = 1296 by omega] using case3MTree_39_52_rk i (by omega) h2

private theorem case3MTree_0_52_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1649) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true :=
  if h : i < 873 then case3MTree_0_26_nb i h1 h else case3MTree_26_52_nb i (by omega) h2

private theorem case3MTree_0_52_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1649) :
    case3MTree_0_52.getD (i - 0) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case3MTree_0_52
  by_cases h : i < 873
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_0_26_len]; omega)]; exact case3MTree_0_26_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_0_26_len]; omega), case3MTree_0_26_len, Nat.sub_sub]
    simpa [show 0 + (873 - 0) = 873 by omega] using case3MTree_26_52_mb i (by omega) h2

private theorem case3MTree_0_52_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1649) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MTree_0_52.getD (i - 0) []) case3NPacked) = true := by
  unfold case3MTree_0_52
  by_cases h : i < 873
  · rw [getD_append_left_eq _ _ _ (by rw [case3MTree_0_26_len]; omega)]; exact case3MTree_0_26_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case3MTree_0_26_len]; omega), case3MTree_0_26_len, Nat.sub_sub]
    simpa [show 0 + (873 - 0) = 873 by omega] using case3MTree_26_52_rk i (by omega) h2

private theorem case3NPacked_all_ok : ∀ x ∈ case3NPacked, checkLimbBoundB 32 4294967296 1009 1649 x = true := by
  intro x hx
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
  have hi' : i < 1649 := by simpa [case3NPacked_length] using hi
  have hx_eq : x = case3NPacked.getD i 0 := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hx_eq]; exact case3MTree_0_52_nb i (Nat.zero_le _) hi'

private theorem case3N_bound : ∀ r ∈ case3N, ∀ b ∈ r, b < 1009 := by
  intro r hr b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
  exact (checkLimbBoundB_sound 32 4294967296 1009 (by norm_num) (by omega) (by omega) 1649 x (case3NPacked_all_ok x hx)).1 j

private theorem case3NPacked_eq_map_gen (w : ℕ) (l : List ℕ)
    (hok : ∀ x ∈ l, checkLimbBoundB 32 4294967296 1009 w x = true) :
    l = (l.map (fun x => (List.range w).map (getLimb 32 x))).map (packLimbs 32) := by
  rw [List.map_map]
  have hbase : (4294967296 : ℕ) = 1 <<< 32 := by decide
  have hcongr : l.map (packLimbs 32 ∘ fun x => (List.range w).map (getLimb 32 x)) = l.map id :=
    List.map_congr_left fun x hx =>
      packLimbs_getLimb_eq_B 32 w x
        (checkLimbBoundB_sound 32 4294967296 1009 hbase (by omega) (by omega) w x (hok x hx)).2
  rw [List.map_id] at hcongr
  exact hcongr.symm

private theorem case3NPacked_eq_map : case3NPacked = case3N.map (packLimbs 32) :=
  case3NPacked_eq_map_gen 1649 case3NPacked case3NPacked_all_ok

private theorem case3MRow_getD_bind (i : ℕ) (hi : i < 1649) :
    case3MRows.getD i [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  simpa using case3MTree_0_52_mb i (Nat.zero_le _) hi

private theorem case3_row_checks : ∀ i : ℕ, i < 1649 →
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows.getD i []) case3NPacked) = true := fun i hi => by
  simpa using case3MTree_0_52_rk i (Nat.zero_le _) hi

private theorem case3MRows_len : ∀ r ∈ case3MRows, r.length ≤ 1649 := by
  intro r hr
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 1649 := by simpa [case3MRows_length] using hi
  have hr_eq : r = case3MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case3MRow_getD_bind i hi', List.length_map, case3PivLow_length]

private theorem case3MRows_bound : ∀ r ∈ case3MRows, ∀ a ∈ r, a < 1009 := by
  intro r hr a ha
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 1649 := by simpa [case3MRows_length] using hi
  have hr_eq : r = case3MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case3MRow_getD_bind i hi'] at ha
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp ha
  unfold entryMod53
  have hlt := Int.emod_lt_of_pos (entryInt53 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (0 : ℤ) < 1009)
  have hnn := Int.emod_nonneg (entryInt53 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (1009 : ℤ) ≠ 0)
  exact (Int.toNat_lt hnn).mpr hlt

private theorem case3M_bind (i j : Fin 1649) :
    (case3MRows.getD i.val []).getD j.val 0 =
      entryMod53 1009 case3.n case3.V (case3Rows.getD i.val ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)
        (case3Low.getD (case3Cols j).val ⟨0, 0, 0⟩) := by
  rw [case3MRow_getD_bind i.val i.isLt]
  have hj : j.val < case3PivLow.length := by rw [case3PivLow_length]; exact j.isLt
  simp only [case3]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
    ← List.getD_eq_getElem case3PivLow ⟨0, 0, 0⟩ hj, case3PivLow_getD j]

theorem fiveThreeWitness_case3 {K : Type*} [Field K] [CharZero K] [DecidableEq K] :
    FiveThreeWitness K case3 :=
  fiveThreeWitness_of_row_checks_B case3_valid (R := 1649) (N := 1652) (p := 1009) (B := 32) (base := 4294967296)
    (by omega) (by norm_num) case3Cols case3Cols_inj
    case3Low case3Low_length case3Low_nodup case3Low_all_lower
    case3Rows case3Rows_length (expectedAllRows53_cover case3_valid case3Rows_eq_expected)
    case3MRows case3N case3MRows_length case3N_length case3MRows_len
    case3MRows_bound case3N_bound (by norm_num)
    case3M_bind case3NPacked case3NPacked_eq_map case3_row_checks

/-- Unconditional exclusion of slope cell `(3/2, 5/3)` for 5+3. -/
theorem fiveThree_case3_excludes {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    (F G : InfinityPoleMap K)
    (hPoles : F.poles = G.poles)
    (hE : (((F.marks (labelsFive K) \ G.marks (labelsThree K)).card +
      (G.marks (labelsThree K) \ F.marks (labelsFive K)).card : ℕ) : ℤ) ≤ 2 - (F.b : ℤ))
    (hz_fin : ∀ q ∈ F.poles,
      InSlopeCell case3.left case3.right
        ((rootMultiplicity q G.map.denom : ℚ) / (rootMultiplicity q F.map.denom : ℚ)))
    (hz_inf : InSlopeCell case3.left case3.right
      (((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ))) : False :=
  fiveThree_firstOrder_excludes case3_mem fiveThreeWitness_case3 F G hPoles hE hz_fin hz_inf

end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.fiveThreeWitness_case3
#print axioms Conjectures.Erdos.P931.fiveThree_case3_excludes
