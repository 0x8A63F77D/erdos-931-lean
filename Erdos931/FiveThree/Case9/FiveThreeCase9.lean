module
public import Erdos931.FiveThree.Case9.FiveThreeCase9Dispatch0
public import Erdos931.FiveThree.Case9.FiveThreeCase9Dispatch1
public import Erdos931.FiveThree.Case9.FiveThreeCase9Dispatch2
public import Erdos931.FiveThree.Case9.FiveThreeCase9Dispatch3

@[expose] public section

/-!
# Verified Case 9 (`(11/6, 2)`) of Proposition 5.1 for Erdős #931 (5+3)

Assembles 60 adaptive kernel-checked mod-1009 inverse chunks
(1919×1919, `B=32`-bit limbs) with `FiveThreeGenBridge`,
`FiveThreeFirstOrder`, and `FiveThreeWeights`. Zero `sorry`, zero
`native_decide`, zero extra axioms.
-/

namespace Conjectures.Erdos.P931
open Polynomial

open FiveThreeCase9Dispatch

private def case9MTree_1_3 : List (List ℕ) := case9MRows_1 ++ case9MRows_2
private theorem case9MTree_1_3_len : case9MTree_1_3.length = 90 := by simp only [case9MTree_1_3, List.length_append, case9MRows_1_len, case9MRows_2_len]
private def case9MTree_0_3 : List (List ℕ) := case9MRows_0 ++ case9MTree_1_3
private theorem case9MTree_0_3_len : case9MTree_0_3.length = 135 := by simp only [case9MTree_0_3, List.length_append, case9MRows_0_len, case9MTree_1_3_len]
private def case9MTree_3_5 : List (List ℕ) := case9MRows_3 ++ case9MRows_4
private theorem case9MTree_3_5_len : case9MTree_3_5.length = 90 := by simp only [case9MTree_3_5, List.length_append, case9MRows_3_len, case9MRows_4_len]
private def case9MTree_5_7 : List (List ℕ) := case9MRows_5 ++ case9MRows_6
private theorem case9MTree_5_7_len : case9MTree_5_7.length = 90 := by simp only [case9MTree_5_7, List.length_append, case9MRows_5_len, case9MRows_6_len]
private def case9MTree_3_7 : List (List ℕ) := case9MTree_3_5 ++ case9MTree_5_7
private theorem case9MTree_3_7_len : case9MTree_3_7.length = 180 := by simp only [case9MTree_3_7, List.length_append, case9MTree_3_5_len, case9MTree_5_7_len]
private def case9MTree_0_7 : List (List ℕ) := case9MTree_0_3 ++ case9MTree_3_7
private theorem case9MTree_0_7_len : case9MTree_0_7.length = 315 := by simp only [case9MTree_0_7, List.length_append, case9MTree_0_3_len, case9MTree_3_7_len]
private def case9MTree_7_9 : List (List ℕ) := case9MRows_7 ++ case9MRows_8
private theorem case9MTree_7_9_len : case9MTree_7_9.length = 90 := by simp only [case9MTree_7_9, List.length_append, case9MRows_7_len, case9MRows_8_len]
private def case9MTree_9_11 : List (List ℕ) := case9MRows_9 ++ case9MRows_10
private theorem case9MTree_9_11_len : case9MTree_9_11.length = 84 := by simp only [case9MTree_9_11, List.length_append, case9MRows_9_len, case9MRows_10_len]
private def case9MTree_7_11 : List (List ℕ) := case9MTree_7_9 ++ case9MTree_9_11
private theorem case9MTree_7_11_len : case9MTree_7_11.length = 174 := by simp only [case9MTree_7_11, List.length_append, case9MTree_7_9_len, case9MTree_9_11_len]
private def case9MTree_11_13 : List (List ℕ) := case9MRows_11 ++ case9MRows_12
private theorem case9MTree_11_13_len : case9MTree_11_13.length = 39 := by simp only [case9MTree_11_13, List.length_append, case9MRows_11_len, case9MRows_12_len]
private def case9MTree_13_15 : List (List ℕ) := case9MRows_13 ++ case9MRows_14
private theorem case9MTree_13_15_len : case9MTree_13_15.length = 90 := by simp only [case9MTree_13_15, List.length_append, case9MRows_13_len, case9MRows_14_len]
private def case9MTree_11_15 : List (List ℕ) := case9MTree_11_13 ++ case9MTree_13_15
private theorem case9MTree_11_15_len : case9MTree_11_15.length = 129 := by simp only [case9MTree_11_15, List.length_append, case9MTree_11_13_len, case9MTree_13_15_len]
private def case9MTree_7_15 : List (List ℕ) := case9MTree_7_11 ++ case9MTree_11_15
private theorem case9MTree_7_15_len : case9MTree_7_15.length = 303 := by simp only [case9MTree_7_15, List.length_append, case9MTree_7_11_len, case9MTree_11_15_len]
private def case9MTree_0_15 : List (List ℕ) := case9MTree_0_7 ++ case9MTree_7_15
private theorem case9MTree_0_15_len : case9MTree_0_15.length = 618 := by simp only [case9MTree_0_15, List.length_append, case9MTree_0_7_len, case9MTree_7_15_len]
private def case9MTree_16_18 : List (List ℕ) := case9MRows_16 ++ case9MRows_17
private theorem case9MTree_16_18_len : case9MTree_16_18.length = 39 := by simp only [case9MTree_16_18, List.length_append, case9MRows_16_len, case9MRows_17_len]
private def case9MTree_15_18 : List (List ℕ) := case9MRows_15 ++ case9MTree_16_18
private theorem case9MTree_15_18_len : case9MTree_15_18.length = 68 := by simp only [case9MTree_15_18, List.length_append, case9MRows_15_len, case9MTree_16_18_len]
private def case9MTree_18_20 : List (List ℕ) := case9MRows_18 ++ case9MRows_19
private theorem case9MTree_18_20_len : case9MTree_18_20.length = 90 := by simp only [case9MTree_18_20, List.length_append, case9MRows_18_len, case9MRows_19_len]
private def case9MTree_20_22 : List (List ℕ) := case9MRows_20 ++ case9MRows_21
private theorem case9MTree_20_22_len : case9MTree_20_22.length = 39 := by simp only [case9MTree_20_22, List.length_append, case9MRows_20_len, case9MRows_21_len]
private def case9MTree_18_22 : List (List ℕ) := case9MTree_18_20 ++ case9MTree_20_22
private theorem case9MTree_18_22_len : case9MTree_18_22.length = 129 := by simp only [case9MTree_18_22, List.length_append, case9MTree_18_20_len, case9MTree_20_22_len]
private def case9MTree_15_22 : List (List ℕ) := case9MTree_15_18 ++ case9MTree_18_22
private theorem case9MTree_15_22_len : case9MTree_15_22.length = 197 := by simp only [case9MTree_15_22, List.length_append, case9MTree_15_18_len, case9MTree_18_22_len]
private def case9MTree_22_24 : List (List ℕ) := case9MRows_22 ++ case9MRows_23
private theorem case9MTree_22_24_len : case9MTree_22_24.length = 76 := by simp only [case9MTree_22_24, List.length_append, case9MRows_22_len, case9MRows_23_len]
private def case9MTree_24_26 : List (List ℕ) := case9MRows_24 ++ case9MRows_25
private theorem case9MTree_24_26_len : case9MTree_24_26.length = 40 := by simp only [case9MTree_24_26, List.length_append, case9MRows_24_len, case9MRows_25_len]
private def case9MTree_22_26 : List (List ℕ) := case9MTree_22_24 ++ case9MTree_24_26
private theorem case9MTree_22_26_len : case9MTree_22_26.length = 116 := by simp only [case9MTree_22_26, List.length_append, case9MTree_22_24_len, case9MTree_24_26_len]
private def case9MTree_26_28 : List (List ℕ) := case9MRows_26 ++ case9MRows_27
private theorem case9MTree_26_28_len : case9MTree_26_28.length = 61 := by simp only [case9MTree_26_28, List.length_append, case9MRows_26_len, case9MRows_27_len]
private def case9MTree_28_30 : List (List ℕ) := case9MRows_28 ++ case9MRows_29
private theorem case9MTree_28_30_len : case9MTree_28_30.length = 55 := by simp only [case9MTree_28_30, List.length_append, case9MRows_28_len, case9MRows_29_len]
private def case9MTree_26_30 : List (List ℕ) := case9MTree_26_28 ++ case9MTree_28_30
private theorem case9MTree_26_30_len : case9MTree_26_30.length = 116 := by simp only [case9MTree_26_30, List.length_append, case9MTree_26_28_len, case9MTree_28_30_len]
private def case9MTree_22_30 : List (List ℕ) := case9MTree_22_26 ++ case9MTree_26_30
private theorem case9MTree_22_30_len : case9MTree_22_30.length = 232 := by simp only [case9MTree_22_30, List.length_append, case9MTree_22_26_len, case9MTree_26_30_len]
private def case9MTree_15_30 : List (List ℕ) := case9MTree_15_22 ++ case9MTree_22_30
private theorem case9MTree_15_30_len : case9MTree_15_30.length = 429 := by simp only [case9MTree_15_30, List.length_append, case9MTree_15_22_len, case9MTree_22_30_len]
private def case9MTree_0_30 : List (List ℕ) := case9MTree_0_15 ++ case9MTree_15_30
private theorem case9MTree_0_30_len : case9MTree_0_30.length = 1047 := by simp only [case9MTree_0_30, List.length_append, case9MTree_0_15_len, case9MTree_15_30_len]
private def case9MTree_31_33 : List (List ℕ) := case9MRows_31 ++ case9MRows_32
private theorem case9MTree_31_33_len : case9MTree_31_33.length = 54 := by simp only [case9MTree_31_33, List.length_append, case9MRows_31_len, case9MRows_32_len]
private def case9MTree_30_33 : List (List ℕ) := case9MRows_30 ++ case9MTree_31_33
private theorem case9MTree_30_33_len : case9MTree_30_33.length = 82 := by simp only [case9MTree_30_33, List.length_append, case9MRows_30_len, case9MTree_31_33_len]
private def case9MTree_33_35 : List (List ℕ) := case9MRows_33 ++ case9MRows_34
private theorem case9MTree_33_35_len : case9MTree_33_35.length = 76 := by simp only [case9MTree_33_35, List.length_append, case9MRows_33_len, case9MRows_34_len]
private def case9MTree_35_37 : List (List ℕ) := case9MRows_35 ++ case9MRows_36
private theorem case9MTree_35_37_len : case9MTree_35_37.length = 55 := by simp only [case9MTree_35_37, List.length_append, case9MRows_35_len, case9MRows_36_len]
private def case9MTree_33_37 : List (List ℕ) := case9MTree_33_35 ++ case9MTree_35_37
private theorem case9MTree_33_37_len : case9MTree_33_37.length = 131 := by simp only [case9MTree_33_37, List.length_append, case9MTree_33_35_len, case9MTree_35_37_len]
private def case9MTree_30_37 : List (List ℕ) := case9MTree_30_33 ++ case9MTree_33_37
private theorem case9MTree_30_37_len : case9MTree_30_37.length = 213 := by simp only [case9MTree_30_37, List.length_append, case9MTree_30_33_len, case9MTree_33_37_len]
private def case9MTree_37_39 : List (List ℕ) := case9MRows_37 ++ case9MRows_38
private theorem case9MTree_37_39_len : case9MTree_37_39.length = 63 := by simp only [case9MTree_37_39, List.length_append, case9MRows_37_len, case9MRows_38_len]
private def case9MTree_39_41 : List (List ℕ) := case9MRows_39 ++ case9MRows_40
private theorem case9MTree_39_41_len : case9MTree_39_41.length = 74 := by simp only [case9MTree_39_41, List.length_append, case9MRows_39_len, case9MRows_40_len]
private def case9MTree_37_41 : List (List ℕ) := case9MTree_37_39 ++ case9MTree_39_41
private theorem case9MTree_37_41_len : case9MTree_37_41.length = 137 := by simp only [case9MTree_37_41, List.length_append, case9MTree_37_39_len, case9MTree_39_41_len]
private def case9MTree_41_43 : List (List ℕ) := case9MRows_41 ++ case9MRows_42
private theorem case9MTree_41_43_len : case9MTree_41_43.length = 39 := by simp only [case9MTree_41_43, List.length_append, case9MRows_41_len, case9MRows_42_len]
private def case9MTree_43_45 : List (List ℕ) := case9MRows_43 ++ case9MRows_44
private theorem case9MTree_43_45_len : case9MTree_43_45.length = 90 := by simp only [case9MTree_43_45, List.length_append, case9MRows_43_len, case9MRows_44_len]
private def case9MTree_41_45 : List (List ℕ) := case9MTree_41_43 ++ case9MTree_43_45
private theorem case9MTree_41_45_len : case9MTree_41_45.length = 129 := by simp only [case9MTree_41_45, List.length_append, case9MTree_41_43_len, case9MTree_43_45_len]
private def case9MTree_37_45 : List (List ℕ) := case9MTree_37_41 ++ case9MTree_41_45
private theorem case9MTree_37_45_len : case9MTree_37_45.length = 266 := by simp only [case9MTree_37_45, List.length_append, case9MTree_37_41_len, case9MTree_41_45_len]
private def case9MTree_30_45 : List (List ℕ) := case9MTree_30_37 ++ case9MTree_37_45
private theorem case9MTree_30_45_len : case9MTree_30_45.length = 479 := by simp only [case9MTree_30_45, List.length_append, case9MTree_30_37_len, case9MTree_37_45_len]
private def case9MTree_46_48 : List (List ℕ) := case9MRows_46 ++ case9MRows_47
private theorem case9MTree_46_48_len : case9MTree_46_48.length = 63 := by simp only [case9MTree_46_48, List.length_append, case9MRows_46_len, case9MRows_47_len]
private def case9MTree_45_48 : List (List ℕ) := case9MRows_45 ++ case9MTree_46_48
private theorem case9MTree_45_48_len : case9MTree_45_48.length = 84 := by simp only [case9MTree_45_48, List.length_append, case9MRows_45_len, case9MTree_46_48_len]
private def case9MTree_48_50 : List (List ℕ) := case9MRows_48 ++ case9MRows_49
private theorem case9MTree_48_50_len : case9MTree_48_50.length = 52 := by simp only [case9MTree_48_50, List.length_append, case9MRows_48_len, case9MRows_49_len]
private def case9MTree_50_52 : List (List ℕ) := case9MRows_50 ++ case9MRows_51
private theorem case9MTree_50_52_len : case9MTree_50_52.length = 59 := by simp only [case9MTree_50_52, List.length_append, case9MRows_50_len, case9MRows_51_len]
private def case9MTree_48_52 : List (List ℕ) := case9MTree_48_50 ++ case9MTree_50_52
private theorem case9MTree_48_52_len : case9MTree_48_52.length = 111 := by simp only [case9MTree_48_52, List.length_append, case9MTree_48_50_len, case9MTree_50_52_len]
private def case9MTree_45_52 : List (List ℕ) := case9MTree_45_48 ++ case9MTree_48_52
private theorem case9MTree_45_52_len : case9MTree_45_52.length = 195 := by simp only [case9MTree_45_52, List.length_append, case9MTree_45_48_len, case9MTree_48_52_len]
private def case9MTree_52_54 : List (List ℕ) := case9MRows_52 ++ case9MRows_53
private theorem case9MTree_52_54_len : case9MTree_52_54.length = 43 := by simp only [case9MTree_52_54, List.length_append, case9MRows_52_len, case9MRows_53_len]
private def case9MTree_54_56 : List (List ℕ) := case9MRows_54 ++ case9MRows_55
private theorem case9MTree_54_56_len : case9MTree_54_56.length = 61 := by simp only [case9MTree_54_56, List.length_append, case9MRows_54_len, case9MRows_55_len]
private def case9MTree_52_56 : List (List ℕ) := case9MTree_52_54 ++ case9MTree_54_56
private theorem case9MTree_52_56_len : case9MTree_52_56.length = 104 := by simp only [case9MTree_52_56, List.length_append, case9MTree_52_54_len, case9MTree_54_56_len]
private def case9MTree_56_58 : List (List ℕ) := case9MRows_56 ++ case9MRows_57
private theorem case9MTree_56_58_len : case9MTree_56_58.length = 54 := by simp only [case9MTree_56_58, List.length_append, case9MRows_56_len, case9MRows_57_len]
private def case9MTree_58_60 : List (List ℕ) := case9MRows_58 ++ case9MRows_59
private theorem case9MTree_58_60_len : case9MTree_58_60.length = 40 := by simp only [case9MTree_58_60, List.length_append, case9MRows_58_len, case9MRows_59_len]
private def case9MTree_56_60 : List (List ℕ) := case9MTree_56_58 ++ case9MTree_58_60
private theorem case9MTree_56_60_len : case9MTree_56_60.length = 94 := by simp only [case9MTree_56_60, List.length_append, case9MTree_56_58_len, case9MTree_58_60_len]
private def case9MTree_52_60 : List (List ℕ) := case9MTree_52_56 ++ case9MTree_56_60
private theorem case9MTree_52_60_len : case9MTree_52_60.length = 198 := by simp only [case9MTree_52_60, List.length_append, case9MTree_52_56_len, case9MTree_56_60_len]
private def case9MTree_45_60 : List (List ℕ) := case9MTree_45_52 ++ case9MTree_52_60
private theorem case9MTree_45_60_len : case9MTree_45_60.length = 393 := by simp only [case9MTree_45_60, List.length_append, case9MTree_45_52_len, case9MTree_52_60_len]
private def case9MTree_30_60 : List (List ℕ) := case9MTree_30_45 ++ case9MTree_45_60
private theorem case9MTree_30_60_len : case9MTree_30_60.length = 872 := by simp only [case9MTree_30_60, List.length_append, case9MTree_30_45_len, case9MTree_45_60_len]
private def case9MTree_0_60 : List (List ℕ) := case9MTree_0_30 ++ case9MTree_30_60
private theorem case9MTree_0_60_len : case9MTree_0_60.length = 1919 := by simp only [case9MTree_0_60, List.length_append, case9MTree_0_30_len, case9MTree_30_60_len]

private abbrev case9MRows : List (List ℕ) := case9MTree_0_60
private theorem case9MRows_length : case9MRows.length = 1919 := case9MTree_0_60_len

private theorem case9MTree_1_3_nb (i : ℕ) (h1 : 45 ≤ i) (h2 : i < 135) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 90 then case9NBound_c1 i h1 h else case9NBound_c2 i (by omega) h2

private theorem case9MTree_1_3_mb (i : ℕ) (h1 : 45 ≤ i) (h2 : i < 135) :
    case9MTree_1_3.getD (i - 45) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_1_3
  by_cases h : i < 90
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_1_len]; omega)]; exact case9MRow_bind_c1 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_1_len]; omega), case9MRows_1_len, Nat.sub_sub]
    simpa [show 45 + (90 - 45) = 90 by omega] using case9MRow_bind_c2 i (by omega) h2

private theorem case9MTree_1_3_rk (i : ℕ) (h1 : 45 ≤ i) (h2 : i < 135) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_1_3.getD (i - 45) []) case9NPacked) = true := by
  unfold case9MTree_1_3
  by_cases h : i < 90
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_1_len]; omega)]; exact case9Row_ok_c1 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_1_len]; omega), case9MRows_1_len, Nat.sub_sub]
    simpa [show 45 + (90 - 45) = 90 by omega] using case9Row_ok_c2 i (by omega) h2

private theorem case9MTree_0_3_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 135) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 45 then case9NBound_c0 i h1 h else case9MTree_1_3_nb i (by omega) h2

private theorem case9MTree_0_3_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 135) :
    case9MTree_0_3.getD (i - 0) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_0_3
  by_cases h : i < 45
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_0_len]; omega)]; exact case9MRow_bind_c0 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_0_len]; omega), case9MRows_0_len, Nat.sub_sub]
    simpa [show 0 + (45 - 0) = 45 by omega] using case9MTree_1_3_mb i (by omega) h2

private theorem case9MTree_0_3_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 135) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_0_3.getD (i - 0) []) case9NPacked) = true := by
  unfold case9MTree_0_3
  by_cases h : i < 45
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_0_len]; omega)]; exact case9Row_ok_c0 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_0_len]; omega), case9MRows_0_len, Nat.sub_sub]
    simpa [show 0 + (45 - 0) = 45 by omega] using case9MTree_1_3_rk i (by omega) h2

private theorem case9MTree_3_5_nb (i : ℕ) (h1 : 135 ≤ i) (h2 : i < 225) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 180 then case9NBound_c3 i h1 h else case9NBound_c4 i (by omega) h2

private theorem case9MTree_3_5_mb (i : ℕ) (h1 : 135 ≤ i) (h2 : i < 225) :
    case9MTree_3_5.getD (i - 135) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_3_5
  by_cases h : i < 180
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_3_len]; omega)]; exact case9MRow_bind_c3 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_3_len]; omega), case9MRows_3_len, Nat.sub_sub]
    simpa [show 135 + (180 - 135) = 180 by omega] using case9MRow_bind_c4 i (by omega) h2

private theorem case9MTree_3_5_rk (i : ℕ) (h1 : 135 ≤ i) (h2 : i < 225) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_3_5.getD (i - 135) []) case9NPacked) = true := by
  unfold case9MTree_3_5
  by_cases h : i < 180
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_3_len]; omega)]; exact case9Row_ok_c3 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_3_len]; omega), case9MRows_3_len, Nat.sub_sub]
    simpa [show 135 + (180 - 135) = 180 by omega] using case9Row_ok_c4 i (by omega) h2

private theorem case9MTree_5_7_nb (i : ℕ) (h1 : 225 ≤ i) (h2 : i < 315) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 270 then case9NBound_c5 i h1 h else case9NBound_c6 i (by omega) h2

private theorem case9MTree_5_7_mb (i : ℕ) (h1 : 225 ≤ i) (h2 : i < 315) :
    case9MTree_5_7.getD (i - 225) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_5_7
  by_cases h : i < 270
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_5_len]; omega)]; exact case9MRow_bind_c5 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_5_len]; omega), case9MRows_5_len, Nat.sub_sub]
    simpa [show 225 + (270 - 225) = 270 by omega] using case9MRow_bind_c6 i (by omega) h2

private theorem case9MTree_5_7_rk (i : ℕ) (h1 : 225 ≤ i) (h2 : i < 315) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_5_7.getD (i - 225) []) case9NPacked) = true := by
  unfold case9MTree_5_7
  by_cases h : i < 270
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_5_len]; omega)]; exact case9Row_ok_c5 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_5_len]; omega), case9MRows_5_len, Nat.sub_sub]
    simpa [show 225 + (270 - 225) = 270 by omega] using case9Row_ok_c6 i (by omega) h2

private theorem case9MTree_3_7_nb (i : ℕ) (h1 : 135 ≤ i) (h2 : i < 315) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 225 then case9MTree_3_5_nb i h1 h else case9MTree_5_7_nb i (by omega) h2

private theorem case9MTree_3_7_mb (i : ℕ) (h1 : 135 ≤ i) (h2 : i < 315) :
    case9MTree_3_7.getD (i - 135) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_3_7
  by_cases h : i < 225
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_3_5_len]; omega)]; exact case9MTree_3_5_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_3_5_len]; omega), case9MTree_3_5_len, Nat.sub_sub]
    simpa [show 135 + (225 - 135) = 225 by omega] using case9MTree_5_7_mb i (by omega) h2

private theorem case9MTree_3_7_rk (i : ℕ) (h1 : 135 ≤ i) (h2 : i < 315) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_3_7.getD (i - 135) []) case9NPacked) = true := by
  unfold case9MTree_3_7
  by_cases h : i < 225
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_3_5_len]; omega)]; exact case9MTree_3_5_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_3_5_len]; omega), case9MTree_3_5_len, Nat.sub_sub]
    simpa [show 135 + (225 - 135) = 225 by omega] using case9MTree_5_7_rk i (by omega) h2

private theorem case9MTree_0_7_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 315) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 135 then case9MTree_0_3_nb i h1 h else case9MTree_3_7_nb i (by omega) h2

private theorem case9MTree_0_7_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 315) :
    case9MTree_0_7.getD (i - 0) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_0_7
  by_cases h : i < 135
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_0_3_len]; omega)]; exact case9MTree_0_3_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_0_3_len]; omega), case9MTree_0_3_len, Nat.sub_sub]
    simpa [show 0 + (135 - 0) = 135 by omega] using case9MTree_3_7_mb i (by omega) h2

private theorem case9MTree_0_7_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 315) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_0_7.getD (i - 0) []) case9NPacked) = true := by
  unfold case9MTree_0_7
  by_cases h : i < 135
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_0_3_len]; omega)]; exact case9MTree_0_3_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_0_3_len]; omega), case9MTree_0_3_len, Nat.sub_sub]
    simpa [show 0 + (135 - 0) = 135 by omega] using case9MTree_3_7_rk i (by omega) h2

private theorem case9MTree_7_9_nb (i : ℕ) (h1 : 315 ≤ i) (h2 : i < 405) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 360 then case9NBound_c7 i h1 h else case9NBound_c8 i (by omega) h2

private theorem case9MTree_7_9_mb (i : ℕ) (h1 : 315 ≤ i) (h2 : i < 405) :
    case9MTree_7_9.getD (i - 315) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_7_9
  by_cases h : i < 360
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_7_len]; omega)]; exact case9MRow_bind_c7 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_7_len]; omega), case9MRows_7_len, Nat.sub_sub]
    simpa [show 315 + (360 - 315) = 360 by omega] using case9MRow_bind_c8 i (by omega) h2

private theorem case9MTree_7_9_rk (i : ℕ) (h1 : 315 ≤ i) (h2 : i < 405) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_7_9.getD (i - 315) []) case9NPacked) = true := by
  unfold case9MTree_7_9
  by_cases h : i < 360
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_7_len]; omega)]; exact case9Row_ok_c7 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_7_len]; omega), case9MRows_7_len, Nat.sub_sub]
    simpa [show 315 + (360 - 315) = 360 by omega] using case9Row_ok_c8 i (by omega) h2

private theorem case9MTree_9_11_nb (i : ℕ) (h1 : 405 ≤ i) (h2 : i < 489) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 450 then case9NBound_c9 i h1 h else case9NBound_c10 i (by omega) h2

private theorem case9MTree_9_11_mb (i : ℕ) (h1 : 405 ≤ i) (h2 : i < 489) :
    case9MTree_9_11.getD (i - 405) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_9_11
  by_cases h : i < 450
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_9_len]; omega)]; exact case9MRow_bind_c9 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_9_len]; omega), case9MRows_9_len, Nat.sub_sub]
    simpa [show 405 + (450 - 405) = 450 by omega] using case9MRow_bind_c10 i (by omega) h2

private theorem case9MTree_9_11_rk (i : ℕ) (h1 : 405 ≤ i) (h2 : i < 489) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_9_11.getD (i - 405) []) case9NPacked) = true := by
  unfold case9MTree_9_11
  by_cases h : i < 450
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_9_len]; omega)]; exact case9Row_ok_c9 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_9_len]; omega), case9MRows_9_len, Nat.sub_sub]
    simpa [show 405 + (450 - 405) = 450 by omega] using case9Row_ok_c10 i (by omega) h2

private theorem case9MTree_7_11_nb (i : ℕ) (h1 : 315 ≤ i) (h2 : i < 489) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 405 then case9MTree_7_9_nb i h1 h else case9MTree_9_11_nb i (by omega) h2

private theorem case9MTree_7_11_mb (i : ℕ) (h1 : 315 ≤ i) (h2 : i < 489) :
    case9MTree_7_11.getD (i - 315) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_7_11
  by_cases h : i < 405
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_7_9_len]; omega)]; exact case9MTree_7_9_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_7_9_len]; omega), case9MTree_7_9_len, Nat.sub_sub]
    simpa [show 315 + (405 - 315) = 405 by omega] using case9MTree_9_11_mb i (by omega) h2

private theorem case9MTree_7_11_rk (i : ℕ) (h1 : 315 ≤ i) (h2 : i < 489) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_7_11.getD (i - 315) []) case9NPacked) = true := by
  unfold case9MTree_7_11
  by_cases h : i < 405
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_7_9_len]; omega)]; exact case9MTree_7_9_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_7_9_len]; omega), case9MTree_7_9_len, Nat.sub_sub]
    simpa [show 315 + (405 - 315) = 405 by omega] using case9MTree_9_11_rk i (by omega) h2

private theorem case9MTree_11_13_nb (i : ℕ) (h1 : 489 ≤ i) (h2 : i < 528) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 510 then case9NBound_c11 i h1 h else case9NBound_c12 i (by omega) h2

private theorem case9MTree_11_13_mb (i : ℕ) (h1 : 489 ≤ i) (h2 : i < 528) :
    case9MTree_11_13.getD (i - 489) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_11_13
  by_cases h : i < 510
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_11_len]; omega)]; exact case9MRow_bind_c11 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_11_len]; omega), case9MRows_11_len, Nat.sub_sub]
    simpa [show 489 + (510 - 489) = 510 by omega] using case9MRow_bind_c12 i (by omega) h2

private theorem case9MTree_11_13_rk (i : ℕ) (h1 : 489 ≤ i) (h2 : i < 528) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_11_13.getD (i - 489) []) case9NPacked) = true := by
  unfold case9MTree_11_13
  by_cases h : i < 510
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_11_len]; omega)]; exact case9Row_ok_c11 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_11_len]; omega), case9MRows_11_len, Nat.sub_sub]
    simpa [show 489 + (510 - 489) = 510 by omega] using case9Row_ok_c12 i (by omega) h2

private theorem case9MTree_13_15_nb (i : ℕ) (h1 : 528 ≤ i) (h2 : i < 618) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 573 then case9NBound_c13 i h1 h else case9NBound_c14 i (by omega) h2

private theorem case9MTree_13_15_mb (i : ℕ) (h1 : 528 ≤ i) (h2 : i < 618) :
    case9MTree_13_15.getD (i - 528) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_13_15
  by_cases h : i < 573
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_13_len]; omega)]; exact case9MRow_bind_c13 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_13_len]; omega), case9MRows_13_len, Nat.sub_sub]
    simpa [show 528 + (573 - 528) = 573 by omega] using case9MRow_bind_c14 i (by omega) h2

private theorem case9MTree_13_15_rk (i : ℕ) (h1 : 528 ≤ i) (h2 : i < 618) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_13_15.getD (i - 528) []) case9NPacked) = true := by
  unfold case9MTree_13_15
  by_cases h : i < 573
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_13_len]; omega)]; exact case9Row_ok_c13 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_13_len]; omega), case9MRows_13_len, Nat.sub_sub]
    simpa [show 528 + (573 - 528) = 573 by omega] using case9Row_ok_c14 i (by omega) h2

private theorem case9MTree_11_15_nb (i : ℕ) (h1 : 489 ≤ i) (h2 : i < 618) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 528 then case9MTree_11_13_nb i h1 h else case9MTree_13_15_nb i (by omega) h2

private theorem case9MTree_11_15_mb (i : ℕ) (h1 : 489 ≤ i) (h2 : i < 618) :
    case9MTree_11_15.getD (i - 489) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_11_15
  by_cases h : i < 528
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_11_13_len]; omega)]; exact case9MTree_11_13_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_11_13_len]; omega), case9MTree_11_13_len, Nat.sub_sub]
    simpa [show 489 + (528 - 489) = 528 by omega] using case9MTree_13_15_mb i (by omega) h2

private theorem case9MTree_11_15_rk (i : ℕ) (h1 : 489 ≤ i) (h2 : i < 618) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_11_15.getD (i - 489) []) case9NPacked) = true := by
  unfold case9MTree_11_15
  by_cases h : i < 528
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_11_13_len]; omega)]; exact case9MTree_11_13_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_11_13_len]; omega), case9MTree_11_13_len, Nat.sub_sub]
    simpa [show 489 + (528 - 489) = 528 by omega] using case9MTree_13_15_rk i (by omega) h2

private theorem case9MTree_7_15_nb (i : ℕ) (h1 : 315 ≤ i) (h2 : i < 618) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 489 then case9MTree_7_11_nb i h1 h else case9MTree_11_15_nb i (by omega) h2

private theorem case9MTree_7_15_mb (i : ℕ) (h1 : 315 ≤ i) (h2 : i < 618) :
    case9MTree_7_15.getD (i - 315) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_7_15
  by_cases h : i < 489
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_7_11_len]; omega)]; exact case9MTree_7_11_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_7_11_len]; omega), case9MTree_7_11_len, Nat.sub_sub]
    simpa [show 315 + (489 - 315) = 489 by omega] using case9MTree_11_15_mb i (by omega) h2

private theorem case9MTree_7_15_rk (i : ℕ) (h1 : 315 ≤ i) (h2 : i < 618) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_7_15.getD (i - 315) []) case9NPacked) = true := by
  unfold case9MTree_7_15
  by_cases h : i < 489
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_7_11_len]; omega)]; exact case9MTree_7_11_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_7_11_len]; omega), case9MTree_7_11_len, Nat.sub_sub]
    simpa [show 315 + (489 - 315) = 489 by omega] using case9MTree_11_15_rk i (by omega) h2

private theorem case9MTree_0_15_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 618) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 315 then case9MTree_0_7_nb i h1 h else case9MTree_7_15_nb i (by omega) h2

private theorem case9MTree_0_15_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 618) :
    case9MTree_0_15.getD (i - 0) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_0_15
  by_cases h : i < 315
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_0_7_len]; omega)]; exact case9MTree_0_7_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_0_7_len]; omega), case9MTree_0_7_len, Nat.sub_sub]
    simpa [show 0 + (315 - 0) = 315 by omega] using case9MTree_7_15_mb i (by omega) h2

private theorem case9MTree_0_15_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 618) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_0_15.getD (i - 0) []) case9NPacked) = true := by
  unfold case9MTree_0_15
  by_cases h : i < 315
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_0_7_len]; omega)]; exact case9MTree_0_7_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_0_7_len]; omega), case9MTree_0_7_len, Nat.sub_sub]
    simpa [show 0 + (315 - 0) = 315 by omega] using case9MTree_7_15_rk i (by omega) h2

private theorem case9MTree_16_18_nb (i : ℕ) (h1 : 647 ≤ i) (h2 : i < 686) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 667 then case9NBound_c16 i h1 h else case9NBound_c17 i (by omega) h2

private theorem case9MTree_16_18_mb (i : ℕ) (h1 : 647 ≤ i) (h2 : i < 686) :
    case9MTree_16_18.getD (i - 647) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_16_18
  by_cases h : i < 667
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_16_len]; omega)]; exact case9MRow_bind_c16 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_16_len]; omega), case9MRows_16_len, Nat.sub_sub]
    simpa [show 647 + (667 - 647) = 667 by omega] using case9MRow_bind_c17 i (by omega) h2

private theorem case9MTree_16_18_rk (i : ℕ) (h1 : 647 ≤ i) (h2 : i < 686) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_16_18.getD (i - 647) []) case9NPacked) = true := by
  unfold case9MTree_16_18
  by_cases h : i < 667
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_16_len]; omega)]; exact case9Row_ok_c16 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_16_len]; omega), case9MRows_16_len, Nat.sub_sub]
    simpa [show 647 + (667 - 647) = 667 by omega] using case9Row_ok_c17 i (by omega) h2

private theorem case9MTree_15_18_nb (i : ℕ) (h1 : 618 ≤ i) (h2 : i < 686) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 647 then case9NBound_c15 i h1 h else case9MTree_16_18_nb i (by omega) h2

private theorem case9MTree_15_18_mb (i : ℕ) (h1 : 618 ≤ i) (h2 : i < 686) :
    case9MTree_15_18.getD (i - 618) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_15_18
  by_cases h : i < 647
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_15_len]; omega)]; exact case9MRow_bind_c15 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_15_len]; omega), case9MRows_15_len, Nat.sub_sub]
    simpa [show 618 + (647 - 618) = 647 by omega] using case9MTree_16_18_mb i (by omega) h2

private theorem case9MTree_15_18_rk (i : ℕ) (h1 : 618 ≤ i) (h2 : i < 686) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_15_18.getD (i - 618) []) case9NPacked) = true := by
  unfold case9MTree_15_18
  by_cases h : i < 647
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_15_len]; omega)]; exact case9Row_ok_c15 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_15_len]; omega), case9MRows_15_len, Nat.sub_sub]
    simpa [show 618 + (647 - 618) = 647 by omega] using case9MTree_16_18_rk i (by omega) h2

private theorem case9MTree_18_20_nb (i : ℕ) (h1 : 686 ≤ i) (h2 : i < 776) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 731 then case9NBound_c18 i h1 h else case9NBound_c19 i (by omega) h2

private theorem case9MTree_18_20_mb (i : ℕ) (h1 : 686 ≤ i) (h2 : i < 776) :
    case9MTree_18_20.getD (i - 686) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_18_20
  by_cases h : i < 731
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_18_len]; omega)]; exact case9MRow_bind_c18 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_18_len]; omega), case9MRows_18_len, Nat.sub_sub]
    simpa [show 686 + (731 - 686) = 731 by omega] using case9MRow_bind_c19 i (by omega) h2

private theorem case9MTree_18_20_rk (i : ℕ) (h1 : 686 ≤ i) (h2 : i < 776) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_18_20.getD (i - 686) []) case9NPacked) = true := by
  unfold case9MTree_18_20
  by_cases h : i < 731
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_18_len]; omega)]; exact case9Row_ok_c18 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_18_len]; omega), case9MRows_18_len, Nat.sub_sub]
    simpa [show 686 + (731 - 686) = 731 by omega] using case9Row_ok_c19 i (by omega) h2

private theorem case9MTree_20_22_nb (i : ℕ) (h1 : 776 ≤ i) (h2 : i < 815) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 797 then case9NBound_c20 i h1 h else case9NBound_c21 i (by omega) h2

private theorem case9MTree_20_22_mb (i : ℕ) (h1 : 776 ≤ i) (h2 : i < 815) :
    case9MTree_20_22.getD (i - 776) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_20_22
  by_cases h : i < 797
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_20_len]; omega)]; exact case9MRow_bind_c20 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_20_len]; omega), case9MRows_20_len, Nat.sub_sub]
    simpa [show 776 + (797 - 776) = 797 by omega] using case9MRow_bind_c21 i (by omega) h2

private theorem case9MTree_20_22_rk (i : ℕ) (h1 : 776 ≤ i) (h2 : i < 815) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_20_22.getD (i - 776) []) case9NPacked) = true := by
  unfold case9MTree_20_22
  by_cases h : i < 797
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_20_len]; omega)]; exact case9Row_ok_c20 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_20_len]; omega), case9MRows_20_len, Nat.sub_sub]
    simpa [show 776 + (797 - 776) = 797 by omega] using case9Row_ok_c21 i (by omega) h2

private theorem case9MTree_18_22_nb (i : ℕ) (h1 : 686 ≤ i) (h2 : i < 815) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 776 then case9MTree_18_20_nb i h1 h else case9MTree_20_22_nb i (by omega) h2

private theorem case9MTree_18_22_mb (i : ℕ) (h1 : 686 ≤ i) (h2 : i < 815) :
    case9MTree_18_22.getD (i - 686) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_18_22
  by_cases h : i < 776
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_18_20_len]; omega)]; exact case9MTree_18_20_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_18_20_len]; omega), case9MTree_18_20_len, Nat.sub_sub]
    simpa [show 686 + (776 - 686) = 776 by omega] using case9MTree_20_22_mb i (by omega) h2

private theorem case9MTree_18_22_rk (i : ℕ) (h1 : 686 ≤ i) (h2 : i < 815) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_18_22.getD (i - 686) []) case9NPacked) = true := by
  unfold case9MTree_18_22
  by_cases h : i < 776
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_18_20_len]; omega)]; exact case9MTree_18_20_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_18_20_len]; omega), case9MTree_18_20_len, Nat.sub_sub]
    simpa [show 686 + (776 - 686) = 776 by omega] using case9MTree_20_22_rk i (by omega) h2

private theorem case9MTree_15_22_nb (i : ℕ) (h1 : 618 ≤ i) (h2 : i < 815) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 686 then case9MTree_15_18_nb i h1 h else case9MTree_18_22_nb i (by omega) h2

private theorem case9MTree_15_22_mb (i : ℕ) (h1 : 618 ≤ i) (h2 : i < 815) :
    case9MTree_15_22.getD (i - 618) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_15_22
  by_cases h : i < 686
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_15_18_len]; omega)]; exact case9MTree_15_18_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_15_18_len]; omega), case9MTree_15_18_len, Nat.sub_sub]
    simpa [show 618 + (686 - 618) = 686 by omega] using case9MTree_18_22_mb i (by omega) h2

private theorem case9MTree_15_22_rk (i : ℕ) (h1 : 618 ≤ i) (h2 : i < 815) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_15_22.getD (i - 618) []) case9NPacked) = true := by
  unfold case9MTree_15_22
  by_cases h : i < 686
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_15_18_len]; omega)]; exact case9MTree_15_18_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_15_18_len]; omega), case9MTree_15_18_len, Nat.sub_sub]
    simpa [show 618 + (686 - 618) = 686 by omega] using case9MTree_18_22_rk i (by omega) h2

private theorem case9MTree_22_24_nb (i : ℕ) (h1 : 815 ≤ i) (h2 : i < 891) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 860 then case9NBound_c22 i h1 h else case9NBound_c23 i (by omega) h2

private theorem case9MTree_22_24_mb (i : ℕ) (h1 : 815 ≤ i) (h2 : i < 891) :
    case9MTree_22_24.getD (i - 815) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_22_24
  by_cases h : i < 860
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_22_len]; omega)]; exact case9MRow_bind_c22 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_22_len]; omega), case9MRows_22_len, Nat.sub_sub]
    simpa [show 815 + (860 - 815) = 860 by omega] using case9MRow_bind_c23 i (by omega) h2

private theorem case9MTree_22_24_rk (i : ℕ) (h1 : 815 ≤ i) (h2 : i < 891) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_22_24.getD (i - 815) []) case9NPacked) = true := by
  unfold case9MTree_22_24
  by_cases h : i < 860
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_22_len]; omega)]; exact case9Row_ok_c22 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_22_len]; omega), case9MRows_22_len, Nat.sub_sub]
    simpa [show 815 + (860 - 815) = 860 by omega] using case9Row_ok_c23 i (by omega) h2

private theorem case9MTree_24_26_nb (i : ℕ) (h1 : 891 ≤ i) (h2 : i < 931) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 912 then case9NBound_c24 i h1 h else case9NBound_c25 i (by omega) h2

private theorem case9MTree_24_26_mb (i : ℕ) (h1 : 891 ≤ i) (h2 : i < 931) :
    case9MTree_24_26.getD (i - 891) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_24_26
  by_cases h : i < 912
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_24_len]; omega)]; exact case9MRow_bind_c24 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_24_len]; omega), case9MRows_24_len, Nat.sub_sub]
    simpa [show 891 + (912 - 891) = 912 by omega] using case9MRow_bind_c25 i (by omega) h2

private theorem case9MTree_24_26_rk (i : ℕ) (h1 : 891 ≤ i) (h2 : i < 931) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_24_26.getD (i - 891) []) case9NPacked) = true := by
  unfold case9MTree_24_26
  by_cases h : i < 912
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_24_len]; omega)]; exact case9Row_ok_c24 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_24_len]; omega), case9MRows_24_len, Nat.sub_sub]
    simpa [show 891 + (912 - 891) = 912 by omega] using case9Row_ok_c25 i (by omega) h2

private theorem case9MTree_22_26_nb (i : ℕ) (h1 : 815 ≤ i) (h2 : i < 931) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 891 then case9MTree_22_24_nb i h1 h else case9MTree_24_26_nb i (by omega) h2

private theorem case9MTree_22_26_mb (i : ℕ) (h1 : 815 ≤ i) (h2 : i < 931) :
    case9MTree_22_26.getD (i - 815) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_22_26
  by_cases h : i < 891
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_22_24_len]; omega)]; exact case9MTree_22_24_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_22_24_len]; omega), case9MTree_22_24_len, Nat.sub_sub]
    simpa [show 815 + (891 - 815) = 891 by omega] using case9MTree_24_26_mb i (by omega) h2

private theorem case9MTree_22_26_rk (i : ℕ) (h1 : 815 ≤ i) (h2 : i < 931) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_22_26.getD (i - 815) []) case9NPacked) = true := by
  unfold case9MTree_22_26
  by_cases h : i < 891
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_22_24_len]; omega)]; exact case9MTree_22_24_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_22_24_len]; omega), case9MTree_22_24_len, Nat.sub_sub]
    simpa [show 815 + (891 - 815) = 891 by omega] using case9MTree_24_26_rk i (by omega) h2

private theorem case9MTree_26_28_nb (i : ℕ) (h1 : 931 ≤ i) (h2 : i < 992) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 971 then case9NBound_c26 i h1 h else case9NBound_c27 i (by omega) h2

private theorem case9MTree_26_28_mb (i : ℕ) (h1 : 931 ≤ i) (h2 : i < 992) :
    case9MTree_26_28.getD (i - 931) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_26_28
  by_cases h : i < 971
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_26_len]; omega)]; exact case9MRow_bind_c26 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_26_len]; omega), case9MRows_26_len, Nat.sub_sub]
    simpa [show 931 + (971 - 931) = 971 by omega] using case9MRow_bind_c27 i (by omega) h2

private theorem case9MTree_26_28_rk (i : ℕ) (h1 : 931 ≤ i) (h2 : i < 992) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_26_28.getD (i - 931) []) case9NPacked) = true := by
  unfold case9MTree_26_28
  by_cases h : i < 971
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_26_len]; omega)]; exact case9Row_ok_c26 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_26_len]; omega), case9MRows_26_len, Nat.sub_sub]
    simpa [show 931 + (971 - 931) = 971 by omega] using case9Row_ok_c27 i (by omega) h2

private theorem case9MTree_28_30_nb (i : ℕ) (h1 : 992 ≤ i) (h2 : i < 1047) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1014 then case9NBound_c28 i h1 h else case9NBound_c29 i (by omega) h2

private theorem case9MTree_28_30_mb (i : ℕ) (h1 : 992 ≤ i) (h2 : i < 1047) :
    case9MTree_28_30.getD (i - 992) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_28_30
  by_cases h : i < 1014
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_28_len]; omega)]; exact case9MRow_bind_c28 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_28_len]; omega), case9MRows_28_len, Nat.sub_sub]
    simpa [show 992 + (1014 - 992) = 1014 by omega] using case9MRow_bind_c29 i (by omega) h2

private theorem case9MTree_28_30_rk (i : ℕ) (h1 : 992 ≤ i) (h2 : i < 1047) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_28_30.getD (i - 992) []) case9NPacked) = true := by
  unfold case9MTree_28_30
  by_cases h : i < 1014
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_28_len]; omega)]; exact case9Row_ok_c28 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_28_len]; omega), case9MRows_28_len, Nat.sub_sub]
    simpa [show 992 + (1014 - 992) = 1014 by omega] using case9Row_ok_c29 i (by omega) h2

private theorem case9MTree_26_30_nb (i : ℕ) (h1 : 931 ≤ i) (h2 : i < 1047) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 992 then case9MTree_26_28_nb i h1 h else case9MTree_28_30_nb i (by omega) h2

private theorem case9MTree_26_30_mb (i : ℕ) (h1 : 931 ≤ i) (h2 : i < 1047) :
    case9MTree_26_30.getD (i - 931) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_26_30
  by_cases h : i < 992
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_26_28_len]; omega)]; exact case9MTree_26_28_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_26_28_len]; omega), case9MTree_26_28_len, Nat.sub_sub]
    simpa [show 931 + (992 - 931) = 992 by omega] using case9MTree_28_30_mb i (by omega) h2

private theorem case9MTree_26_30_rk (i : ℕ) (h1 : 931 ≤ i) (h2 : i < 1047) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_26_30.getD (i - 931) []) case9NPacked) = true := by
  unfold case9MTree_26_30
  by_cases h : i < 992
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_26_28_len]; omega)]; exact case9MTree_26_28_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_26_28_len]; omega), case9MTree_26_28_len, Nat.sub_sub]
    simpa [show 931 + (992 - 931) = 992 by omega] using case9MTree_28_30_rk i (by omega) h2

private theorem case9MTree_22_30_nb (i : ℕ) (h1 : 815 ≤ i) (h2 : i < 1047) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 931 then case9MTree_22_26_nb i h1 h else case9MTree_26_30_nb i (by omega) h2

private theorem case9MTree_22_30_mb (i : ℕ) (h1 : 815 ≤ i) (h2 : i < 1047) :
    case9MTree_22_30.getD (i - 815) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_22_30
  by_cases h : i < 931
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_22_26_len]; omega)]; exact case9MTree_22_26_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_22_26_len]; omega), case9MTree_22_26_len, Nat.sub_sub]
    simpa [show 815 + (931 - 815) = 931 by omega] using case9MTree_26_30_mb i (by omega) h2

private theorem case9MTree_22_30_rk (i : ℕ) (h1 : 815 ≤ i) (h2 : i < 1047) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_22_30.getD (i - 815) []) case9NPacked) = true := by
  unfold case9MTree_22_30
  by_cases h : i < 931
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_22_26_len]; omega)]; exact case9MTree_22_26_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_22_26_len]; omega), case9MTree_22_26_len, Nat.sub_sub]
    simpa [show 815 + (931 - 815) = 931 by omega] using case9MTree_26_30_rk i (by omega) h2

private theorem case9MTree_15_30_nb (i : ℕ) (h1 : 618 ≤ i) (h2 : i < 1047) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 815 then case9MTree_15_22_nb i h1 h else case9MTree_22_30_nb i (by omega) h2

private theorem case9MTree_15_30_mb (i : ℕ) (h1 : 618 ≤ i) (h2 : i < 1047) :
    case9MTree_15_30.getD (i - 618) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_15_30
  by_cases h : i < 815
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_15_22_len]; omega)]; exact case9MTree_15_22_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_15_22_len]; omega), case9MTree_15_22_len, Nat.sub_sub]
    simpa [show 618 + (815 - 618) = 815 by omega] using case9MTree_22_30_mb i (by omega) h2

private theorem case9MTree_15_30_rk (i : ℕ) (h1 : 618 ≤ i) (h2 : i < 1047) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_15_30.getD (i - 618) []) case9NPacked) = true := by
  unfold case9MTree_15_30
  by_cases h : i < 815
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_15_22_len]; omega)]; exact case9MTree_15_22_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_15_22_len]; omega), case9MTree_15_22_len, Nat.sub_sub]
    simpa [show 618 + (815 - 618) = 815 by omega] using case9MTree_22_30_rk i (by omega) h2

private theorem case9MTree_0_30_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1047) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 618 then case9MTree_0_15_nb i h1 h else case9MTree_15_30_nb i (by omega) h2

private theorem case9MTree_0_30_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1047) :
    case9MTree_0_30.getD (i - 0) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_0_30
  by_cases h : i < 618
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_0_15_len]; omega)]; exact case9MTree_0_15_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_0_15_len]; omega), case9MTree_0_15_len, Nat.sub_sub]
    simpa [show 0 + (618 - 0) = 618 by omega] using case9MTree_15_30_mb i (by omega) h2

private theorem case9MTree_0_30_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1047) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_0_30.getD (i - 0) []) case9NPacked) = true := by
  unfold case9MTree_0_30
  by_cases h : i < 618
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_0_15_len]; omega)]; exact case9MTree_0_15_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_0_15_len]; omega), case9MTree_0_15_len, Nat.sub_sub]
    simpa [show 0 + (618 - 0) = 618 by omega] using case9MTree_15_30_rk i (by omega) h2

private theorem case9MTree_31_33_nb (i : ℕ) (h1 : 1075 ≤ i) (h2 : i < 1129) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1099 then case9NBound_c31 i h1 h else case9NBound_c32 i (by omega) h2

private theorem case9MTree_31_33_mb (i : ℕ) (h1 : 1075 ≤ i) (h2 : i < 1129) :
    case9MTree_31_33.getD (i - 1075) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_31_33
  by_cases h : i < 1099
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_31_len]; omega)]; exact case9MRow_bind_c31 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_31_len]; omega), case9MRows_31_len, Nat.sub_sub]
    simpa [show 1075 + (1099 - 1075) = 1099 by omega] using case9MRow_bind_c32 i (by omega) h2

private theorem case9MTree_31_33_rk (i : ℕ) (h1 : 1075 ≤ i) (h2 : i < 1129) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_31_33.getD (i - 1075) []) case9NPacked) = true := by
  unfold case9MTree_31_33
  by_cases h : i < 1099
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_31_len]; omega)]; exact case9Row_ok_c31 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_31_len]; omega), case9MRows_31_len, Nat.sub_sub]
    simpa [show 1075 + (1099 - 1075) = 1099 by omega] using case9Row_ok_c32 i (by omega) h2

private theorem case9MTree_30_33_nb (i : ℕ) (h1 : 1047 ≤ i) (h2 : i < 1129) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1075 then case9NBound_c30 i h1 h else case9MTree_31_33_nb i (by omega) h2

private theorem case9MTree_30_33_mb (i : ℕ) (h1 : 1047 ≤ i) (h2 : i < 1129) :
    case9MTree_30_33.getD (i - 1047) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_30_33
  by_cases h : i < 1075
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_30_len]; omega)]; exact case9MRow_bind_c30 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_30_len]; omega), case9MRows_30_len, Nat.sub_sub]
    simpa [show 1047 + (1075 - 1047) = 1075 by omega] using case9MTree_31_33_mb i (by omega) h2

private theorem case9MTree_30_33_rk (i : ℕ) (h1 : 1047 ≤ i) (h2 : i < 1129) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_30_33.getD (i - 1047) []) case9NPacked) = true := by
  unfold case9MTree_30_33
  by_cases h : i < 1075
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_30_len]; omega)]; exact case9Row_ok_c30 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_30_len]; omega), case9MRows_30_len, Nat.sub_sub]
    simpa [show 1047 + (1075 - 1047) = 1075 by omega] using case9MTree_31_33_rk i (by omega) h2

private theorem case9MTree_33_35_nb (i : ℕ) (h1 : 1129 ≤ i) (h2 : i < 1205) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1160 then case9NBound_c33 i h1 h else case9NBound_c34 i (by omega) h2

private theorem case9MTree_33_35_mb (i : ℕ) (h1 : 1129 ≤ i) (h2 : i < 1205) :
    case9MTree_33_35.getD (i - 1129) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_33_35
  by_cases h : i < 1160
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_33_len]; omega)]; exact case9MRow_bind_c33 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_33_len]; omega), case9MRows_33_len, Nat.sub_sub]
    simpa [show 1129 + (1160 - 1129) = 1160 by omega] using case9MRow_bind_c34 i (by omega) h2

private theorem case9MTree_33_35_rk (i : ℕ) (h1 : 1129 ≤ i) (h2 : i < 1205) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_33_35.getD (i - 1129) []) case9NPacked) = true := by
  unfold case9MTree_33_35
  by_cases h : i < 1160
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_33_len]; omega)]; exact case9Row_ok_c33 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_33_len]; omega), case9MRows_33_len, Nat.sub_sub]
    simpa [show 1129 + (1160 - 1129) = 1160 by omega] using case9Row_ok_c34 i (by omega) h2

private theorem case9MTree_35_37_nb (i : ℕ) (h1 : 1205 ≤ i) (h2 : i < 1260) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1239 then case9NBound_c35 i h1 h else case9NBound_c36 i (by omega) h2

private theorem case9MTree_35_37_mb (i : ℕ) (h1 : 1205 ≤ i) (h2 : i < 1260) :
    case9MTree_35_37.getD (i - 1205) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_35_37
  by_cases h : i < 1239
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_35_len]; omega)]; exact case9MRow_bind_c35 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_35_len]; omega), case9MRows_35_len, Nat.sub_sub]
    simpa [show 1205 + (1239 - 1205) = 1239 by omega] using case9MRow_bind_c36 i (by omega) h2

private theorem case9MTree_35_37_rk (i : ℕ) (h1 : 1205 ≤ i) (h2 : i < 1260) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_35_37.getD (i - 1205) []) case9NPacked) = true := by
  unfold case9MTree_35_37
  by_cases h : i < 1239
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_35_len]; omega)]; exact case9Row_ok_c35 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_35_len]; omega), case9MRows_35_len, Nat.sub_sub]
    simpa [show 1205 + (1239 - 1205) = 1239 by omega] using case9Row_ok_c36 i (by omega) h2

private theorem case9MTree_33_37_nb (i : ℕ) (h1 : 1129 ≤ i) (h2 : i < 1260) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1205 then case9MTree_33_35_nb i h1 h else case9MTree_35_37_nb i (by omega) h2

private theorem case9MTree_33_37_mb (i : ℕ) (h1 : 1129 ≤ i) (h2 : i < 1260) :
    case9MTree_33_37.getD (i - 1129) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_33_37
  by_cases h : i < 1205
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_33_35_len]; omega)]; exact case9MTree_33_35_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_33_35_len]; omega), case9MTree_33_35_len, Nat.sub_sub]
    simpa [show 1129 + (1205 - 1129) = 1205 by omega] using case9MTree_35_37_mb i (by omega) h2

private theorem case9MTree_33_37_rk (i : ℕ) (h1 : 1129 ≤ i) (h2 : i < 1260) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_33_37.getD (i - 1129) []) case9NPacked) = true := by
  unfold case9MTree_33_37
  by_cases h : i < 1205
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_33_35_len]; omega)]; exact case9MTree_33_35_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_33_35_len]; omega), case9MTree_33_35_len, Nat.sub_sub]
    simpa [show 1129 + (1205 - 1129) = 1205 by omega] using case9MTree_35_37_rk i (by omega) h2

private theorem case9MTree_30_37_nb (i : ℕ) (h1 : 1047 ≤ i) (h2 : i < 1260) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1129 then case9MTree_30_33_nb i h1 h else case9MTree_33_37_nb i (by omega) h2

private theorem case9MTree_30_37_mb (i : ℕ) (h1 : 1047 ≤ i) (h2 : i < 1260) :
    case9MTree_30_37.getD (i - 1047) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_30_37
  by_cases h : i < 1129
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_30_33_len]; omega)]; exact case9MTree_30_33_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_30_33_len]; omega), case9MTree_30_33_len, Nat.sub_sub]
    simpa [show 1047 + (1129 - 1047) = 1129 by omega] using case9MTree_33_37_mb i (by omega) h2

private theorem case9MTree_30_37_rk (i : ℕ) (h1 : 1047 ≤ i) (h2 : i < 1260) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_30_37.getD (i - 1047) []) case9NPacked) = true := by
  unfold case9MTree_30_37
  by_cases h : i < 1129
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_30_33_len]; omega)]; exact case9MTree_30_33_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_30_33_len]; omega), case9MTree_30_33_len, Nat.sub_sub]
    simpa [show 1047 + (1129 - 1047) = 1129 by omega] using case9MTree_33_37_rk i (by omega) h2

private theorem case9MTree_37_39_nb (i : ℕ) (h1 : 1260 ≤ i) (h2 : i < 1323) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1278 then case9NBound_c37 i h1 h else case9NBound_c38 i (by omega) h2

private theorem case9MTree_37_39_mb (i : ℕ) (h1 : 1260 ≤ i) (h2 : i < 1323) :
    case9MTree_37_39.getD (i - 1260) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_37_39
  by_cases h : i < 1278
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_37_len]; omega)]; exact case9MRow_bind_c37 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_37_len]; omega), case9MRows_37_len, Nat.sub_sub]
    simpa [show 1260 + (1278 - 1260) = 1278 by omega] using case9MRow_bind_c38 i (by omega) h2

private theorem case9MTree_37_39_rk (i : ℕ) (h1 : 1260 ≤ i) (h2 : i < 1323) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_37_39.getD (i - 1260) []) case9NPacked) = true := by
  unfold case9MTree_37_39
  by_cases h : i < 1278
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_37_len]; omega)]; exact case9Row_ok_c37 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_37_len]; omega), case9MRows_37_len, Nat.sub_sub]
    simpa [show 1260 + (1278 - 1260) = 1278 by omega] using case9Row_ok_c38 i (by omega) h2

private theorem case9MTree_39_41_nb (i : ℕ) (h1 : 1323 ≤ i) (h2 : i < 1397) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1368 then case9NBound_c39 i h1 h else case9NBound_c40 i (by omega) h2

private theorem case9MTree_39_41_mb (i : ℕ) (h1 : 1323 ≤ i) (h2 : i < 1397) :
    case9MTree_39_41.getD (i - 1323) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_39_41
  by_cases h : i < 1368
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_39_len]; omega)]; exact case9MRow_bind_c39 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_39_len]; omega), case9MRows_39_len, Nat.sub_sub]
    simpa [show 1323 + (1368 - 1323) = 1368 by omega] using case9MRow_bind_c40 i (by omega) h2

private theorem case9MTree_39_41_rk (i : ℕ) (h1 : 1323 ≤ i) (h2 : i < 1397) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_39_41.getD (i - 1323) []) case9NPacked) = true := by
  unfold case9MTree_39_41
  by_cases h : i < 1368
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_39_len]; omega)]; exact case9Row_ok_c39 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_39_len]; omega), case9MRows_39_len, Nat.sub_sub]
    simpa [show 1323 + (1368 - 1323) = 1368 by omega] using case9Row_ok_c40 i (by omega) h2

private theorem case9MTree_37_41_nb (i : ℕ) (h1 : 1260 ≤ i) (h2 : i < 1397) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1323 then case9MTree_37_39_nb i h1 h else case9MTree_39_41_nb i (by omega) h2

private theorem case9MTree_37_41_mb (i : ℕ) (h1 : 1260 ≤ i) (h2 : i < 1397) :
    case9MTree_37_41.getD (i - 1260) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_37_41
  by_cases h : i < 1323
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_37_39_len]; omega)]; exact case9MTree_37_39_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_37_39_len]; omega), case9MTree_37_39_len, Nat.sub_sub]
    simpa [show 1260 + (1323 - 1260) = 1323 by omega] using case9MTree_39_41_mb i (by omega) h2

private theorem case9MTree_37_41_rk (i : ℕ) (h1 : 1260 ≤ i) (h2 : i < 1397) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_37_41.getD (i - 1260) []) case9NPacked) = true := by
  unfold case9MTree_37_41
  by_cases h : i < 1323
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_37_39_len]; omega)]; exact case9MTree_37_39_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_37_39_len]; omega), case9MTree_37_39_len, Nat.sub_sub]
    simpa [show 1260 + (1323 - 1260) = 1323 by omega] using case9MTree_39_41_rk i (by omega) h2

private theorem case9MTree_41_43_nb (i : ℕ) (h1 : 1397 ≤ i) (h2 : i < 1436) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1417 then case9NBound_c41 i h1 h else case9NBound_c42 i (by omega) h2

private theorem case9MTree_41_43_mb (i : ℕ) (h1 : 1397 ≤ i) (h2 : i < 1436) :
    case9MTree_41_43.getD (i - 1397) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_41_43
  by_cases h : i < 1417
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_41_len]; omega)]; exact case9MRow_bind_c41 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_41_len]; omega), case9MRows_41_len, Nat.sub_sub]
    simpa [show 1397 + (1417 - 1397) = 1417 by omega] using case9MRow_bind_c42 i (by omega) h2

private theorem case9MTree_41_43_rk (i : ℕ) (h1 : 1397 ≤ i) (h2 : i < 1436) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_41_43.getD (i - 1397) []) case9NPacked) = true := by
  unfold case9MTree_41_43
  by_cases h : i < 1417
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_41_len]; omega)]; exact case9Row_ok_c41 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_41_len]; omega), case9MRows_41_len, Nat.sub_sub]
    simpa [show 1397 + (1417 - 1397) = 1417 by omega] using case9Row_ok_c42 i (by omega) h2

private theorem case9MTree_43_45_nb (i : ℕ) (h1 : 1436 ≤ i) (h2 : i < 1526) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1481 then case9NBound_c43 i h1 h else case9NBound_c44 i (by omega) h2

private theorem case9MTree_43_45_mb (i : ℕ) (h1 : 1436 ≤ i) (h2 : i < 1526) :
    case9MTree_43_45.getD (i - 1436) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_43_45
  by_cases h : i < 1481
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_43_len]; omega)]; exact case9MRow_bind_c43 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_43_len]; omega), case9MRows_43_len, Nat.sub_sub]
    simpa [show 1436 + (1481 - 1436) = 1481 by omega] using case9MRow_bind_c44 i (by omega) h2

private theorem case9MTree_43_45_rk (i : ℕ) (h1 : 1436 ≤ i) (h2 : i < 1526) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_43_45.getD (i - 1436) []) case9NPacked) = true := by
  unfold case9MTree_43_45
  by_cases h : i < 1481
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_43_len]; omega)]; exact case9Row_ok_c43 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_43_len]; omega), case9MRows_43_len, Nat.sub_sub]
    simpa [show 1436 + (1481 - 1436) = 1481 by omega] using case9Row_ok_c44 i (by omega) h2

private theorem case9MTree_41_45_nb (i : ℕ) (h1 : 1397 ≤ i) (h2 : i < 1526) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1436 then case9MTree_41_43_nb i h1 h else case9MTree_43_45_nb i (by omega) h2

private theorem case9MTree_41_45_mb (i : ℕ) (h1 : 1397 ≤ i) (h2 : i < 1526) :
    case9MTree_41_45.getD (i - 1397) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_41_45
  by_cases h : i < 1436
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_41_43_len]; omega)]; exact case9MTree_41_43_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_41_43_len]; omega), case9MTree_41_43_len, Nat.sub_sub]
    simpa [show 1397 + (1436 - 1397) = 1436 by omega] using case9MTree_43_45_mb i (by omega) h2

private theorem case9MTree_41_45_rk (i : ℕ) (h1 : 1397 ≤ i) (h2 : i < 1526) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_41_45.getD (i - 1397) []) case9NPacked) = true := by
  unfold case9MTree_41_45
  by_cases h : i < 1436
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_41_43_len]; omega)]; exact case9MTree_41_43_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_41_43_len]; omega), case9MTree_41_43_len, Nat.sub_sub]
    simpa [show 1397 + (1436 - 1397) = 1436 by omega] using case9MTree_43_45_rk i (by omega) h2

private theorem case9MTree_37_45_nb (i : ℕ) (h1 : 1260 ≤ i) (h2 : i < 1526) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1397 then case9MTree_37_41_nb i h1 h else case9MTree_41_45_nb i (by omega) h2

private theorem case9MTree_37_45_mb (i : ℕ) (h1 : 1260 ≤ i) (h2 : i < 1526) :
    case9MTree_37_45.getD (i - 1260) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_37_45
  by_cases h : i < 1397
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_37_41_len]; omega)]; exact case9MTree_37_41_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_37_41_len]; omega), case9MTree_37_41_len, Nat.sub_sub]
    simpa [show 1260 + (1397 - 1260) = 1397 by omega] using case9MTree_41_45_mb i (by omega) h2

private theorem case9MTree_37_45_rk (i : ℕ) (h1 : 1260 ≤ i) (h2 : i < 1526) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_37_45.getD (i - 1260) []) case9NPacked) = true := by
  unfold case9MTree_37_45
  by_cases h : i < 1397
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_37_41_len]; omega)]; exact case9MTree_37_41_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_37_41_len]; omega), case9MTree_37_41_len, Nat.sub_sub]
    simpa [show 1260 + (1397 - 1260) = 1397 by omega] using case9MTree_41_45_rk i (by omega) h2

private theorem case9MTree_30_45_nb (i : ℕ) (h1 : 1047 ≤ i) (h2 : i < 1526) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1260 then case9MTree_30_37_nb i h1 h else case9MTree_37_45_nb i (by omega) h2

private theorem case9MTree_30_45_mb (i : ℕ) (h1 : 1047 ≤ i) (h2 : i < 1526) :
    case9MTree_30_45.getD (i - 1047) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_30_45
  by_cases h : i < 1260
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_30_37_len]; omega)]; exact case9MTree_30_37_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_30_37_len]; omega), case9MTree_30_37_len, Nat.sub_sub]
    simpa [show 1047 + (1260 - 1047) = 1260 by omega] using case9MTree_37_45_mb i (by omega) h2

private theorem case9MTree_30_45_rk (i : ℕ) (h1 : 1047 ≤ i) (h2 : i < 1526) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_30_45.getD (i - 1047) []) case9NPacked) = true := by
  unfold case9MTree_30_45
  by_cases h : i < 1260
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_30_37_len]; omega)]; exact case9MTree_30_37_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_30_37_len]; omega), case9MTree_30_37_len, Nat.sub_sub]
    simpa [show 1047 + (1260 - 1047) = 1260 by omega] using case9MTree_37_45_rk i (by omega) h2

private theorem case9MTree_46_48_nb (i : ℕ) (h1 : 1547 ≤ i) (h2 : i < 1610) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1565 then case9NBound_c46 i h1 h else case9NBound_c47 i (by omega) h2

private theorem case9MTree_46_48_mb (i : ℕ) (h1 : 1547 ≤ i) (h2 : i < 1610) :
    case9MTree_46_48.getD (i - 1547) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_46_48
  by_cases h : i < 1565
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_46_len]; omega)]; exact case9MRow_bind_c46 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_46_len]; omega), case9MRows_46_len, Nat.sub_sub]
    simpa [show 1547 + (1565 - 1547) = 1565 by omega] using case9MRow_bind_c47 i (by omega) h2

private theorem case9MTree_46_48_rk (i : ℕ) (h1 : 1547 ≤ i) (h2 : i < 1610) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_46_48.getD (i - 1547) []) case9NPacked) = true := by
  unfold case9MTree_46_48
  by_cases h : i < 1565
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_46_len]; omega)]; exact case9Row_ok_c46 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_46_len]; omega), case9MRows_46_len, Nat.sub_sub]
    simpa [show 1547 + (1565 - 1547) = 1565 by omega] using case9Row_ok_c47 i (by omega) h2

private theorem case9MTree_45_48_nb (i : ℕ) (h1 : 1526 ≤ i) (h2 : i < 1610) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1547 then case9NBound_c45 i h1 h else case9MTree_46_48_nb i (by omega) h2

private theorem case9MTree_45_48_mb (i : ℕ) (h1 : 1526 ≤ i) (h2 : i < 1610) :
    case9MTree_45_48.getD (i - 1526) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_45_48
  by_cases h : i < 1547
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_45_len]; omega)]; exact case9MRow_bind_c45 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_45_len]; omega), case9MRows_45_len, Nat.sub_sub]
    simpa [show 1526 + (1547 - 1526) = 1547 by omega] using case9MTree_46_48_mb i (by omega) h2

private theorem case9MTree_45_48_rk (i : ℕ) (h1 : 1526 ≤ i) (h2 : i < 1610) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_45_48.getD (i - 1526) []) case9NPacked) = true := by
  unfold case9MTree_45_48
  by_cases h : i < 1547
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_45_len]; omega)]; exact case9Row_ok_c45 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_45_len]; omega), case9MRows_45_len, Nat.sub_sub]
    simpa [show 1526 + (1547 - 1526) = 1547 by omega] using case9MTree_46_48_rk i (by omega) h2

private theorem case9MTree_48_50_nb (i : ℕ) (h1 : 1610 ≤ i) (h2 : i < 1662) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1641 then case9NBound_c48 i h1 h else case9NBound_c49 i (by omega) h2

private theorem case9MTree_48_50_mb (i : ℕ) (h1 : 1610 ≤ i) (h2 : i < 1662) :
    case9MTree_48_50.getD (i - 1610) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_48_50
  by_cases h : i < 1641
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_48_len]; omega)]; exact case9MRow_bind_c48 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_48_len]; omega), case9MRows_48_len, Nat.sub_sub]
    simpa [show 1610 + (1641 - 1610) = 1641 by omega] using case9MRow_bind_c49 i (by omega) h2

private theorem case9MTree_48_50_rk (i : ℕ) (h1 : 1610 ≤ i) (h2 : i < 1662) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_48_50.getD (i - 1610) []) case9NPacked) = true := by
  unfold case9MTree_48_50
  by_cases h : i < 1641
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_48_len]; omega)]; exact case9Row_ok_c48 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_48_len]; omega), case9MRows_48_len, Nat.sub_sub]
    simpa [show 1610 + (1641 - 1610) = 1641 by omega] using case9Row_ok_c49 i (by omega) h2

private theorem case9MTree_50_52_nb (i : ℕ) (h1 : 1662 ≤ i) (h2 : i < 1721) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1681 then case9NBound_c50 i h1 h else case9NBound_c51 i (by omega) h2

private theorem case9MTree_50_52_mb (i : ℕ) (h1 : 1662 ≤ i) (h2 : i < 1721) :
    case9MTree_50_52.getD (i - 1662) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_50_52
  by_cases h : i < 1681
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_50_len]; omega)]; exact case9MRow_bind_c50 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_50_len]; omega), case9MRows_50_len, Nat.sub_sub]
    simpa [show 1662 + (1681 - 1662) = 1681 by omega] using case9MRow_bind_c51 i (by omega) h2

private theorem case9MTree_50_52_rk (i : ℕ) (h1 : 1662 ≤ i) (h2 : i < 1721) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_50_52.getD (i - 1662) []) case9NPacked) = true := by
  unfold case9MTree_50_52
  by_cases h : i < 1681
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_50_len]; omega)]; exact case9Row_ok_c50 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_50_len]; omega), case9MRows_50_len, Nat.sub_sub]
    simpa [show 1662 + (1681 - 1662) = 1681 by omega] using case9Row_ok_c51 i (by omega) h2

private theorem case9MTree_48_52_nb (i : ℕ) (h1 : 1610 ≤ i) (h2 : i < 1721) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1662 then case9MTree_48_50_nb i h1 h else case9MTree_50_52_nb i (by omega) h2

private theorem case9MTree_48_52_mb (i : ℕ) (h1 : 1610 ≤ i) (h2 : i < 1721) :
    case9MTree_48_52.getD (i - 1610) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_48_52
  by_cases h : i < 1662
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_48_50_len]; omega)]; exact case9MTree_48_50_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_48_50_len]; omega), case9MTree_48_50_len, Nat.sub_sub]
    simpa [show 1610 + (1662 - 1610) = 1662 by omega] using case9MTree_50_52_mb i (by omega) h2

private theorem case9MTree_48_52_rk (i : ℕ) (h1 : 1610 ≤ i) (h2 : i < 1721) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_48_52.getD (i - 1610) []) case9NPacked) = true := by
  unfold case9MTree_48_52
  by_cases h : i < 1662
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_48_50_len]; omega)]; exact case9MTree_48_50_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_48_50_len]; omega), case9MTree_48_50_len, Nat.sub_sub]
    simpa [show 1610 + (1662 - 1610) = 1662 by omega] using case9MTree_50_52_rk i (by omega) h2

private theorem case9MTree_45_52_nb (i : ℕ) (h1 : 1526 ≤ i) (h2 : i < 1721) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1610 then case9MTree_45_48_nb i h1 h else case9MTree_48_52_nb i (by omega) h2

private theorem case9MTree_45_52_mb (i : ℕ) (h1 : 1526 ≤ i) (h2 : i < 1721) :
    case9MTree_45_52.getD (i - 1526) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_45_52
  by_cases h : i < 1610
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_45_48_len]; omega)]; exact case9MTree_45_48_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_45_48_len]; omega), case9MTree_45_48_len, Nat.sub_sub]
    simpa [show 1526 + (1610 - 1526) = 1610 by omega] using case9MTree_48_52_mb i (by omega) h2

private theorem case9MTree_45_52_rk (i : ℕ) (h1 : 1526 ≤ i) (h2 : i < 1721) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_45_52.getD (i - 1526) []) case9NPacked) = true := by
  unfold case9MTree_45_52
  by_cases h : i < 1610
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_45_48_len]; omega)]; exact case9MTree_45_48_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_45_48_len]; omega), case9MTree_45_48_len, Nat.sub_sub]
    simpa [show 1526 + (1610 - 1526) = 1610 by omega] using case9MTree_48_52_rk i (by omega) h2

private theorem case9MTree_52_54_nb (i : ℕ) (h1 : 1721 ≤ i) (h2 : i < 1764) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1742 then case9NBound_c52 i h1 h else case9NBound_c53 i (by omega) h2

private theorem case9MTree_52_54_mb (i : ℕ) (h1 : 1721 ≤ i) (h2 : i < 1764) :
    case9MTree_52_54.getD (i - 1721) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_52_54
  by_cases h : i < 1742
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_52_len]; omega)]; exact case9MRow_bind_c52 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_52_len]; omega), case9MRows_52_len, Nat.sub_sub]
    simpa [show 1721 + (1742 - 1721) = 1742 by omega] using case9MRow_bind_c53 i (by omega) h2

private theorem case9MTree_52_54_rk (i : ℕ) (h1 : 1721 ≤ i) (h2 : i < 1764) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_52_54.getD (i - 1721) []) case9NPacked) = true := by
  unfold case9MTree_52_54
  by_cases h : i < 1742
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_52_len]; omega)]; exact case9Row_ok_c52 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_52_len]; omega), case9MRows_52_len, Nat.sub_sub]
    simpa [show 1721 + (1742 - 1721) = 1742 by omega] using case9Row_ok_c53 i (by omega) h2

private theorem case9MTree_54_56_nb (i : ℕ) (h1 : 1764 ≤ i) (h2 : i < 1825) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1797 then case9NBound_c54 i h1 h else case9NBound_c55 i (by omega) h2

private theorem case9MTree_54_56_mb (i : ℕ) (h1 : 1764 ≤ i) (h2 : i < 1825) :
    case9MTree_54_56.getD (i - 1764) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_54_56
  by_cases h : i < 1797
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_54_len]; omega)]; exact case9MRow_bind_c54 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_54_len]; omega), case9MRows_54_len, Nat.sub_sub]
    simpa [show 1764 + (1797 - 1764) = 1797 by omega] using case9MRow_bind_c55 i (by omega) h2

private theorem case9MTree_54_56_rk (i : ℕ) (h1 : 1764 ≤ i) (h2 : i < 1825) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_54_56.getD (i - 1764) []) case9NPacked) = true := by
  unfold case9MTree_54_56
  by_cases h : i < 1797
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_54_len]; omega)]; exact case9Row_ok_c54 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_54_len]; omega), case9MRows_54_len, Nat.sub_sub]
    simpa [show 1764 + (1797 - 1764) = 1797 by omega] using case9Row_ok_c55 i (by omega) h2

private theorem case9MTree_52_56_nb (i : ℕ) (h1 : 1721 ≤ i) (h2 : i < 1825) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1764 then case9MTree_52_54_nb i h1 h else case9MTree_54_56_nb i (by omega) h2

private theorem case9MTree_52_56_mb (i : ℕ) (h1 : 1721 ≤ i) (h2 : i < 1825) :
    case9MTree_52_56.getD (i - 1721) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_52_56
  by_cases h : i < 1764
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_52_54_len]; omega)]; exact case9MTree_52_54_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_52_54_len]; omega), case9MTree_52_54_len, Nat.sub_sub]
    simpa [show 1721 + (1764 - 1721) = 1764 by omega] using case9MTree_54_56_mb i (by omega) h2

private theorem case9MTree_52_56_rk (i : ℕ) (h1 : 1721 ≤ i) (h2 : i < 1825) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_52_56.getD (i - 1721) []) case9NPacked) = true := by
  unfold case9MTree_52_56
  by_cases h : i < 1764
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_52_54_len]; omega)]; exact case9MTree_52_54_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_52_54_len]; omega), case9MTree_52_54_len, Nat.sub_sub]
    simpa [show 1721 + (1764 - 1721) = 1764 by omega] using case9MTree_54_56_rk i (by omega) h2

private theorem case9MTree_56_58_nb (i : ℕ) (h1 : 1825 ≤ i) (h2 : i < 1879) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1849 then case9NBound_c56 i h1 h else case9NBound_c57 i (by omega) h2

private theorem case9MTree_56_58_mb (i : ℕ) (h1 : 1825 ≤ i) (h2 : i < 1879) :
    case9MTree_56_58.getD (i - 1825) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_56_58
  by_cases h : i < 1849
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_56_len]; omega)]; exact case9MRow_bind_c56 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_56_len]; omega), case9MRows_56_len, Nat.sub_sub]
    simpa [show 1825 + (1849 - 1825) = 1849 by omega] using case9MRow_bind_c57 i (by omega) h2

private theorem case9MTree_56_58_rk (i : ℕ) (h1 : 1825 ≤ i) (h2 : i < 1879) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_56_58.getD (i - 1825) []) case9NPacked) = true := by
  unfold case9MTree_56_58
  by_cases h : i < 1849
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_56_len]; omega)]; exact case9Row_ok_c56 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_56_len]; omega), case9MRows_56_len, Nat.sub_sub]
    simpa [show 1825 + (1849 - 1825) = 1849 by omega] using case9Row_ok_c57 i (by omega) h2

private theorem case9MTree_58_60_nb (i : ℕ) (h1 : 1879 ≤ i) (h2 : i < 1919) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1910 then case9NBound_c58 i h1 h else case9NBound_c59 i (by omega) h2

private theorem case9MTree_58_60_mb (i : ℕ) (h1 : 1879 ≤ i) (h2 : i < 1919) :
    case9MTree_58_60.getD (i - 1879) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_58_60
  by_cases h : i < 1910
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_58_len]; omega)]; exact case9MRow_bind_c58 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_58_len]; omega), case9MRows_58_len, Nat.sub_sub]
    simpa [show 1879 + (1910 - 1879) = 1910 by omega] using case9MRow_bind_c59 i (by omega) h2

private theorem case9MTree_58_60_rk (i : ℕ) (h1 : 1879 ≤ i) (h2 : i < 1919) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_58_60.getD (i - 1879) []) case9NPacked) = true := by
  unfold case9MTree_58_60
  by_cases h : i < 1910
  · rw [getD_append_left_eq _ _ _ (by rw [case9MRows_58_len]; omega)]; exact case9Row_ok_c58 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MRows_58_len]; omega), case9MRows_58_len, Nat.sub_sub]
    simpa [show 1879 + (1910 - 1879) = 1910 by omega] using case9Row_ok_c59 i (by omega) h2

private theorem case9MTree_56_60_nb (i : ℕ) (h1 : 1825 ≤ i) (h2 : i < 1919) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1879 then case9MTree_56_58_nb i h1 h else case9MTree_58_60_nb i (by omega) h2

private theorem case9MTree_56_60_mb (i : ℕ) (h1 : 1825 ≤ i) (h2 : i < 1919) :
    case9MTree_56_60.getD (i - 1825) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_56_60
  by_cases h : i < 1879
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_56_58_len]; omega)]; exact case9MTree_56_58_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_56_58_len]; omega), case9MTree_56_58_len, Nat.sub_sub]
    simpa [show 1825 + (1879 - 1825) = 1879 by omega] using case9MTree_58_60_mb i (by omega) h2

private theorem case9MTree_56_60_rk (i : ℕ) (h1 : 1825 ≤ i) (h2 : i < 1919) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_56_60.getD (i - 1825) []) case9NPacked) = true := by
  unfold case9MTree_56_60
  by_cases h : i < 1879
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_56_58_len]; omega)]; exact case9MTree_56_58_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_56_58_len]; omega), case9MTree_56_58_len, Nat.sub_sub]
    simpa [show 1825 + (1879 - 1825) = 1879 by omega] using case9MTree_58_60_rk i (by omega) h2

private theorem case9MTree_52_60_nb (i : ℕ) (h1 : 1721 ≤ i) (h2 : i < 1919) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1825 then case9MTree_52_56_nb i h1 h else case9MTree_56_60_nb i (by omega) h2

private theorem case9MTree_52_60_mb (i : ℕ) (h1 : 1721 ≤ i) (h2 : i < 1919) :
    case9MTree_52_60.getD (i - 1721) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_52_60
  by_cases h : i < 1825
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_52_56_len]; omega)]; exact case9MTree_52_56_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_52_56_len]; omega), case9MTree_52_56_len, Nat.sub_sub]
    simpa [show 1721 + (1825 - 1721) = 1825 by omega] using case9MTree_56_60_mb i (by omega) h2

private theorem case9MTree_52_60_rk (i : ℕ) (h1 : 1721 ≤ i) (h2 : i < 1919) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_52_60.getD (i - 1721) []) case9NPacked) = true := by
  unfold case9MTree_52_60
  by_cases h : i < 1825
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_52_56_len]; omega)]; exact case9MTree_52_56_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_52_56_len]; omega), case9MTree_52_56_len, Nat.sub_sub]
    simpa [show 1721 + (1825 - 1721) = 1825 by omega] using case9MTree_56_60_rk i (by omega) h2

private theorem case9MTree_45_60_nb (i : ℕ) (h1 : 1526 ≤ i) (h2 : i < 1919) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1721 then case9MTree_45_52_nb i h1 h else case9MTree_52_60_nb i (by omega) h2

private theorem case9MTree_45_60_mb (i : ℕ) (h1 : 1526 ≤ i) (h2 : i < 1919) :
    case9MTree_45_60.getD (i - 1526) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_45_60
  by_cases h : i < 1721
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_45_52_len]; omega)]; exact case9MTree_45_52_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_45_52_len]; omega), case9MTree_45_52_len, Nat.sub_sub]
    simpa [show 1526 + (1721 - 1526) = 1721 by omega] using case9MTree_52_60_mb i (by omega) h2

private theorem case9MTree_45_60_rk (i : ℕ) (h1 : 1526 ≤ i) (h2 : i < 1919) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_45_60.getD (i - 1526) []) case9NPacked) = true := by
  unfold case9MTree_45_60
  by_cases h : i < 1721
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_45_52_len]; omega)]; exact case9MTree_45_52_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_45_52_len]; omega), case9MTree_45_52_len, Nat.sub_sub]
    simpa [show 1526 + (1721 - 1526) = 1721 by omega] using case9MTree_52_60_rk i (by omega) h2

private theorem case9MTree_30_60_nb (i : ℕ) (h1 : 1047 ≤ i) (h2 : i < 1919) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1526 then case9MTree_30_45_nb i h1 h else case9MTree_45_60_nb i (by omega) h2

private theorem case9MTree_30_60_mb (i : ℕ) (h1 : 1047 ≤ i) (h2 : i < 1919) :
    case9MTree_30_60.getD (i - 1047) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_30_60
  by_cases h : i < 1526
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_30_45_len]; omega)]; exact case9MTree_30_45_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_30_45_len]; omega), case9MTree_30_45_len, Nat.sub_sub]
    simpa [show 1047 + (1526 - 1047) = 1526 by omega] using case9MTree_45_60_mb i (by omega) h2

private theorem case9MTree_30_60_rk (i : ℕ) (h1 : 1047 ≤ i) (h2 : i < 1919) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_30_60.getD (i - 1047) []) case9NPacked) = true := by
  unfold case9MTree_30_60
  by_cases h : i < 1526
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_30_45_len]; omega)]; exact case9MTree_30_45_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_30_45_len]; omega), case9MTree_30_45_len, Nat.sub_sub]
    simpa [show 1047 + (1526 - 1047) = 1526 by omega] using case9MTree_45_60_rk i (by omega) h2

private theorem case9MTree_0_60_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1919) :
    checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD i 0) = true :=
  if h : i < 1047 then case9MTree_0_30_nb i h1 h else case9MTree_30_60_nb i (by omega) h2

private theorem case9MTree_0_60_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1919) :
    case9MTree_0_60.getD (i - 0) [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case9MTree_0_60
  by_cases h : i < 1047
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_0_30_len]; omega)]; exact case9MTree_0_30_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_0_30_len]; omega), case9MTree_0_30_len, Nat.sub_sub]
    simpa [show 0 + (1047 - 0) = 1047 by omega] using case9MTree_30_60_mb i (by omega) h2

private theorem case9MTree_0_60_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1919) :
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MTree_0_60.getD (i - 0) []) case9NPacked) = true := by
  unfold case9MTree_0_60
  by_cases h : i < 1047
  · rw [getD_append_left_eq _ _ _ (by rw [case9MTree_0_30_len]; omega)]; exact case9MTree_0_30_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case9MTree_0_30_len]; omega), case9MTree_0_30_len, Nat.sub_sub]
    simpa [show 0 + (1047 - 0) = 1047 by omega] using case9MTree_30_60_rk i (by omega) h2

private theorem case9NPacked_all_ok : ∀ x ∈ case9NPacked, checkLimbBoundB 32 4294967296 1009 1919 x = true := by
  intro x hx
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
  have hi' : i < 1919 := by simpa [case9NPacked_length] using hi
  have hx_eq : x = case9NPacked.getD i 0 := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hx_eq]; exact case9MTree_0_60_nb i (Nat.zero_le _) hi'

private theorem case9N_bound : ∀ r ∈ case9N, ∀ b ∈ r, b < 1009 := by
  intro r hr b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
  exact (checkLimbBoundB_sound 32 4294967296 1009 (by norm_num) (by omega) (by omega) 1919 x (case9NPacked_all_ok x hx)).1 j

private theorem case9NPacked_eq_map_gen (w : ℕ) (l : List ℕ)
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

private theorem case9NPacked_eq_map : case9NPacked = case9N.map (packLimbs 32) :=
  case9NPacked_eq_map_gen 1919 case9NPacked case9NPacked_all_ok

private theorem case9MRow_getD_bind (i : ℕ) (hi : i < 1919) :
    case9MRows.getD i [] =
      case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  simpa using case9MTree_0_60_mb i (Nat.zero_le _) hi

private theorem case9_row_checks : ∀ i : ℕ, i < 1919 →
    checkLimbsB 32 4294967296 1009 1919 i 0 (spComb 0 (case9MRows.getD i []) case9NPacked) = true := fun i hi => by
  simpa using case9MTree_0_60_rk i (Nat.zero_le _) hi

private theorem case9MRows_len : ∀ r ∈ case9MRows, r.length ≤ 1919 := by
  intro r hr
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 1919 := by simpa [case9MRows_length] using hi
  have hr_eq : r = case9MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case9MRow_getD_bind i hi', List.length_map, case9PivLow_length]

private theorem case9MRows_bound : ∀ r ∈ case9MRows, ∀ a ∈ r, a < 1009 := by
  intro r hr a ha
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 1919 := by simpa [case9MRows_length] using hi
  have hr_eq : r = case9MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case9MRow_getD_bind i hi'] at ha
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp ha
  unfold entryMod53
  have hlt := Int.emod_lt_of_pos (entryInt53 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (0 : ℤ) < 1009)
  have hnn := Int.emod_nonneg (entryInt53 21 7 (case9Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (1009 : ℤ) ≠ 0)
  exact (Int.toNat_lt hnn).mpr hlt

private theorem case9M_bind (i j : Fin 1919) :
    (case9MRows.getD i.val []).getD j.val 0 =
      entryMod53 1009 case9.n case9.V (case9Rows.getD i.val ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)
        (case9Low.getD (case9Cols j).val ⟨0, 0, 0⟩) := by
  rw [case9MRow_getD_bind i.val i.isLt]
  have hj : j.val < case9PivLow.length := by rw [case9PivLow_length]; exact j.isLt
  simp only [case9]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
    ← List.getD_eq_getElem case9PivLow ⟨0, 0, 0⟩ hj, case9PivLow_getD j]

theorem fiveThreeWitness_case9 {K : Type*} [Field K] [CharZero K] [DecidableEq K] :
    FiveThreeWitness K case9 :=
  fiveThreeWitness_of_row_checks_B case9_valid (R := 1919) (N := 1921) (p := 1009) (B := 32) (base := 4294967296)
    (by omega) (by norm_num) case9Cols case9Cols_inj
    case9Low case9Low_length case9Low_nodup case9Low_all_lower
    case9Rows case9Rows_length (expectedAllRows53_cover case9_valid case9Rows_eq_expected)
    case9MRows case9N case9MRows_length case9N_length case9MRows_len
    case9MRows_bound case9N_bound (by norm_num)
    case9M_bind case9NPacked case9NPacked_eq_map case9_row_checks

/-- Unconditional exclusion of slope cell `(11/6, 2)` for 5+3. -/
theorem fiveThree_case9_excludes {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    (F G : InfinityPoleMap K)
    (hPoles : F.poles = G.poles)
    (hE : (((F.marks (labelsFive K) \ G.marks (labelsThree K)).card +
      (G.marks (labelsThree K) \ F.marks (labelsFive K)).card : ℕ) : ℤ) ≤ 2 - (F.b : ℤ))
    (hz_fin : ∀ q ∈ F.poles,
      InSlopeCell case9.left case9.right
        ((rootMultiplicity q G.map.denom : ℚ) / (rootMultiplicity q F.map.denom : ℚ)))
    (hz_inf : InSlopeCell case9.left case9.right
      (((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ))) : False :=
  fiveThree_firstOrder_excludes case9_mem fiveThreeWitness_case9 F G hPoles hE hz_fin hz_inf

end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.fiveThreeWitness_case9
#print axioms Conjectures.Erdos.P931.fiveThree_case9_excludes
