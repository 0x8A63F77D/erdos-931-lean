module
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check0
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check1
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check2
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check3
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check4
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check5
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check6
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check7
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check8
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check9
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check10
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check11
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check12
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check13
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check14
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check15
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check16
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check17
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check18
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check19
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check20
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check21
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check22
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check23
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check24
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check25
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check26
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check27
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check28
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check29
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check30
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check31
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check32
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check33
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check34
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check35
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check36
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check37
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check38
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check39
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check40
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check41
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check42
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check43
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check44
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check45
public import Erdos931.FiveThree.Case7.FiveThreeCase7Check46

@[expose] public section

/-!
# Verified Case 7 (`(7/4, 11/6)`) of Proposition 5.1 for Erdős #931 (5+3)

Assembles 47 adaptive kernel-checked mod-1009 inverse chunks
(1601×1601, `B=32`-bit limbs) with `FiveThreeGenBridge`,
`FiveThreeFirstOrder`, and `FiveThreeWeights`. Zero `sorry`, zero
`native_decide`, zero extra axioms.
-/

namespace Conjectures.Erdos.P931
open Polynomial

private def case7MTree_0_2 : List (List ℕ) := case7MRows_0 ++ case7MRows_1
private theorem case7MTree_0_2_len : case7MTree_0_2.length = 90 := by simp only [case7MTree_0_2, List.length_append, case7MRows_0_len, case7MRows_1_len]
private def case7MTree_3_5 : List (List ℕ) := case7MRows_3 ++ case7MRows_4
private theorem case7MTree_3_5_len : case7MTree_3_5.length = 90 := by simp only [case7MTree_3_5, List.length_append, case7MRows_3_len, case7MRows_4_len]
private def case7MTree_2_5 : List (List ℕ) := case7MRows_2 ++ case7MTree_3_5
private theorem case7MTree_2_5_len : case7MTree_2_5.length = 135 := by simp only [case7MTree_2_5, List.length_append, case7MRows_2_len, case7MTree_3_5_len]
private def case7MTree_0_5 : List (List ℕ) := case7MTree_0_2 ++ case7MTree_2_5
private theorem case7MTree_0_5_len : case7MTree_0_5.length = 225 := by simp only [case7MTree_0_5, List.length_append, case7MTree_0_2_len, case7MTree_2_5_len]
private def case7MTree_6_8 : List (List ℕ) := case7MRows_6 ++ case7MRows_7
private theorem case7MTree_6_8_len : case7MTree_6_8.length = 88 := by simp only [case7MTree_6_8, List.length_append, case7MRows_6_len, case7MRows_7_len]
private def case7MTree_5_8 : List (List ℕ) := case7MRows_5 ++ case7MTree_6_8
private theorem case7MTree_5_8_len : case7MTree_5_8.length = 133 := by simp only [case7MTree_5_8, List.length_append, case7MRows_5_len, case7MTree_6_8_len]
private def case7MTree_9_11 : List (List ℕ) := case7MRows_9 ++ case7MRows_10
private theorem case7MTree_9_11_len : case7MTree_9_11.length = 90 := by simp only [case7MTree_9_11, List.length_append, case7MRows_9_len, case7MRows_10_len]
private def case7MTree_8_11 : List (List ℕ) := case7MRows_8 ++ case7MTree_9_11
private theorem case7MTree_8_11_len : case7MTree_8_11.length = 113 := by simp only [case7MTree_8_11, List.length_append, case7MRows_8_len, case7MTree_9_11_len]
private def case7MTree_5_11 : List (List ℕ) := case7MTree_5_8 ++ case7MTree_8_11
private theorem case7MTree_5_11_len : case7MTree_5_11.length = 246 := by simp only [case7MTree_5_11, List.length_append, case7MTree_5_8_len, case7MTree_8_11_len]
private def case7MTree_0_11 : List (List ℕ) := case7MTree_0_5 ++ case7MTree_5_11
private theorem case7MTree_0_11_len : case7MTree_0_11.length = 471 := by simp only [case7MTree_0_11, List.length_append, case7MTree_0_5_len, case7MTree_5_11_len]
private def case7MTree_12_14 : List (List ℕ) := case7MRows_12 ++ case7MRows_13
private theorem case7MTree_12_14_len : case7MTree_12_14.length = 42 := by simp only [case7MTree_12_14, List.length_append, case7MRows_12_len, case7MRows_13_len]
private def case7MTree_11_14 : List (List ℕ) := case7MRows_11 ++ case7MTree_12_14
private theorem case7MTree_11_14_len : case7MTree_11_14.length = 76 := by simp only [case7MTree_11_14, List.length_append, case7MRows_11_len, case7MTree_12_14_len]
private def case7MTree_15_17 : List (List ℕ) := case7MRows_15 ++ case7MRows_16
private theorem case7MTree_15_17_len : case7MTree_15_17.length = 58 := by simp only [case7MTree_15_17, List.length_append, case7MRows_15_len, case7MRows_16_len]
private def case7MTree_14_17 : List (List ℕ) := case7MRows_14 ++ case7MTree_15_17
private theorem case7MTree_14_17_len : case7MTree_14_17.length = 103 := by simp only [case7MTree_14_17, List.length_append, case7MRows_14_len, case7MTree_15_17_len]
private def case7MTree_11_17 : List (List ℕ) := case7MTree_11_14 ++ case7MTree_14_17
private theorem case7MTree_11_17_len : case7MTree_11_17.length = 179 := by simp only [case7MTree_11_17, List.length_append, case7MTree_11_14_len, case7MTree_14_17_len]
private def case7MTree_18_20 : List (List ℕ) := case7MRows_18 ++ case7MRows_19
private theorem case7MTree_18_20_len : case7MTree_18_20.length = 63 := by simp only [case7MTree_18_20, List.length_append, case7MRows_18_len, case7MRows_19_len]
private def case7MTree_17_20 : List (List ℕ) := case7MRows_17 ++ case7MTree_18_20
private theorem case7MTree_17_20_len : case7MTree_17_20.length = 85 := by simp only [case7MTree_17_20, List.length_append, case7MRows_17_len, case7MTree_18_20_len]
private def case7MTree_21_23 : List (List ℕ) := case7MRows_21 ++ case7MRows_22
private theorem case7MTree_21_23_len : case7MTree_21_23.length = 70 := by simp only [case7MTree_21_23, List.length_append, case7MRows_21_len, case7MRows_22_len]
private def case7MTree_20_23 : List (List ℕ) := case7MRows_20 ++ case7MTree_21_23
private theorem case7MTree_20_23_len : case7MTree_20_23.length = 92 := by simp only [case7MTree_20_23, List.length_append, case7MRows_20_len, case7MTree_21_23_len]
private def case7MTree_17_23 : List (List ℕ) := case7MTree_17_20 ++ case7MTree_20_23
private theorem case7MTree_17_23_len : case7MTree_17_23.length = 177 := by simp only [case7MTree_17_23, List.length_append, case7MTree_17_20_len, case7MTree_20_23_len]
private def case7MTree_11_23 : List (List ℕ) := case7MTree_11_17 ++ case7MTree_17_23
private theorem case7MTree_11_23_len : case7MTree_11_23.length = 356 := by simp only [case7MTree_11_23, List.length_append, case7MTree_11_17_len, case7MTree_17_23_len]
private def case7MTree_0_23 : List (List ℕ) := case7MTree_0_11 ++ case7MTree_11_23
private theorem case7MTree_0_23_len : case7MTree_0_23.length = 827 := by simp only [case7MTree_0_23, List.length_append, case7MTree_0_11_len, case7MTree_11_23_len]
private def case7MTree_24_26 : List (List ℕ) := case7MRows_24 ++ case7MRows_25
private theorem case7MTree_24_26_len : case7MTree_24_26.length = 65 := by simp only [case7MTree_24_26, List.length_append, case7MRows_24_len, case7MRows_25_len]
private def case7MTree_23_26 : List (List ℕ) := case7MRows_23 ++ case7MTree_24_26
private theorem case7MTree_23_26_len : case7MTree_23_26.length = 92 := by simp only [case7MTree_23_26, List.length_append, case7MRows_23_len, case7MTree_24_26_len]
private def case7MTree_27_29 : List (List ℕ) := case7MRows_27 ++ case7MRows_28
private theorem case7MTree_27_29_len : case7MTree_27_29.length = 70 := by simp only [case7MTree_27_29, List.length_append, case7MRows_27_len, case7MRows_28_len]
private def case7MTree_26_29 : List (List ℕ) := case7MRows_26 ++ case7MTree_27_29
private theorem case7MTree_26_29_len : case7MTree_26_29.length = 115 := by simp only [case7MTree_26_29, List.length_append, case7MRows_26_len, case7MTree_27_29_len]
private def case7MTree_23_29 : List (List ℕ) := case7MTree_23_26 ++ case7MTree_26_29
private theorem case7MTree_23_29_len : case7MTree_23_29.length = 207 := by simp only [case7MTree_23_29, List.length_append, case7MTree_23_26_len, case7MTree_26_29_len]
private def case7MTree_30_32 : List (List ℕ) := case7MRows_30 ++ case7MRows_31
private theorem case7MTree_30_32_len : case7MTree_30_32.length = 90 := by simp only [case7MTree_30_32, List.length_append, case7MRows_30_len, case7MRows_31_len]
private def case7MTree_29_32 : List (List ℕ) := case7MRows_29 ++ case7MTree_30_32
private theorem case7MTree_29_32_len : case7MTree_29_32.length = 111 := by simp only [case7MTree_29_32, List.length_append, case7MRows_29_len, case7MTree_30_32_len]
private def case7MTree_33_35 : List (List ℕ) := case7MRows_33 ++ case7MRows_34
private theorem case7MTree_33_35_len : case7MTree_33_35.length = 63 := by simp only [case7MTree_33_35, List.length_append, case7MRows_33_len, case7MRows_34_len]
private def case7MTree_32_35 : List (List ℕ) := case7MRows_32 ++ case7MTree_33_35
private theorem case7MTree_32_35_len : case7MTree_32_35.length = 89 := by simp only [case7MTree_32_35, List.length_append, case7MRows_32_len, case7MTree_33_35_len]
private def case7MTree_29_35 : List (List ℕ) := case7MTree_29_32 ++ case7MTree_32_35
private theorem case7MTree_29_35_len : case7MTree_29_35.length = 200 := by simp only [case7MTree_29_35, List.length_append, case7MTree_29_32_len, case7MTree_32_35_len]
private def case7MTree_23_35 : List (List ℕ) := case7MTree_23_29 ++ case7MTree_29_35
private theorem case7MTree_23_35_len : case7MTree_23_35.length = 407 := by simp only [case7MTree_23_35, List.length_append, case7MTree_23_29_len, case7MTree_29_35_len]
private def case7MTree_36_38 : List (List ℕ) := case7MRows_36 ++ case7MRows_37
private theorem case7MTree_36_38_len : case7MTree_36_38.length = 47 := by simp only [case7MTree_36_38, List.length_append, case7MRows_36_len, case7MRows_37_len]
private def case7MTree_35_38 : List (List ℕ) := case7MRows_35 ++ case7MTree_36_38
private theorem case7MTree_35_38_len : case7MTree_35_38.length = 92 := by simp only [case7MTree_35_38, List.length_append, case7MRows_35_len, case7MTree_36_38_len]
private def case7MTree_39_41 : List (List ℕ) := case7MRows_39 ++ case7MRows_40
private theorem case7MTree_39_41_len : case7MTree_39_41.length = 47 := by simp only [case7MTree_39_41, List.length_append, case7MRows_39_len, case7MRows_40_len]
private def case7MTree_38_41 : List (List ℕ) := case7MRows_38 ++ case7MTree_39_41
private theorem case7MTree_38_41_len : case7MTree_38_41.length = 84 := by simp only [case7MTree_38_41, List.length_append, case7MRows_38_len, case7MTree_39_41_len]
private def case7MTree_35_41 : List (List ℕ) := case7MTree_35_38 ++ case7MTree_38_41
private theorem case7MTree_35_41_len : case7MTree_35_41.length = 176 := by simp only [case7MTree_35_41, List.length_append, case7MTree_35_38_len, case7MTree_38_41_len]
private def case7MTree_42_44 : List (List ℕ) := case7MRows_42 ++ case7MRows_43
private theorem case7MTree_42_44_len : case7MTree_42_44.length = 58 := by simp only [case7MTree_42_44, List.length_append, case7MRows_42_len, case7MRows_43_len]
private def case7MTree_41_44 : List (List ℕ) := case7MRows_41 ++ case7MTree_42_44
private theorem case7MTree_41_44_len : case7MTree_41_44.length = 95 := by simp only [case7MTree_41_44, List.length_append, case7MRows_41_len, case7MTree_42_44_len]
private def case7MTree_45_47 : List (List ℕ) := case7MRows_45 ++ case7MRows_46
private theorem case7MTree_45_47_len : case7MTree_45_47.length = 65 := by simp only [case7MTree_45_47, List.length_append, case7MRows_45_len, case7MRows_46_len]
private def case7MTree_44_47 : List (List ℕ) := case7MRows_44 ++ case7MTree_45_47
private theorem case7MTree_44_47_len : case7MTree_44_47.length = 96 := by simp only [case7MTree_44_47, List.length_append, case7MRows_44_len, case7MTree_45_47_len]
private def case7MTree_41_47 : List (List ℕ) := case7MTree_41_44 ++ case7MTree_44_47
private theorem case7MTree_41_47_len : case7MTree_41_47.length = 191 := by simp only [case7MTree_41_47, List.length_append, case7MTree_41_44_len, case7MTree_44_47_len]
private def case7MTree_35_47 : List (List ℕ) := case7MTree_35_41 ++ case7MTree_41_47
private theorem case7MTree_35_47_len : case7MTree_35_47.length = 367 := by simp only [case7MTree_35_47, List.length_append, case7MTree_35_41_len, case7MTree_41_47_len]
private def case7MTree_23_47 : List (List ℕ) := case7MTree_23_35 ++ case7MTree_35_47
private theorem case7MTree_23_47_len : case7MTree_23_47.length = 774 := by simp only [case7MTree_23_47, List.length_append, case7MTree_23_35_len, case7MTree_35_47_len]
private def case7MTree_0_47 : List (List ℕ) := case7MTree_0_23 ++ case7MTree_23_47
private theorem case7MTree_0_47_len : case7MTree_0_47.length = 1601 := by simp only [case7MTree_0_47, List.length_append, case7MTree_0_23_len, case7MTree_23_47_len]

private abbrev case7MRows : List (List ℕ) := case7MTree_0_47
private theorem case7MRows_length : case7MRows.length = 1601 := case7MTree_0_47_len

private theorem case7MTree_0_2_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 90) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 45 then case7NBound_c0 i h1 h else case7NBound_c1 i (by omega) h2

private theorem case7MTree_0_2_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 90) :
    case7MTree_0_2.getD (i - 0) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_0_2
  by_cases h : i < 45
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_0_len]; omega)]; exact case7MRow_bind_c0 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_0_len]; omega), case7MRows_0_len, Nat.sub_sub]
    simpa [show 0 + (45 - 0) = 45 by omega] using case7MRow_bind_c1 i (by omega) h2

private theorem case7MTree_0_2_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 90) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_0_2.getD (i - 0) []) case7NPacked) = true := by
  unfold case7MTree_0_2
  by_cases h : i < 45
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_0_len]; omega)]; exact case7Row_ok_c0 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_0_len]; omega), case7MRows_0_len, Nat.sub_sub]
    simpa [show 0 + (45 - 0) = 45 by omega] using case7Row_ok_c1 i (by omega) h2

private theorem case7MTree_3_5_nb (i : ℕ) (h1 : 135 ≤ i) (h2 : i < 225) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 180 then case7NBound_c3 i h1 h else case7NBound_c4 i (by omega) h2

private theorem case7MTree_3_5_mb (i : ℕ) (h1 : 135 ≤ i) (h2 : i < 225) :
    case7MTree_3_5.getD (i - 135) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_3_5
  by_cases h : i < 180
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_3_len]; omega)]; exact case7MRow_bind_c3 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_3_len]; omega), case7MRows_3_len, Nat.sub_sub]
    simpa [show 135 + (180 - 135) = 180 by omega] using case7MRow_bind_c4 i (by omega) h2

private theorem case7MTree_3_5_rk (i : ℕ) (h1 : 135 ≤ i) (h2 : i < 225) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_3_5.getD (i - 135) []) case7NPacked) = true := by
  unfold case7MTree_3_5
  by_cases h : i < 180
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_3_len]; omega)]; exact case7Row_ok_c3 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_3_len]; omega), case7MRows_3_len, Nat.sub_sub]
    simpa [show 135 + (180 - 135) = 180 by omega] using case7Row_ok_c4 i (by omega) h2

private theorem case7MTree_2_5_nb (i : ℕ) (h1 : 90 ≤ i) (h2 : i < 225) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 135 then case7NBound_c2 i h1 h else case7MTree_3_5_nb i (by omega) h2

private theorem case7MTree_2_5_mb (i : ℕ) (h1 : 90 ≤ i) (h2 : i < 225) :
    case7MTree_2_5.getD (i - 90) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_2_5
  by_cases h : i < 135
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_2_len]; omega)]; exact case7MRow_bind_c2 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_2_len]; omega), case7MRows_2_len, Nat.sub_sub]
    simpa [show 90 + (135 - 90) = 135 by omega] using case7MTree_3_5_mb i (by omega) h2

private theorem case7MTree_2_5_rk (i : ℕ) (h1 : 90 ≤ i) (h2 : i < 225) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_2_5.getD (i - 90) []) case7NPacked) = true := by
  unfold case7MTree_2_5
  by_cases h : i < 135
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_2_len]; omega)]; exact case7Row_ok_c2 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_2_len]; omega), case7MRows_2_len, Nat.sub_sub]
    simpa [show 90 + (135 - 90) = 135 by omega] using case7MTree_3_5_rk i (by omega) h2

private theorem case7MTree_0_5_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 225) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 90 then case7MTree_0_2_nb i h1 h else case7MTree_2_5_nb i (by omega) h2

private theorem case7MTree_0_5_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 225) :
    case7MTree_0_5.getD (i - 0) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_0_5
  by_cases h : i < 90
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_0_2_len]; omega)]; exact case7MTree_0_2_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_0_2_len]; omega), case7MTree_0_2_len, Nat.sub_sub]
    simpa [show 0 + (90 - 0) = 90 by omega] using case7MTree_2_5_mb i (by omega) h2

private theorem case7MTree_0_5_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 225) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_0_5.getD (i - 0) []) case7NPacked) = true := by
  unfold case7MTree_0_5
  by_cases h : i < 90
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_0_2_len]; omega)]; exact case7MTree_0_2_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_0_2_len]; omega), case7MTree_0_2_len, Nat.sub_sub]
    simpa [show 0 + (90 - 0) = 90 by omega] using case7MTree_2_5_rk i (by omega) h2

private theorem case7MTree_6_8_nb (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 358) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 315 then case7NBound_c6 i h1 h else case7NBound_c7 i (by omega) h2

private theorem case7MTree_6_8_mb (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 358) :
    case7MTree_6_8.getD (i - 270) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_6_8
  by_cases h : i < 315
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_6_len]; omega)]; exact case7MRow_bind_c6 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_6_len]; omega), case7MRows_6_len, Nat.sub_sub]
    simpa [show 270 + (315 - 270) = 315 by omega] using case7MRow_bind_c7 i (by omega) h2

private theorem case7MTree_6_8_rk (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 358) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_6_8.getD (i - 270) []) case7NPacked) = true := by
  unfold case7MTree_6_8
  by_cases h : i < 315
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_6_len]; omega)]; exact case7Row_ok_c6 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_6_len]; omega), case7MRows_6_len, Nat.sub_sub]
    simpa [show 270 + (315 - 270) = 315 by omega] using case7Row_ok_c7 i (by omega) h2

private theorem case7MTree_5_8_nb (i : ℕ) (h1 : 225 ≤ i) (h2 : i < 358) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 270 then case7NBound_c5 i h1 h else case7MTree_6_8_nb i (by omega) h2

private theorem case7MTree_5_8_mb (i : ℕ) (h1 : 225 ≤ i) (h2 : i < 358) :
    case7MTree_5_8.getD (i - 225) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_5_8
  by_cases h : i < 270
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_5_len]; omega)]; exact case7MRow_bind_c5 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_5_len]; omega), case7MRows_5_len, Nat.sub_sub]
    simpa [show 225 + (270 - 225) = 270 by omega] using case7MTree_6_8_mb i (by omega) h2

private theorem case7MTree_5_8_rk (i : ℕ) (h1 : 225 ≤ i) (h2 : i < 358) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_5_8.getD (i - 225) []) case7NPacked) = true := by
  unfold case7MTree_5_8
  by_cases h : i < 270
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_5_len]; omega)]; exact case7Row_ok_c5 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_5_len]; omega), case7MRows_5_len, Nat.sub_sub]
    simpa [show 225 + (270 - 225) = 270 by omega] using case7MTree_6_8_rk i (by omega) h2

private theorem case7MTree_9_11_nb (i : ℕ) (h1 : 381 ≤ i) (h2 : i < 471) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 426 then case7NBound_c9 i h1 h else case7NBound_c10 i (by omega) h2

private theorem case7MTree_9_11_mb (i : ℕ) (h1 : 381 ≤ i) (h2 : i < 471) :
    case7MTree_9_11.getD (i - 381) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_9_11
  by_cases h : i < 426
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_9_len]; omega)]; exact case7MRow_bind_c9 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_9_len]; omega), case7MRows_9_len, Nat.sub_sub]
    simpa [show 381 + (426 - 381) = 426 by omega] using case7MRow_bind_c10 i (by omega) h2

private theorem case7MTree_9_11_rk (i : ℕ) (h1 : 381 ≤ i) (h2 : i < 471) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_9_11.getD (i - 381) []) case7NPacked) = true := by
  unfold case7MTree_9_11
  by_cases h : i < 426
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_9_len]; omega)]; exact case7Row_ok_c9 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_9_len]; omega), case7MRows_9_len, Nat.sub_sub]
    simpa [show 381 + (426 - 381) = 426 by omega] using case7Row_ok_c10 i (by omega) h2

private theorem case7MTree_8_11_nb (i : ℕ) (h1 : 358 ≤ i) (h2 : i < 471) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 381 then case7NBound_c8 i h1 h else case7MTree_9_11_nb i (by omega) h2

private theorem case7MTree_8_11_mb (i : ℕ) (h1 : 358 ≤ i) (h2 : i < 471) :
    case7MTree_8_11.getD (i - 358) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_8_11
  by_cases h : i < 381
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_8_len]; omega)]; exact case7MRow_bind_c8 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_8_len]; omega), case7MRows_8_len, Nat.sub_sub]
    simpa [show 358 + (381 - 358) = 381 by omega] using case7MTree_9_11_mb i (by omega) h2

private theorem case7MTree_8_11_rk (i : ℕ) (h1 : 358 ≤ i) (h2 : i < 471) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_8_11.getD (i - 358) []) case7NPacked) = true := by
  unfold case7MTree_8_11
  by_cases h : i < 381
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_8_len]; omega)]; exact case7Row_ok_c8 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_8_len]; omega), case7MRows_8_len, Nat.sub_sub]
    simpa [show 358 + (381 - 358) = 381 by omega] using case7MTree_9_11_rk i (by omega) h2

private theorem case7MTree_5_11_nb (i : ℕ) (h1 : 225 ≤ i) (h2 : i < 471) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 358 then case7MTree_5_8_nb i h1 h else case7MTree_8_11_nb i (by omega) h2

private theorem case7MTree_5_11_mb (i : ℕ) (h1 : 225 ≤ i) (h2 : i < 471) :
    case7MTree_5_11.getD (i - 225) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_5_11
  by_cases h : i < 358
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_5_8_len]; omega)]; exact case7MTree_5_8_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_5_8_len]; omega), case7MTree_5_8_len, Nat.sub_sub]
    simpa [show 225 + (358 - 225) = 358 by omega] using case7MTree_8_11_mb i (by omega) h2

private theorem case7MTree_5_11_rk (i : ℕ) (h1 : 225 ≤ i) (h2 : i < 471) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_5_11.getD (i - 225) []) case7NPacked) = true := by
  unfold case7MTree_5_11
  by_cases h : i < 358
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_5_8_len]; omega)]; exact case7MTree_5_8_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_5_8_len]; omega), case7MTree_5_8_len, Nat.sub_sub]
    simpa [show 225 + (358 - 225) = 358 by omega] using case7MTree_8_11_rk i (by omega) h2

private theorem case7MTree_0_11_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 471) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 225 then case7MTree_0_5_nb i h1 h else case7MTree_5_11_nb i (by omega) h2

private theorem case7MTree_0_11_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 471) :
    case7MTree_0_11.getD (i - 0) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_0_11
  by_cases h : i < 225
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_0_5_len]; omega)]; exact case7MTree_0_5_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_0_5_len]; omega), case7MTree_0_5_len, Nat.sub_sub]
    simpa [show 0 + (225 - 0) = 225 by omega] using case7MTree_5_11_mb i (by omega) h2

private theorem case7MTree_0_11_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 471) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_0_11.getD (i - 0) []) case7NPacked) = true := by
  unfold case7MTree_0_11
  by_cases h : i < 225
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_0_5_len]; omega)]; exact case7MTree_0_5_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_0_5_len]; omega), case7MTree_0_5_len, Nat.sub_sub]
    simpa [show 0 + (225 - 0) = 225 by omega] using case7MTree_5_11_rk i (by omega) h2

private theorem case7MTree_12_14_nb (i : ℕ) (h1 : 505 ≤ i) (h2 : i < 547) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 527 then case7NBound_c12 i h1 h else case7NBound_c13 i (by omega) h2

private theorem case7MTree_12_14_mb (i : ℕ) (h1 : 505 ≤ i) (h2 : i < 547) :
    case7MTree_12_14.getD (i - 505) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_12_14
  by_cases h : i < 527
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_12_len]; omega)]; exact case7MRow_bind_c12 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_12_len]; omega), case7MRows_12_len, Nat.sub_sub]
    simpa [show 505 + (527 - 505) = 527 by omega] using case7MRow_bind_c13 i (by omega) h2

private theorem case7MTree_12_14_rk (i : ℕ) (h1 : 505 ≤ i) (h2 : i < 547) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_12_14.getD (i - 505) []) case7NPacked) = true := by
  unfold case7MTree_12_14
  by_cases h : i < 527
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_12_len]; omega)]; exact case7Row_ok_c12 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_12_len]; omega), case7MRows_12_len, Nat.sub_sub]
    simpa [show 505 + (527 - 505) = 527 by omega] using case7Row_ok_c13 i (by omega) h2

private theorem case7MTree_11_14_nb (i : ℕ) (h1 : 471 ≤ i) (h2 : i < 547) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 505 then case7NBound_c11 i h1 h else case7MTree_12_14_nb i (by omega) h2

private theorem case7MTree_11_14_mb (i : ℕ) (h1 : 471 ≤ i) (h2 : i < 547) :
    case7MTree_11_14.getD (i - 471) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_11_14
  by_cases h : i < 505
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_11_len]; omega)]; exact case7MRow_bind_c11 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_11_len]; omega), case7MRows_11_len, Nat.sub_sub]
    simpa [show 471 + (505 - 471) = 505 by omega] using case7MTree_12_14_mb i (by omega) h2

private theorem case7MTree_11_14_rk (i : ℕ) (h1 : 471 ≤ i) (h2 : i < 547) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_11_14.getD (i - 471) []) case7NPacked) = true := by
  unfold case7MTree_11_14
  by_cases h : i < 505
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_11_len]; omega)]; exact case7Row_ok_c11 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_11_len]; omega), case7MRows_11_len, Nat.sub_sub]
    simpa [show 471 + (505 - 471) = 505 by omega] using case7MTree_12_14_rk i (by omega) h2

private theorem case7MTree_15_17_nb (i : ℕ) (h1 : 592 ≤ i) (h2 : i < 650) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 627 then case7NBound_c15 i h1 h else case7NBound_c16 i (by omega) h2

private theorem case7MTree_15_17_mb (i : ℕ) (h1 : 592 ≤ i) (h2 : i < 650) :
    case7MTree_15_17.getD (i - 592) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_15_17
  by_cases h : i < 627
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_15_len]; omega)]; exact case7MRow_bind_c15 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_15_len]; omega), case7MRows_15_len, Nat.sub_sub]
    simpa [show 592 + (627 - 592) = 627 by omega] using case7MRow_bind_c16 i (by omega) h2

private theorem case7MTree_15_17_rk (i : ℕ) (h1 : 592 ≤ i) (h2 : i < 650) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_15_17.getD (i - 592) []) case7NPacked) = true := by
  unfold case7MTree_15_17
  by_cases h : i < 627
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_15_len]; omega)]; exact case7Row_ok_c15 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_15_len]; omega), case7MRows_15_len, Nat.sub_sub]
    simpa [show 592 + (627 - 592) = 627 by omega] using case7Row_ok_c16 i (by omega) h2

private theorem case7MTree_14_17_nb (i : ℕ) (h1 : 547 ≤ i) (h2 : i < 650) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 592 then case7NBound_c14 i h1 h else case7MTree_15_17_nb i (by omega) h2

private theorem case7MTree_14_17_mb (i : ℕ) (h1 : 547 ≤ i) (h2 : i < 650) :
    case7MTree_14_17.getD (i - 547) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_14_17
  by_cases h : i < 592
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_14_len]; omega)]; exact case7MRow_bind_c14 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_14_len]; omega), case7MRows_14_len, Nat.sub_sub]
    simpa [show 547 + (592 - 547) = 592 by omega] using case7MTree_15_17_mb i (by omega) h2

private theorem case7MTree_14_17_rk (i : ℕ) (h1 : 547 ≤ i) (h2 : i < 650) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_14_17.getD (i - 547) []) case7NPacked) = true := by
  unfold case7MTree_14_17
  by_cases h : i < 592
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_14_len]; omega)]; exact case7Row_ok_c14 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_14_len]; omega), case7MRows_14_len, Nat.sub_sub]
    simpa [show 547 + (592 - 547) = 592 by omega] using case7MTree_15_17_rk i (by omega) h2

private theorem case7MTree_11_17_nb (i : ℕ) (h1 : 471 ≤ i) (h2 : i < 650) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 547 then case7MTree_11_14_nb i h1 h else case7MTree_14_17_nb i (by omega) h2

private theorem case7MTree_11_17_mb (i : ℕ) (h1 : 471 ≤ i) (h2 : i < 650) :
    case7MTree_11_17.getD (i - 471) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_11_17
  by_cases h : i < 547
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_11_14_len]; omega)]; exact case7MTree_11_14_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_11_14_len]; omega), case7MTree_11_14_len, Nat.sub_sub]
    simpa [show 471 + (547 - 471) = 547 by omega] using case7MTree_14_17_mb i (by omega) h2

private theorem case7MTree_11_17_rk (i : ℕ) (h1 : 471 ≤ i) (h2 : i < 650) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_11_17.getD (i - 471) []) case7NPacked) = true := by
  unfold case7MTree_11_17
  by_cases h : i < 547
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_11_14_len]; omega)]; exact case7MTree_11_14_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_11_14_len]; omega), case7MTree_11_14_len, Nat.sub_sub]
    simpa [show 471 + (547 - 471) = 547 by omega] using case7MTree_14_17_rk i (by omega) h2

private theorem case7MTree_18_20_nb (i : ℕ) (h1 : 672 ≤ i) (h2 : i < 735) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 711 then case7NBound_c18 i h1 h else case7NBound_c19 i (by omega) h2

private theorem case7MTree_18_20_mb (i : ℕ) (h1 : 672 ≤ i) (h2 : i < 735) :
    case7MTree_18_20.getD (i - 672) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_18_20
  by_cases h : i < 711
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_18_len]; omega)]; exact case7MRow_bind_c18 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_18_len]; omega), case7MRows_18_len, Nat.sub_sub]
    simpa [show 672 + (711 - 672) = 711 by omega] using case7MRow_bind_c19 i (by omega) h2

private theorem case7MTree_18_20_rk (i : ℕ) (h1 : 672 ≤ i) (h2 : i < 735) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_18_20.getD (i - 672) []) case7NPacked) = true := by
  unfold case7MTree_18_20
  by_cases h : i < 711
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_18_len]; omega)]; exact case7Row_ok_c18 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_18_len]; omega), case7MRows_18_len, Nat.sub_sub]
    simpa [show 672 + (711 - 672) = 711 by omega] using case7Row_ok_c19 i (by omega) h2

private theorem case7MTree_17_20_nb (i : ℕ) (h1 : 650 ≤ i) (h2 : i < 735) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 672 then case7NBound_c17 i h1 h else case7MTree_18_20_nb i (by omega) h2

private theorem case7MTree_17_20_mb (i : ℕ) (h1 : 650 ≤ i) (h2 : i < 735) :
    case7MTree_17_20.getD (i - 650) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_17_20
  by_cases h : i < 672
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_17_len]; omega)]; exact case7MRow_bind_c17 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_17_len]; omega), case7MRows_17_len, Nat.sub_sub]
    simpa [show 650 + (672 - 650) = 672 by omega] using case7MTree_18_20_mb i (by omega) h2

private theorem case7MTree_17_20_rk (i : ℕ) (h1 : 650 ≤ i) (h2 : i < 735) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_17_20.getD (i - 650) []) case7NPacked) = true := by
  unfold case7MTree_17_20
  by_cases h : i < 672
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_17_len]; omega)]; exact case7Row_ok_c17 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_17_len]; omega), case7MRows_17_len, Nat.sub_sub]
    simpa [show 650 + (672 - 650) = 672 by omega] using case7MTree_18_20_rk i (by omega) h2

private theorem case7MTree_21_23_nb (i : ℕ) (h1 : 757 ≤ i) (h2 : i < 827) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 796 then case7NBound_c21 i h1 h else case7NBound_c22 i (by omega) h2

private theorem case7MTree_21_23_mb (i : ℕ) (h1 : 757 ≤ i) (h2 : i < 827) :
    case7MTree_21_23.getD (i - 757) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_21_23
  by_cases h : i < 796
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_21_len]; omega)]; exact case7MRow_bind_c21 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_21_len]; omega), case7MRows_21_len, Nat.sub_sub]
    simpa [show 757 + (796 - 757) = 796 by omega] using case7MRow_bind_c22 i (by omega) h2

private theorem case7MTree_21_23_rk (i : ℕ) (h1 : 757 ≤ i) (h2 : i < 827) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_21_23.getD (i - 757) []) case7NPacked) = true := by
  unfold case7MTree_21_23
  by_cases h : i < 796
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_21_len]; omega)]; exact case7Row_ok_c21 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_21_len]; omega), case7MRows_21_len, Nat.sub_sub]
    simpa [show 757 + (796 - 757) = 796 by omega] using case7Row_ok_c22 i (by omega) h2

private theorem case7MTree_20_23_nb (i : ℕ) (h1 : 735 ≤ i) (h2 : i < 827) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 757 then case7NBound_c20 i h1 h else case7MTree_21_23_nb i (by omega) h2

private theorem case7MTree_20_23_mb (i : ℕ) (h1 : 735 ≤ i) (h2 : i < 827) :
    case7MTree_20_23.getD (i - 735) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_20_23
  by_cases h : i < 757
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_20_len]; omega)]; exact case7MRow_bind_c20 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_20_len]; omega), case7MRows_20_len, Nat.sub_sub]
    simpa [show 735 + (757 - 735) = 757 by omega] using case7MTree_21_23_mb i (by omega) h2

private theorem case7MTree_20_23_rk (i : ℕ) (h1 : 735 ≤ i) (h2 : i < 827) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_20_23.getD (i - 735) []) case7NPacked) = true := by
  unfold case7MTree_20_23
  by_cases h : i < 757
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_20_len]; omega)]; exact case7Row_ok_c20 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_20_len]; omega), case7MRows_20_len, Nat.sub_sub]
    simpa [show 735 + (757 - 735) = 757 by omega] using case7MTree_21_23_rk i (by omega) h2

private theorem case7MTree_17_23_nb (i : ℕ) (h1 : 650 ≤ i) (h2 : i < 827) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 735 then case7MTree_17_20_nb i h1 h else case7MTree_20_23_nb i (by omega) h2

private theorem case7MTree_17_23_mb (i : ℕ) (h1 : 650 ≤ i) (h2 : i < 827) :
    case7MTree_17_23.getD (i - 650) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_17_23
  by_cases h : i < 735
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_17_20_len]; omega)]; exact case7MTree_17_20_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_17_20_len]; omega), case7MTree_17_20_len, Nat.sub_sub]
    simpa [show 650 + (735 - 650) = 735 by omega] using case7MTree_20_23_mb i (by omega) h2

private theorem case7MTree_17_23_rk (i : ℕ) (h1 : 650 ≤ i) (h2 : i < 827) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_17_23.getD (i - 650) []) case7NPacked) = true := by
  unfold case7MTree_17_23
  by_cases h : i < 735
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_17_20_len]; omega)]; exact case7MTree_17_20_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_17_20_len]; omega), case7MTree_17_20_len, Nat.sub_sub]
    simpa [show 650 + (735 - 650) = 735 by omega] using case7MTree_20_23_rk i (by omega) h2

private theorem case7MTree_11_23_nb (i : ℕ) (h1 : 471 ≤ i) (h2 : i < 827) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 650 then case7MTree_11_17_nb i h1 h else case7MTree_17_23_nb i (by omega) h2

private theorem case7MTree_11_23_mb (i : ℕ) (h1 : 471 ≤ i) (h2 : i < 827) :
    case7MTree_11_23.getD (i - 471) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_11_23
  by_cases h : i < 650
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_11_17_len]; omega)]; exact case7MTree_11_17_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_11_17_len]; omega), case7MTree_11_17_len, Nat.sub_sub]
    simpa [show 471 + (650 - 471) = 650 by omega] using case7MTree_17_23_mb i (by omega) h2

private theorem case7MTree_11_23_rk (i : ℕ) (h1 : 471 ≤ i) (h2 : i < 827) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_11_23.getD (i - 471) []) case7NPacked) = true := by
  unfold case7MTree_11_23
  by_cases h : i < 650
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_11_17_len]; omega)]; exact case7MTree_11_17_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_11_17_len]; omega), case7MTree_11_17_len, Nat.sub_sub]
    simpa [show 471 + (650 - 471) = 650 by omega] using case7MTree_17_23_rk i (by omega) h2

private theorem case7MTree_0_23_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 827) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 471 then case7MTree_0_11_nb i h1 h else case7MTree_11_23_nb i (by omega) h2

private theorem case7MTree_0_23_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 827) :
    case7MTree_0_23.getD (i - 0) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_0_23
  by_cases h : i < 471
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_0_11_len]; omega)]; exact case7MTree_0_11_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_0_11_len]; omega), case7MTree_0_11_len, Nat.sub_sub]
    simpa [show 0 + (471 - 0) = 471 by omega] using case7MTree_11_23_mb i (by omega) h2

private theorem case7MTree_0_23_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 827) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_0_23.getD (i - 0) []) case7NPacked) = true := by
  unfold case7MTree_0_23
  by_cases h : i < 471
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_0_11_len]; omega)]; exact case7MTree_0_11_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_0_11_len]; omega), case7MTree_0_11_len, Nat.sub_sub]
    simpa [show 0 + (471 - 0) = 471 by omega] using case7MTree_11_23_rk i (by omega) h2

private theorem case7MTree_24_26_nb (i : ℕ) (h1 : 854 ≤ i) (h2 : i < 919) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 886 then case7NBound_c24 i h1 h else case7NBound_c25 i (by omega) h2

private theorem case7MTree_24_26_mb (i : ℕ) (h1 : 854 ≤ i) (h2 : i < 919) :
    case7MTree_24_26.getD (i - 854) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_24_26
  by_cases h : i < 886
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_24_len]; omega)]; exact case7MRow_bind_c24 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_24_len]; omega), case7MRows_24_len, Nat.sub_sub]
    simpa [show 854 + (886 - 854) = 886 by omega] using case7MRow_bind_c25 i (by omega) h2

private theorem case7MTree_24_26_rk (i : ℕ) (h1 : 854 ≤ i) (h2 : i < 919) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_24_26.getD (i - 854) []) case7NPacked) = true := by
  unfold case7MTree_24_26
  by_cases h : i < 886
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_24_len]; omega)]; exact case7Row_ok_c24 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_24_len]; omega), case7MRows_24_len, Nat.sub_sub]
    simpa [show 854 + (886 - 854) = 886 by omega] using case7Row_ok_c25 i (by omega) h2

private theorem case7MTree_23_26_nb (i : ℕ) (h1 : 827 ≤ i) (h2 : i < 919) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 854 then case7NBound_c23 i h1 h else case7MTree_24_26_nb i (by omega) h2

private theorem case7MTree_23_26_mb (i : ℕ) (h1 : 827 ≤ i) (h2 : i < 919) :
    case7MTree_23_26.getD (i - 827) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_23_26
  by_cases h : i < 854
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_23_len]; omega)]; exact case7MRow_bind_c23 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_23_len]; omega), case7MRows_23_len, Nat.sub_sub]
    simpa [show 827 + (854 - 827) = 854 by omega] using case7MTree_24_26_mb i (by omega) h2

private theorem case7MTree_23_26_rk (i : ℕ) (h1 : 827 ≤ i) (h2 : i < 919) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_23_26.getD (i - 827) []) case7NPacked) = true := by
  unfold case7MTree_23_26
  by_cases h : i < 854
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_23_len]; omega)]; exact case7Row_ok_c23 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_23_len]; omega), case7MRows_23_len, Nat.sub_sub]
    simpa [show 827 + (854 - 827) = 854 by omega] using case7MTree_24_26_rk i (by omega) h2

private theorem case7MTree_27_29_nb (i : ℕ) (h1 : 964 ≤ i) (h2 : i < 1034) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 1009 then case7NBound_c27 i h1 h else case7NBound_c28 i (by omega) h2

private theorem case7MTree_27_29_mb (i : ℕ) (h1 : 964 ≤ i) (h2 : i < 1034) :
    case7MTree_27_29.getD (i - 964) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_27_29
  by_cases h : i < 1009
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_27_len]; omega)]; exact case7MRow_bind_c27 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_27_len]; omega), case7MRows_27_len, Nat.sub_sub]
    simpa [show 964 + (1009 - 964) = 1009 by omega] using case7MRow_bind_c28 i (by omega) h2

private theorem case7MTree_27_29_rk (i : ℕ) (h1 : 964 ≤ i) (h2 : i < 1034) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_27_29.getD (i - 964) []) case7NPacked) = true := by
  unfold case7MTree_27_29
  by_cases h : i < 1009
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_27_len]; omega)]; exact case7Row_ok_c27 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_27_len]; omega), case7MRows_27_len, Nat.sub_sub]
    simpa [show 964 + (1009 - 964) = 1009 by omega] using case7Row_ok_c28 i (by omega) h2

private theorem case7MTree_26_29_nb (i : ℕ) (h1 : 919 ≤ i) (h2 : i < 1034) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 964 then case7NBound_c26 i h1 h else case7MTree_27_29_nb i (by omega) h2

private theorem case7MTree_26_29_mb (i : ℕ) (h1 : 919 ≤ i) (h2 : i < 1034) :
    case7MTree_26_29.getD (i - 919) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_26_29
  by_cases h : i < 964
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_26_len]; omega)]; exact case7MRow_bind_c26 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_26_len]; omega), case7MRows_26_len, Nat.sub_sub]
    simpa [show 919 + (964 - 919) = 964 by omega] using case7MTree_27_29_mb i (by omega) h2

private theorem case7MTree_26_29_rk (i : ℕ) (h1 : 919 ≤ i) (h2 : i < 1034) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_26_29.getD (i - 919) []) case7NPacked) = true := by
  unfold case7MTree_26_29
  by_cases h : i < 964
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_26_len]; omega)]; exact case7Row_ok_c26 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_26_len]; omega), case7MRows_26_len, Nat.sub_sub]
    simpa [show 919 + (964 - 919) = 964 by omega] using case7MTree_27_29_rk i (by omega) h2

private theorem case7MTree_23_29_nb (i : ℕ) (h1 : 827 ≤ i) (h2 : i < 1034) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 919 then case7MTree_23_26_nb i h1 h else case7MTree_26_29_nb i (by omega) h2

private theorem case7MTree_23_29_mb (i : ℕ) (h1 : 827 ≤ i) (h2 : i < 1034) :
    case7MTree_23_29.getD (i - 827) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_23_29
  by_cases h : i < 919
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_23_26_len]; omega)]; exact case7MTree_23_26_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_23_26_len]; omega), case7MTree_23_26_len, Nat.sub_sub]
    simpa [show 827 + (919 - 827) = 919 by omega] using case7MTree_26_29_mb i (by omega) h2

private theorem case7MTree_23_29_rk (i : ℕ) (h1 : 827 ≤ i) (h2 : i < 1034) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_23_29.getD (i - 827) []) case7NPacked) = true := by
  unfold case7MTree_23_29
  by_cases h : i < 919
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_23_26_len]; omega)]; exact case7MTree_23_26_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_23_26_len]; omega), case7MTree_23_26_len, Nat.sub_sub]
    simpa [show 827 + (919 - 827) = 919 by omega] using case7MTree_26_29_rk i (by omega) h2

private theorem case7MTree_30_32_nb (i : ℕ) (h1 : 1055 ≤ i) (h2 : i < 1145) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 1100 then case7NBound_c30 i h1 h else case7NBound_c31 i (by omega) h2

private theorem case7MTree_30_32_mb (i : ℕ) (h1 : 1055 ≤ i) (h2 : i < 1145) :
    case7MTree_30_32.getD (i - 1055) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_30_32
  by_cases h : i < 1100
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_30_len]; omega)]; exact case7MRow_bind_c30 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_30_len]; omega), case7MRows_30_len, Nat.sub_sub]
    simpa [show 1055 + (1100 - 1055) = 1100 by omega] using case7MRow_bind_c31 i (by omega) h2

private theorem case7MTree_30_32_rk (i : ℕ) (h1 : 1055 ≤ i) (h2 : i < 1145) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_30_32.getD (i - 1055) []) case7NPacked) = true := by
  unfold case7MTree_30_32
  by_cases h : i < 1100
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_30_len]; omega)]; exact case7Row_ok_c30 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_30_len]; omega), case7MRows_30_len, Nat.sub_sub]
    simpa [show 1055 + (1100 - 1055) = 1100 by omega] using case7Row_ok_c31 i (by omega) h2

private theorem case7MTree_29_32_nb (i : ℕ) (h1 : 1034 ≤ i) (h2 : i < 1145) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 1055 then case7NBound_c29 i h1 h else case7MTree_30_32_nb i (by omega) h2

private theorem case7MTree_29_32_mb (i : ℕ) (h1 : 1034 ≤ i) (h2 : i < 1145) :
    case7MTree_29_32.getD (i - 1034) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_29_32
  by_cases h : i < 1055
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_29_len]; omega)]; exact case7MRow_bind_c29 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_29_len]; omega), case7MRows_29_len, Nat.sub_sub]
    simpa [show 1034 + (1055 - 1034) = 1055 by omega] using case7MTree_30_32_mb i (by omega) h2

private theorem case7MTree_29_32_rk (i : ℕ) (h1 : 1034 ≤ i) (h2 : i < 1145) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_29_32.getD (i - 1034) []) case7NPacked) = true := by
  unfold case7MTree_29_32
  by_cases h : i < 1055
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_29_len]; omega)]; exact case7Row_ok_c29 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_29_len]; omega), case7MRows_29_len, Nat.sub_sub]
    simpa [show 1034 + (1055 - 1034) = 1055 by omega] using case7MTree_30_32_rk i (by omega) h2

private theorem case7MTree_33_35_nb (i : ℕ) (h1 : 1171 ≤ i) (h2 : i < 1234) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 1193 then case7NBound_c33 i h1 h else case7NBound_c34 i (by omega) h2

private theorem case7MTree_33_35_mb (i : ℕ) (h1 : 1171 ≤ i) (h2 : i < 1234) :
    case7MTree_33_35.getD (i - 1171) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_33_35
  by_cases h : i < 1193
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_33_len]; omega)]; exact case7MRow_bind_c33 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_33_len]; omega), case7MRows_33_len, Nat.sub_sub]
    simpa [show 1171 + (1193 - 1171) = 1193 by omega] using case7MRow_bind_c34 i (by omega) h2

private theorem case7MTree_33_35_rk (i : ℕ) (h1 : 1171 ≤ i) (h2 : i < 1234) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_33_35.getD (i - 1171) []) case7NPacked) = true := by
  unfold case7MTree_33_35
  by_cases h : i < 1193
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_33_len]; omega)]; exact case7Row_ok_c33 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_33_len]; omega), case7MRows_33_len, Nat.sub_sub]
    simpa [show 1171 + (1193 - 1171) = 1193 by omega] using case7Row_ok_c34 i (by omega) h2

private theorem case7MTree_32_35_nb (i : ℕ) (h1 : 1145 ≤ i) (h2 : i < 1234) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 1171 then case7NBound_c32 i h1 h else case7MTree_33_35_nb i (by omega) h2

private theorem case7MTree_32_35_mb (i : ℕ) (h1 : 1145 ≤ i) (h2 : i < 1234) :
    case7MTree_32_35.getD (i - 1145) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_32_35
  by_cases h : i < 1171
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_32_len]; omega)]; exact case7MRow_bind_c32 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_32_len]; omega), case7MRows_32_len, Nat.sub_sub]
    simpa [show 1145 + (1171 - 1145) = 1171 by omega] using case7MTree_33_35_mb i (by omega) h2

private theorem case7MTree_32_35_rk (i : ℕ) (h1 : 1145 ≤ i) (h2 : i < 1234) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_32_35.getD (i - 1145) []) case7NPacked) = true := by
  unfold case7MTree_32_35
  by_cases h : i < 1171
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_32_len]; omega)]; exact case7Row_ok_c32 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_32_len]; omega), case7MRows_32_len, Nat.sub_sub]
    simpa [show 1145 + (1171 - 1145) = 1171 by omega] using case7MTree_33_35_rk i (by omega) h2

private theorem case7MTree_29_35_nb (i : ℕ) (h1 : 1034 ≤ i) (h2 : i < 1234) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 1145 then case7MTree_29_32_nb i h1 h else case7MTree_32_35_nb i (by omega) h2

private theorem case7MTree_29_35_mb (i : ℕ) (h1 : 1034 ≤ i) (h2 : i < 1234) :
    case7MTree_29_35.getD (i - 1034) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_29_35
  by_cases h : i < 1145
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_29_32_len]; omega)]; exact case7MTree_29_32_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_29_32_len]; omega), case7MTree_29_32_len, Nat.sub_sub]
    simpa [show 1034 + (1145 - 1034) = 1145 by omega] using case7MTree_32_35_mb i (by omega) h2

private theorem case7MTree_29_35_rk (i : ℕ) (h1 : 1034 ≤ i) (h2 : i < 1234) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_29_35.getD (i - 1034) []) case7NPacked) = true := by
  unfold case7MTree_29_35
  by_cases h : i < 1145
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_29_32_len]; omega)]; exact case7MTree_29_32_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_29_32_len]; omega), case7MTree_29_32_len, Nat.sub_sub]
    simpa [show 1034 + (1145 - 1034) = 1145 by omega] using case7MTree_32_35_rk i (by omega) h2

private theorem case7MTree_23_35_nb (i : ℕ) (h1 : 827 ≤ i) (h2 : i < 1234) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 1034 then case7MTree_23_29_nb i h1 h else case7MTree_29_35_nb i (by omega) h2

private theorem case7MTree_23_35_mb (i : ℕ) (h1 : 827 ≤ i) (h2 : i < 1234) :
    case7MTree_23_35.getD (i - 827) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_23_35
  by_cases h : i < 1034
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_23_29_len]; omega)]; exact case7MTree_23_29_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_23_29_len]; omega), case7MTree_23_29_len, Nat.sub_sub]
    simpa [show 827 + (1034 - 827) = 1034 by omega] using case7MTree_29_35_mb i (by omega) h2

private theorem case7MTree_23_35_rk (i : ℕ) (h1 : 827 ≤ i) (h2 : i < 1234) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_23_35.getD (i - 827) []) case7NPacked) = true := by
  unfold case7MTree_23_35
  by_cases h : i < 1034
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_23_29_len]; omega)]; exact case7MTree_23_29_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_23_29_len]; omega), case7MTree_23_29_len, Nat.sub_sub]
    simpa [show 827 + (1034 - 827) = 1034 by omega] using case7MTree_29_35_rk i (by omega) h2

private theorem case7MTree_36_38_nb (i : ℕ) (h1 : 1279 ≤ i) (h2 : i < 1326) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 1303 then case7NBound_c36 i h1 h else case7NBound_c37 i (by omega) h2

private theorem case7MTree_36_38_mb (i : ℕ) (h1 : 1279 ≤ i) (h2 : i < 1326) :
    case7MTree_36_38.getD (i - 1279) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_36_38
  by_cases h : i < 1303
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_36_len]; omega)]; exact case7MRow_bind_c36 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_36_len]; omega), case7MRows_36_len, Nat.sub_sub]
    simpa [show 1279 + (1303 - 1279) = 1303 by omega] using case7MRow_bind_c37 i (by omega) h2

private theorem case7MTree_36_38_rk (i : ℕ) (h1 : 1279 ≤ i) (h2 : i < 1326) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_36_38.getD (i - 1279) []) case7NPacked) = true := by
  unfold case7MTree_36_38
  by_cases h : i < 1303
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_36_len]; omega)]; exact case7Row_ok_c36 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_36_len]; omega), case7MRows_36_len, Nat.sub_sub]
    simpa [show 1279 + (1303 - 1279) = 1303 by omega] using case7Row_ok_c37 i (by omega) h2

private theorem case7MTree_35_38_nb (i : ℕ) (h1 : 1234 ≤ i) (h2 : i < 1326) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 1279 then case7NBound_c35 i h1 h else case7MTree_36_38_nb i (by omega) h2

private theorem case7MTree_35_38_mb (i : ℕ) (h1 : 1234 ≤ i) (h2 : i < 1326) :
    case7MTree_35_38.getD (i - 1234) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_35_38
  by_cases h : i < 1279
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_35_len]; omega)]; exact case7MRow_bind_c35 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_35_len]; omega), case7MRows_35_len, Nat.sub_sub]
    simpa [show 1234 + (1279 - 1234) = 1279 by omega] using case7MTree_36_38_mb i (by omega) h2

private theorem case7MTree_35_38_rk (i : ℕ) (h1 : 1234 ≤ i) (h2 : i < 1326) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_35_38.getD (i - 1234) []) case7NPacked) = true := by
  unfold case7MTree_35_38
  by_cases h : i < 1279
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_35_len]; omega)]; exact case7Row_ok_c35 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_35_len]; omega), case7MRows_35_len, Nat.sub_sub]
    simpa [show 1234 + (1279 - 1234) = 1279 by omega] using case7MTree_36_38_rk i (by omega) h2

private theorem case7MTree_39_41_nb (i : ℕ) (h1 : 1363 ≤ i) (h2 : i < 1410) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 1388 then case7NBound_c39 i h1 h else case7NBound_c40 i (by omega) h2

private theorem case7MTree_39_41_mb (i : ℕ) (h1 : 1363 ≤ i) (h2 : i < 1410) :
    case7MTree_39_41.getD (i - 1363) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_39_41
  by_cases h : i < 1388
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_39_len]; omega)]; exact case7MRow_bind_c39 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_39_len]; omega), case7MRows_39_len, Nat.sub_sub]
    simpa [show 1363 + (1388 - 1363) = 1388 by omega] using case7MRow_bind_c40 i (by omega) h2

private theorem case7MTree_39_41_rk (i : ℕ) (h1 : 1363 ≤ i) (h2 : i < 1410) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_39_41.getD (i - 1363) []) case7NPacked) = true := by
  unfold case7MTree_39_41
  by_cases h : i < 1388
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_39_len]; omega)]; exact case7Row_ok_c39 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_39_len]; omega), case7MRows_39_len, Nat.sub_sub]
    simpa [show 1363 + (1388 - 1363) = 1388 by omega] using case7Row_ok_c40 i (by omega) h2

private theorem case7MTree_38_41_nb (i : ℕ) (h1 : 1326 ≤ i) (h2 : i < 1410) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 1363 then case7NBound_c38 i h1 h else case7MTree_39_41_nb i (by omega) h2

private theorem case7MTree_38_41_mb (i : ℕ) (h1 : 1326 ≤ i) (h2 : i < 1410) :
    case7MTree_38_41.getD (i - 1326) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_38_41
  by_cases h : i < 1363
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_38_len]; omega)]; exact case7MRow_bind_c38 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_38_len]; omega), case7MRows_38_len, Nat.sub_sub]
    simpa [show 1326 + (1363 - 1326) = 1363 by omega] using case7MTree_39_41_mb i (by omega) h2

private theorem case7MTree_38_41_rk (i : ℕ) (h1 : 1326 ≤ i) (h2 : i < 1410) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_38_41.getD (i - 1326) []) case7NPacked) = true := by
  unfold case7MTree_38_41
  by_cases h : i < 1363
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_38_len]; omega)]; exact case7Row_ok_c38 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_38_len]; omega), case7MRows_38_len, Nat.sub_sub]
    simpa [show 1326 + (1363 - 1326) = 1363 by omega] using case7MTree_39_41_rk i (by omega) h2

private theorem case7MTree_35_41_nb (i : ℕ) (h1 : 1234 ≤ i) (h2 : i < 1410) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 1326 then case7MTree_35_38_nb i h1 h else case7MTree_38_41_nb i (by omega) h2

private theorem case7MTree_35_41_mb (i : ℕ) (h1 : 1234 ≤ i) (h2 : i < 1410) :
    case7MTree_35_41.getD (i - 1234) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_35_41
  by_cases h : i < 1326
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_35_38_len]; omega)]; exact case7MTree_35_38_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_35_38_len]; omega), case7MTree_35_38_len, Nat.sub_sub]
    simpa [show 1234 + (1326 - 1234) = 1326 by omega] using case7MTree_38_41_mb i (by omega) h2

private theorem case7MTree_35_41_rk (i : ℕ) (h1 : 1234 ≤ i) (h2 : i < 1410) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_35_41.getD (i - 1234) []) case7NPacked) = true := by
  unfold case7MTree_35_41
  by_cases h : i < 1326
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_35_38_len]; omega)]; exact case7MTree_35_38_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_35_38_len]; omega), case7MTree_35_38_len, Nat.sub_sub]
    simpa [show 1234 + (1326 - 1234) = 1326 by omega] using case7MTree_38_41_rk i (by omega) h2

private theorem case7MTree_42_44_nb (i : ℕ) (h1 : 1447 ≤ i) (h2 : i < 1505) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 1472 then case7NBound_c42 i h1 h else case7NBound_c43 i (by omega) h2

private theorem case7MTree_42_44_mb (i : ℕ) (h1 : 1447 ≤ i) (h2 : i < 1505) :
    case7MTree_42_44.getD (i - 1447) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_42_44
  by_cases h : i < 1472
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_42_len]; omega)]; exact case7MRow_bind_c42 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_42_len]; omega), case7MRows_42_len, Nat.sub_sub]
    simpa [show 1447 + (1472 - 1447) = 1472 by omega] using case7MRow_bind_c43 i (by omega) h2

private theorem case7MTree_42_44_rk (i : ℕ) (h1 : 1447 ≤ i) (h2 : i < 1505) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_42_44.getD (i - 1447) []) case7NPacked) = true := by
  unfold case7MTree_42_44
  by_cases h : i < 1472
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_42_len]; omega)]; exact case7Row_ok_c42 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_42_len]; omega), case7MRows_42_len, Nat.sub_sub]
    simpa [show 1447 + (1472 - 1447) = 1472 by omega] using case7Row_ok_c43 i (by omega) h2

private theorem case7MTree_41_44_nb (i : ℕ) (h1 : 1410 ≤ i) (h2 : i < 1505) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 1447 then case7NBound_c41 i h1 h else case7MTree_42_44_nb i (by omega) h2

private theorem case7MTree_41_44_mb (i : ℕ) (h1 : 1410 ≤ i) (h2 : i < 1505) :
    case7MTree_41_44.getD (i - 1410) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_41_44
  by_cases h : i < 1447
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_41_len]; omega)]; exact case7MRow_bind_c41 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_41_len]; omega), case7MRows_41_len, Nat.sub_sub]
    simpa [show 1410 + (1447 - 1410) = 1447 by omega] using case7MTree_42_44_mb i (by omega) h2

private theorem case7MTree_41_44_rk (i : ℕ) (h1 : 1410 ≤ i) (h2 : i < 1505) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_41_44.getD (i - 1410) []) case7NPacked) = true := by
  unfold case7MTree_41_44
  by_cases h : i < 1447
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_41_len]; omega)]; exact case7Row_ok_c41 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_41_len]; omega), case7MRows_41_len, Nat.sub_sub]
    simpa [show 1410 + (1447 - 1410) = 1447 by omega] using case7MTree_42_44_rk i (by omega) h2

private theorem case7MTree_45_47_nb (i : ℕ) (h1 : 1536 ≤ i) (h2 : i < 1601) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 1567 then case7NBound_c45 i h1 h else case7NBound_c46 i (by omega) h2

private theorem case7MTree_45_47_mb (i : ℕ) (h1 : 1536 ≤ i) (h2 : i < 1601) :
    case7MTree_45_47.getD (i - 1536) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_45_47
  by_cases h : i < 1567
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_45_len]; omega)]; exact case7MRow_bind_c45 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_45_len]; omega), case7MRows_45_len, Nat.sub_sub]
    simpa [show 1536 + (1567 - 1536) = 1567 by omega] using case7MRow_bind_c46 i (by omega) h2

private theorem case7MTree_45_47_rk (i : ℕ) (h1 : 1536 ≤ i) (h2 : i < 1601) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_45_47.getD (i - 1536) []) case7NPacked) = true := by
  unfold case7MTree_45_47
  by_cases h : i < 1567
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_45_len]; omega)]; exact case7Row_ok_c45 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_45_len]; omega), case7MRows_45_len, Nat.sub_sub]
    simpa [show 1536 + (1567 - 1536) = 1567 by omega] using case7Row_ok_c46 i (by omega) h2

private theorem case7MTree_44_47_nb (i : ℕ) (h1 : 1505 ≤ i) (h2 : i < 1601) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 1536 then case7NBound_c44 i h1 h else case7MTree_45_47_nb i (by omega) h2

private theorem case7MTree_44_47_mb (i : ℕ) (h1 : 1505 ≤ i) (h2 : i < 1601) :
    case7MTree_44_47.getD (i - 1505) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_44_47
  by_cases h : i < 1536
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_44_len]; omega)]; exact case7MRow_bind_c44 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_44_len]; omega), case7MRows_44_len, Nat.sub_sub]
    simpa [show 1505 + (1536 - 1505) = 1536 by omega] using case7MTree_45_47_mb i (by omega) h2

private theorem case7MTree_44_47_rk (i : ℕ) (h1 : 1505 ≤ i) (h2 : i < 1601) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_44_47.getD (i - 1505) []) case7NPacked) = true := by
  unfold case7MTree_44_47
  by_cases h : i < 1536
  · rw [getD_append_left_eq _ _ _ (by rw [case7MRows_44_len]; omega)]; exact case7Row_ok_c44 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MRows_44_len]; omega), case7MRows_44_len, Nat.sub_sub]
    simpa [show 1505 + (1536 - 1505) = 1536 by omega] using case7MTree_45_47_rk i (by omega) h2

private theorem case7MTree_41_47_nb (i : ℕ) (h1 : 1410 ≤ i) (h2 : i < 1601) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 1505 then case7MTree_41_44_nb i h1 h else case7MTree_44_47_nb i (by omega) h2

private theorem case7MTree_41_47_mb (i : ℕ) (h1 : 1410 ≤ i) (h2 : i < 1601) :
    case7MTree_41_47.getD (i - 1410) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_41_47
  by_cases h : i < 1505
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_41_44_len]; omega)]; exact case7MTree_41_44_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_41_44_len]; omega), case7MTree_41_44_len, Nat.sub_sub]
    simpa [show 1410 + (1505 - 1410) = 1505 by omega] using case7MTree_44_47_mb i (by omega) h2

private theorem case7MTree_41_47_rk (i : ℕ) (h1 : 1410 ≤ i) (h2 : i < 1601) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_41_47.getD (i - 1410) []) case7NPacked) = true := by
  unfold case7MTree_41_47
  by_cases h : i < 1505
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_41_44_len]; omega)]; exact case7MTree_41_44_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_41_44_len]; omega), case7MTree_41_44_len, Nat.sub_sub]
    simpa [show 1410 + (1505 - 1410) = 1505 by omega] using case7MTree_44_47_rk i (by omega) h2

private theorem case7MTree_35_47_nb (i : ℕ) (h1 : 1234 ≤ i) (h2 : i < 1601) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 1410 then case7MTree_35_41_nb i h1 h else case7MTree_41_47_nb i (by omega) h2

private theorem case7MTree_35_47_mb (i : ℕ) (h1 : 1234 ≤ i) (h2 : i < 1601) :
    case7MTree_35_47.getD (i - 1234) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_35_47
  by_cases h : i < 1410
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_35_41_len]; omega)]; exact case7MTree_35_41_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_35_41_len]; omega), case7MTree_35_41_len, Nat.sub_sub]
    simpa [show 1234 + (1410 - 1234) = 1410 by omega] using case7MTree_41_47_mb i (by omega) h2

private theorem case7MTree_35_47_rk (i : ℕ) (h1 : 1234 ≤ i) (h2 : i < 1601) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_35_47.getD (i - 1234) []) case7NPacked) = true := by
  unfold case7MTree_35_47
  by_cases h : i < 1410
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_35_41_len]; omega)]; exact case7MTree_35_41_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_35_41_len]; omega), case7MTree_35_41_len, Nat.sub_sub]
    simpa [show 1234 + (1410 - 1234) = 1410 by omega] using case7MTree_41_47_rk i (by omega) h2

private theorem case7MTree_23_47_nb (i : ℕ) (h1 : 827 ≤ i) (h2 : i < 1601) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 1234 then case7MTree_23_35_nb i h1 h else case7MTree_35_47_nb i (by omega) h2

private theorem case7MTree_23_47_mb (i : ℕ) (h1 : 827 ≤ i) (h2 : i < 1601) :
    case7MTree_23_47.getD (i - 827) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_23_47
  by_cases h : i < 1234
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_23_35_len]; omega)]; exact case7MTree_23_35_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_23_35_len]; omega), case7MTree_23_35_len, Nat.sub_sub]
    simpa [show 827 + (1234 - 827) = 1234 by omega] using case7MTree_35_47_mb i (by omega) h2

private theorem case7MTree_23_47_rk (i : ℕ) (h1 : 827 ≤ i) (h2 : i < 1601) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_23_47.getD (i - 827) []) case7NPacked) = true := by
  unfold case7MTree_23_47
  by_cases h : i < 1234
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_23_35_len]; omega)]; exact case7MTree_23_35_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_23_35_len]; omega), case7MTree_23_35_len, Nat.sub_sub]
    simpa [show 827 + (1234 - 827) = 1234 by omega] using case7MTree_35_47_rk i (by omega) h2

private theorem case7MTree_0_47_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1601) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true :=
  if h : i < 827 then case7MTree_0_23_nb i h1 h else case7MTree_23_47_nb i (by omega) h2

private theorem case7MTree_0_47_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1601) :
    case7MTree_0_47.getD (i - 0) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case7MTree_0_47
  by_cases h : i < 827
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_0_23_len]; omega)]; exact case7MTree_0_23_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_0_23_len]; omega), case7MTree_0_23_len, Nat.sub_sub]
    simpa [show 0 + (827 - 0) = 827 by omega] using case7MTree_23_47_mb i (by omega) h2

private theorem case7MTree_0_47_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1601) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MTree_0_47.getD (i - 0) []) case7NPacked) = true := by
  unfold case7MTree_0_47
  by_cases h : i < 827
  · rw [getD_append_left_eq _ _ _ (by rw [case7MTree_0_23_len]; omega)]; exact case7MTree_0_23_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case7MTree_0_23_len]; omega), case7MTree_0_23_len, Nat.sub_sub]
    simpa [show 0 + (827 - 0) = 827 by omega] using case7MTree_23_47_rk i (by omega) h2

private theorem case7NPacked_all_ok : ∀ x ∈ case7NPacked, checkLimbBoundB 32 4294967296 1009 1601 x = true := by
  intro x hx
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
  have hi' : i < 1601 := by simpa [case7NPacked_length] using hi
  have hx_eq : x = case7NPacked.getD i 0 := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hx_eq]; exact case7MTree_0_47_nb i (Nat.zero_le _) hi'

private theorem case7N_bound : ∀ r ∈ case7N, ∀ b ∈ r, b < 1009 := by
  intro r hr b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
  exact (checkLimbBoundB_sound 32 4294967296 1009 (by norm_num) (by omega) (by omega) 1601 x (case7NPacked_all_ok x hx)).1 j

private theorem case7NPacked_eq_map_gen (w : ℕ) (l : List ℕ)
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

private theorem case7NPacked_eq_map : case7NPacked = case7N.map (packLimbs 32) :=
  case7NPacked_eq_map_gen 1601 case7NPacked case7NPacked_all_ok

private theorem case7MRow_getD_bind (i : ℕ) (hi : i < 1601) :
    case7MRows.getD i [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  simpa using case7MTree_0_47_mb i (Nat.zero_le _) hi

private theorem case7_row_checks : ∀ i : ℕ, i < 1601 →
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows.getD i []) case7NPacked) = true := fun i hi => by
  simpa using case7MTree_0_47_rk i (Nat.zero_le _) hi

private theorem case7MRows_len : ∀ r ∈ case7MRows, r.length ≤ 1601 := by
  intro r hr
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 1601 := by simpa [case7MRows_length] using hi
  have hr_eq : r = case7MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case7MRow_getD_bind i hi', List.length_map, case7PivLow_length]

private theorem case7MRows_bound : ∀ r ∈ case7MRows, ∀ a ∈ r, a < 1009 := by
  intro r hr a ha
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 1601 := by simpa [case7MRows_length] using hi
  have hr_eq : r = case7MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case7MRow_getD_bind i hi'] at ha
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp ha
  unfold entryMod53
  have hlt := Int.emod_lt_of_pos (entryInt53 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (0 : ℤ) < 1009)
  have hnn := Int.emod_nonneg (entryInt53 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (1009 : ℤ) ≠ 0)
  exact (Int.toNat_lt hnn).mpr hlt

private theorem case7M_bind (i j : Fin 1601) :
    (case7MRows.getD i.val []).getD j.val 0 =
      entryMod53 1009 case7.n case7.V (case7Rows.getD i.val ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)
        (case7Low.getD (case7Cols j).val ⟨0, 0, 0⟩) := by
  rw [case7MRow_getD_bind i.val i.isLt]
  have hj : j.val < case7PivLow.length := by rw [case7PivLow_length]; exact j.isLt
  simp only [case7]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
    ← List.getD_eq_getElem case7PivLow ⟨0, 0, 0⟩ hj, case7PivLow_getD j]

theorem fiveThreeWitness_case7 {K : Type*} [Field K] [CharZero K] [DecidableEq K] :
    FiveThreeWitness K case7 :=
  fiveThreeWitness_of_row_checks_B case7_valid (R := 1601) (N := 1605) (p := 1009) (B := 32) (base := 4294967296)
    (by omega) (by norm_num) case7Cols case7Cols_inj
    case7Low case7Low_length case7Low_nodup case7Low_all_lower
    case7Rows case7Rows_length (expectedAllRows53_cover case7_valid case7Rows_eq_expected)
    case7MRows case7N case7MRows_length case7N_length case7MRows_len
    case7MRows_bound case7N_bound (by norm_num)
    case7M_bind case7NPacked case7NPacked_eq_map case7_row_checks

/-- Unconditional exclusion of slope cell `(7/4, 11/6)` for 5+3. -/
theorem fiveThree_case7_excludes {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    (F G : InfinityPoleMap K)
    (hPoles : F.poles = G.poles)
    (hE : (((F.marks (labelsFive K) \ G.marks (labelsThree K)).card +
      (G.marks (labelsThree K) \ F.marks (labelsFive K)).card : ℕ) : ℤ) ≤ 2 - (F.b : ℤ))
    (hz_fin : ∀ q ∈ F.poles,
      InSlopeCell case7.left case7.right
        ((rootMultiplicity q G.map.denom : ℚ) / (rootMultiplicity q F.map.denom : ℚ)))
    (hz_inf : InSlopeCell case7.left case7.right
      (((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ))) : False :=
  fiveThree_firstOrder_excludes case7_mem fiveThreeWitness_case7 F G hPoles hE hz_fin hz_inf

end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.fiveThreeWitness_case7
#print axioms Conjectures.Erdos.P931.fiveThree_case7_excludes
