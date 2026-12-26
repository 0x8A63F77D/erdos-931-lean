module
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check0
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check1
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check2
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check3
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check4
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check5
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check6
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check7
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check8
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check9
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check10
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check11
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check12
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check13
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check14
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check15
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check16
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check17
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check18
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check19
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check20
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check21
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check22
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check23
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check24
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check25
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check26
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check27
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check28
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check29
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check30
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check31
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check32
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check33
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check34
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check35
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check36
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check37
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check38
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check39
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check40
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check41
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check42
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check43
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check44
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check45
public import Erdos931.FiveThree.Case6.FiveThreeCase6Check46

@[expose] public section

/-!
# Verified Case 6 (`(7/4, 7/4)`) of Proposition 5.1 for Erdős #931 (5+3)

Assembles 47 adaptive kernel-checked mod-1009 inverse chunks
(1601×1601, `B=32`-bit limbs) with `FiveThreeGenBridge`,
`FiveThreeFirstOrder`, and `FiveThreeWeights`. Zero `sorry`, zero
`native_decide`, zero extra axioms.
-/

namespace Conjectures.Erdos.P931
open Polynomial

private def case6MTree_0_2 : List (List ℕ) := case6MRows_0 ++ case6MRows_1
private theorem case6MTree_0_2_len : case6MTree_0_2.length = 90 := by simp only [case6MTree_0_2, List.length_append, case6MRows_0_len, case6MRows_1_len]
private def case6MTree_3_5 : List (List ℕ) := case6MRows_3 ++ case6MRows_4
private theorem case6MTree_3_5_len : case6MTree_3_5.length = 90 := by simp only [case6MTree_3_5, List.length_append, case6MRows_3_len, case6MRows_4_len]
private def case6MTree_2_5 : List (List ℕ) := case6MRows_2 ++ case6MTree_3_5
private theorem case6MTree_2_5_len : case6MTree_2_5.length = 135 := by simp only [case6MTree_2_5, List.length_append, case6MRows_2_len, case6MTree_3_5_len]
private def case6MTree_0_5 : List (List ℕ) := case6MTree_0_2 ++ case6MTree_2_5
private theorem case6MTree_0_5_len : case6MTree_0_5.length = 225 := by simp only [case6MTree_0_5, List.length_append, case6MTree_0_2_len, case6MTree_2_5_len]
private def case6MTree_6_8 : List (List ℕ) := case6MRows_6 ++ case6MRows_7
private theorem case6MTree_6_8_len : case6MTree_6_8.length = 89 := by simp only [case6MTree_6_8, List.length_append, case6MRows_6_len, case6MRows_7_len]
private def case6MTree_5_8 : List (List ℕ) := case6MRows_5 ++ case6MTree_6_8
private theorem case6MTree_5_8_len : case6MTree_5_8.length = 134 := by simp only [case6MTree_5_8, List.length_append, case6MRows_5_len, case6MTree_6_8_len]
private def case6MTree_9_11 : List (List ℕ) := case6MRows_9 ++ case6MRows_10
private theorem case6MTree_9_11_len : case6MTree_9_11.length = 90 := by simp only [case6MTree_9_11, List.length_append, case6MRows_9_len, case6MRows_10_len]
private def case6MTree_8_11 : List (List ℕ) := case6MRows_8 ++ case6MTree_9_11
private theorem case6MTree_8_11_len : case6MTree_8_11.length = 113 := by simp only [case6MTree_8_11, List.length_append, case6MRows_8_len, case6MTree_9_11_len]
private def case6MTree_5_11 : List (List ℕ) := case6MTree_5_8 ++ case6MTree_8_11
private theorem case6MTree_5_11_len : case6MTree_5_11.length = 247 := by simp only [case6MTree_5_11, List.length_append, case6MTree_5_8_len, case6MTree_8_11_len]
private def case6MTree_0_11 : List (List ℕ) := case6MTree_0_5 ++ case6MTree_5_11
private theorem case6MTree_0_11_len : case6MTree_0_11.length = 472 := by simp only [case6MTree_0_11, List.length_append, case6MTree_0_5_len, case6MTree_5_11_len]
private def case6MTree_12_14 : List (List ℕ) := case6MRows_12 ++ case6MRows_13
private theorem case6MTree_12_14_len : case6MTree_12_14.length = 43 := by simp only [case6MTree_12_14, List.length_append, case6MRows_12_len, case6MRows_13_len]
private def case6MTree_11_14 : List (List ℕ) := case6MRows_11 ++ case6MTree_12_14
private theorem case6MTree_11_14_len : case6MTree_11_14.length = 77 := by simp only [case6MTree_11_14, List.length_append, case6MRows_11_len, case6MTree_12_14_len]
private def case6MTree_15_17 : List (List ℕ) := case6MRows_15 ++ case6MRows_16
private theorem case6MTree_15_17_len : case6MTree_15_17.length = 58 := by simp only [case6MTree_15_17, List.length_append, case6MRows_15_len, case6MRows_16_len]
private def case6MTree_14_17 : List (List ℕ) := case6MRows_14 ++ case6MTree_15_17
private theorem case6MTree_14_17_len : case6MTree_14_17.length = 103 := by simp only [case6MTree_14_17, List.length_append, case6MRows_14_len, case6MTree_15_17_len]
private def case6MTree_11_17 : List (List ℕ) := case6MTree_11_14 ++ case6MTree_14_17
private theorem case6MTree_11_17_len : case6MTree_11_17.length = 180 := by simp only [case6MTree_11_17, List.length_append, case6MTree_11_14_len, case6MTree_14_17_len]
private def case6MTree_18_20 : List (List ℕ) := case6MRows_18 ++ case6MRows_19
private theorem case6MTree_18_20_len : case6MTree_18_20.length = 63 := by simp only [case6MTree_18_20, List.length_append, case6MRows_18_len, case6MRows_19_len]
private def case6MTree_17_20 : List (List ℕ) := case6MRows_17 ++ case6MTree_18_20
private theorem case6MTree_17_20_len : case6MTree_17_20.length = 85 := by simp only [case6MTree_17_20, List.length_append, case6MRows_17_len, case6MTree_18_20_len]
private def case6MTree_21_23 : List (List ℕ) := case6MRows_21 ++ case6MRows_22
private theorem case6MTree_21_23_len : case6MTree_21_23.length = 66 := by simp only [case6MTree_21_23, List.length_append, case6MRows_21_len, case6MRows_22_len]
private def case6MTree_20_23 : List (List ℕ) := case6MRows_20 ++ case6MTree_21_23
private theorem case6MTree_20_23_len : case6MTree_20_23.length = 94 := by simp only [case6MTree_20_23, List.length_append, case6MRows_20_len, case6MTree_21_23_len]
private def case6MTree_17_23 : List (List ℕ) := case6MTree_17_20 ++ case6MTree_20_23
private theorem case6MTree_17_23_len : case6MTree_17_23.length = 179 := by simp only [case6MTree_17_23, List.length_append, case6MTree_17_20_len, case6MTree_20_23_len]
private def case6MTree_11_23 : List (List ℕ) := case6MTree_11_17 ++ case6MTree_17_23
private theorem case6MTree_11_23_len : case6MTree_11_23.length = 359 := by simp only [case6MTree_11_23, List.length_append, case6MTree_11_17_len, case6MTree_17_23_len]
private def case6MTree_0_23 : List (List ℕ) := case6MTree_0_11 ++ case6MTree_11_23
private theorem case6MTree_0_23_len : case6MTree_0_23.length = 831 := by simp only [case6MTree_0_23, List.length_append, case6MTree_0_11_len, case6MTree_11_23_len]
private def case6MTree_24_26 : List (List ℕ) := case6MRows_24 ++ case6MRows_25
private theorem case6MTree_24_26_len : case6MTree_24_26.length = 66 := by simp only [case6MTree_24_26, List.length_append, case6MRows_24_len, case6MRows_25_len]
private def case6MTree_23_26 : List (List ℕ) := case6MRows_23 ++ case6MTree_24_26
private theorem case6MTree_23_26_len : case6MTree_23_26.length = 91 := by simp only [case6MTree_23_26, List.length_append, case6MRows_23_len, case6MTree_24_26_len]
private def case6MTree_27_29 : List (List ℕ) := case6MRows_27 ++ case6MRows_28
private theorem case6MTree_27_29_len : case6MTree_27_29.length = 69 := by simp only [case6MTree_27_29, List.length_append, case6MRows_27_len, case6MRows_28_len]
private def case6MTree_26_29 : List (List ℕ) := case6MRows_26 ++ case6MTree_27_29
private theorem case6MTree_26_29_len : case6MTree_26_29.length = 114 := by simp only [case6MTree_26_29, List.length_append, case6MRows_26_len, case6MTree_27_29_len]
private def case6MTree_23_29 : List (List ℕ) := case6MTree_23_26 ++ case6MTree_26_29
private theorem case6MTree_23_29_len : case6MTree_23_29.length = 205 := by simp only [case6MTree_23_29, List.length_append, case6MTree_23_26_len, case6MTree_26_29_len]
private def case6MTree_30_32 : List (List ℕ) := case6MRows_30 ++ case6MRows_31
private theorem case6MTree_30_32_len : case6MTree_30_32.length = 90 := by simp only [case6MTree_30_32, List.length_append, case6MRows_30_len, case6MRows_31_len]
private def case6MTree_29_32 : List (List ℕ) := case6MRows_29 ++ case6MTree_30_32
private theorem case6MTree_29_32_len : case6MTree_29_32.length = 111 := by simp only [case6MTree_29_32, List.length_append, case6MRows_29_len, case6MTree_30_32_len]
private def case6MTree_33_35 : List (List ℕ) := case6MRows_33 ++ case6MRows_34
private theorem case6MTree_33_35_len : case6MTree_33_35.length = 66 := by simp only [case6MTree_33_35, List.length_append, case6MRows_33_len, case6MRows_34_len]
private def case6MTree_32_35 : List (List ℕ) := case6MRows_32 ++ case6MTree_33_35
private theorem case6MTree_32_35_len : case6MTree_32_35.length = 92 := by simp only [case6MTree_32_35, List.length_append, case6MRows_32_len, case6MTree_33_35_len]
private def case6MTree_29_35 : List (List ℕ) := case6MTree_29_32 ++ case6MTree_32_35
private theorem case6MTree_29_35_len : case6MTree_29_35.length = 203 := by simp only [case6MTree_29_35, List.length_append, case6MTree_29_32_len, case6MTree_32_35_len]
private def case6MTree_23_35 : List (List ℕ) := case6MTree_23_29 ++ case6MTree_29_35
private theorem case6MTree_23_35_len : case6MTree_23_35.length = 408 := by simp only [case6MTree_23_35, List.length_append, case6MTree_23_29_len, case6MTree_29_35_len]
private def case6MTree_36_38 : List (List ℕ) := case6MRows_36 ++ case6MRows_37
private theorem case6MTree_36_38_len : case6MTree_36_38.length = 46 := by simp only [case6MTree_36_38, List.length_append, case6MRows_36_len, case6MRows_37_len]
private def case6MTree_35_38 : List (List ℕ) := case6MRows_35 ++ case6MTree_36_38
private theorem case6MTree_35_38_len : case6MTree_35_38.length = 90 := by simp only [case6MTree_35_38, List.length_append, case6MRows_35_len, case6MTree_36_38_len]
private def case6MTree_39_41 : List (List ℕ) := case6MRows_39 ++ case6MRows_40
private theorem case6MTree_39_41_len : case6MTree_39_41.length = 46 := by simp only [case6MTree_39_41, List.length_append, case6MRows_39_len, case6MRows_40_len]
private def case6MTree_38_41 : List (List ℕ) := case6MRows_38 ++ case6MTree_39_41
private theorem case6MTree_38_41_len : case6MTree_38_41.length = 85 := by simp only [case6MTree_38_41, List.length_append, case6MRows_38_len, case6MTree_39_41_len]
private def case6MTree_35_41 : List (List ℕ) := case6MTree_35_38 ++ case6MTree_38_41
private theorem case6MTree_35_41_len : case6MTree_35_41.length = 175 := by simp only [case6MTree_35_41, List.length_append, case6MTree_35_38_len, case6MTree_38_41_len]
private def case6MTree_42_44 : List (List ℕ) := case6MRows_42 ++ case6MRows_43
private theorem case6MTree_42_44_len : case6MTree_42_44.length = 58 := by simp only [case6MTree_42_44, List.length_append, case6MRows_42_len, case6MRows_43_len]
private def case6MTree_41_44 : List (List ℕ) := case6MRows_41 ++ case6MTree_42_44
private theorem case6MTree_41_44_len : case6MTree_41_44.length = 96 := by simp only [case6MTree_41_44, List.length_append, case6MRows_41_len, case6MTree_42_44_len]
private def case6MTree_45_47 : List (List ℕ) := case6MRows_45 ++ case6MRows_46
private theorem case6MTree_45_47_len : case6MTree_45_47.length = 59 := by simp only [case6MTree_45_47, List.length_append, case6MRows_45_len, case6MRows_46_len]
private def case6MTree_44_47 : List (List ℕ) := case6MRows_44 ++ case6MTree_45_47
private theorem case6MTree_44_47_len : case6MTree_44_47.length = 91 := by simp only [case6MTree_44_47, List.length_append, case6MRows_44_len, case6MTree_45_47_len]
private def case6MTree_41_47 : List (List ℕ) := case6MTree_41_44 ++ case6MTree_44_47
private theorem case6MTree_41_47_len : case6MTree_41_47.length = 187 := by simp only [case6MTree_41_47, List.length_append, case6MTree_41_44_len, case6MTree_44_47_len]
private def case6MTree_35_47 : List (List ℕ) := case6MTree_35_41 ++ case6MTree_41_47
private theorem case6MTree_35_47_len : case6MTree_35_47.length = 362 := by simp only [case6MTree_35_47, List.length_append, case6MTree_35_41_len, case6MTree_41_47_len]
private def case6MTree_23_47 : List (List ℕ) := case6MTree_23_35 ++ case6MTree_35_47
private theorem case6MTree_23_47_len : case6MTree_23_47.length = 770 := by simp only [case6MTree_23_47, List.length_append, case6MTree_23_35_len, case6MTree_35_47_len]
private def case6MTree_0_47 : List (List ℕ) := case6MTree_0_23 ++ case6MTree_23_47
private theorem case6MTree_0_47_len : case6MTree_0_47.length = 1601 := by simp only [case6MTree_0_47, List.length_append, case6MTree_0_23_len, case6MTree_23_47_len]

private abbrev case6MRows : List (List ℕ) := case6MTree_0_47
private theorem case6MRows_length : case6MRows.length = 1601 := case6MTree_0_47_len

private theorem case6MTree_0_2_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 90) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 45 then case6NBound_c0 i h1 h else case6NBound_c1 i (by omega) h2

private theorem case6MTree_0_2_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 90) :
    case6MTree_0_2.getD (i - 0) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_0_2
  by_cases h : i < 45
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_0_len]; omega)]; exact case6MRow_bind_c0 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_0_len]; omega), case6MRows_0_len, Nat.sub_sub]
    simpa [show 0 + (45 - 0) = 45 by omega] using case6MRow_bind_c1 i (by omega) h2

private theorem case6MTree_0_2_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 90) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_0_2.getD (i - 0) []) case6NPacked) = true := by
  unfold case6MTree_0_2
  by_cases h : i < 45
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_0_len]; omega)]; exact case6Row_ok_c0 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_0_len]; omega), case6MRows_0_len, Nat.sub_sub]
    simpa [show 0 + (45 - 0) = 45 by omega] using case6Row_ok_c1 i (by omega) h2

private theorem case6MTree_3_5_nb (i : ℕ) (h1 : 135 ≤ i) (h2 : i < 225) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 180 then case6NBound_c3 i h1 h else case6NBound_c4 i (by omega) h2

private theorem case6MTree_3_5_mb (i : ℕ) (h1 : 135 ≤ i) (h2 : i < 225) :
    case6MTree_3_5.getD (i - 135) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_3_5
  by_cases h : i < 180
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_3_len]; omega)]; exact case6MRow_bind_c3 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_3_len]; omega), case6MRows_3_len, Nat.sub_sub]
    simpa [show 135 + (180 - 135) = 180 by omega] using case6MRow_bind_c4 i (by omega) h2

private theorem case6MTree_3_5_rk (i : ℕ) (h1 : 135 ≤ i) (h2 : i < 225) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_3_5.getD (i - 135) []) case6NPacked) = true := by
  unfold case6MTree_3_5
  by_cases h : i < 180
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_3_len]; omega)]; exact case6Row_ok_c3 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_3_len]; omega), case6MRows_3_len, Nat.sub_sub]
    simpa [show 135 + (180 - 135) = 180 by omega] using case6Row_ok_c4 i (by omega) h2

private theorem case6MTree_2_5_nb (i : ℕ) (h1 : 90 ≤ i) (h2 : i < 225) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 135 then case6NBound_c2 i h1 h else case6MTree_3_5_nb i (by omega) h2

private theorem case6MTree_2_5_mb (i : ℕ) (h1 : 90 ≤ i) (h2 : i < 225) :
    case6MTree_2_5.getD (i - 90) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_2_5
  by_cases h : i < 135
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_2_len]; omega)]; exact case6MRow_bind_c2 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_2_len]; omega), case6MRows_2_len, Nat.sub_sub]
    simpa [show 90 + (135 - 90) = 135 by omega] using case6MTree_3_5_mb i (by omega) h2

private theorem case6MTree_2_5_rk (i : ℕ) (h1 : 90 ≤ i) (h2 : i < 225) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_2_5.getD (i - 90) []) case6NPacked) = true := by
  unfold case6MTree_2_5
  by_cases h : i < 135
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_2_len]; omega)]; exact case6Row_ok_c2 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_2_len]; omega), case6MRows_2_len, Nat.sub_sub]
    simpa [show 90 + (135 - 90) = 135 by omega] using case6MTree_3_5_rk i (by omega) h2

private theorem case6MTree_0_5_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 225) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 90 then case6MTree_0_2_nb i h1 h else case6MTree_2_5_nb i (by omega) h2

private theorem case6MTree_0_5_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 225) :
    case6MTree_0_5.getD (i - 0) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_0_5
  by_cases h : i < 90
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_0_2_len]; omega)]; exact case6MTree_0_2_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_0_2_len]; omega), case6MTree_0_2_len, Nat.sub_sub]
    simpa [show 0 + (90 - 0) = 90 by omega] using case6MTree_2_5_mb i (by omega) h2

private theorem case6MTree_0_5_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 225) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_0_5.getD (i - 0) []) case6NPacked) = true := by
  unfold case6MTree_0_5
  by_cases h : i < 90
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_0_2_len]; omega)]; exact case6MTree_0_2_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_0_2_len]; omega), case6MTree_0_2_len, Nat.sub_sub]
    simpa [show 0 + (90 - 0) = 90 by omega] using case6MTree_2_5_rk i (by omega) h2

private theorem case6MTree_6_8_nb (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 359) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 315 then case6NBound_c6 i h1 h else case6NBound_c7 i (by omega) h2

private theorem case6MTree_6_8_mb (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 359) :
    case6MTree_6_8.getD (i - 270) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_6_8
  by_cases h : i < 315
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_6_len]; omega)]; exact case6MRow_bind_c6 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_6_len]; omega), case6MRows_6_len, Nat.sub_sub]
    simpa [show 270 + (315 - 270) = 315 by omega] using case6MRow_bind_c7 i (by omega) h2

private theorem case6MTree_6_8_rk (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 359) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_6_8.getD (i - 270) []) case6NPacked) = true := by
  unfold case6MTree_6_8
  by_cases h : i < 315
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_6_len]; omega)]; exact case6Row_ok_c6 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_6_len]; omega), case6MRows_6_len, Nat.sub_sub]
    simpa [show 270 + (315 - 270) = 315 by omega] using case6Row_ok_c7 i (by omega) h2

private theorem case6MTree_5_8_nb (i : ℕ) (h1 : 225 ≤ i) (h2 : i < 359) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 270 then case6NBound_c5 i h1 h else case6MTree_6_8_nb i (by omega) h2

private theorem case6MTree_5_8_mb (i : ℕ) (h1 : 225 ≤ i) (h2 : i < 359) :
    case6MTree_5_8.getD (i - 225) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_5_8
  by_cases h : i < 270
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_5_len]; omega)]; exact case6MRow_bind_c5 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_5_len]; omega), case6MRows_5_len, Nat.sub_sub]
    simpa [show 225 + (270 - 225) = 270 by omega] using case6MTree_6_8_mb i (by omega) h2

private theorem case6MTree_5_8_rk (i : ℕ) (h1 : 225 ≤ i) (h2 : i < 359) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_5_8.getD (i - 225) []) case6NPacked) = true := by
  unfold case6MTree_5_8
  by_cases h : i < 270
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_5_len]; omega)]; exact case6Row_ok_c5 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_5_len]; omega), case6MRows_5_len, Nat.sub_sub]
    simpa [show 225 + (270 - 225) = 270 by omega] using case6MTree_6_8_rk i (by omega) h2

private theorem case6MTree_9_11_nb (i : ℕ) (h1 : 382 ≤ i) (h2 : i < 472) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 427 then case6NBound_c9 i h1 h else case6NBound_c10 i (by omega) h2

private theorem case6MTree_9_11_mb (i : ℕ) (h1 : 382 ≤ i) (h2 : i < 472) :
    case6MTree_9_11.getD (i - 382) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_9_11
  by_cases h : i < 427
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_9_len]; omega)]; exact case6MRow_bind_c9 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_9_len]; omega), case6MRows_9_len, Nat.sub_sub]
    simpa [show 382 + (427 - 382) = 427 by omega] using case6MRow_bind_c10 i (by omega) h2

private theorem case6MTree_9_11_rk (i : ℕ) (h1 : 382 ≤ i) (h2 : i < 472) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_9_11.getD (i - 382) []) case6NPacked) = true := by
  unfold case6MTree_9_11
  by_cases h : i < 427
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_9_len]; omega)]; exact case6Row_ok_c9 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_9_len]; omega), case6MRows_9_len, Nat.sub_sub]
    simpa [show 382 + (427 - 382) = 427 by omega] using case6Row_ok_c10 i (by omega) h2

private theorem case6MTree_8_11_nb (i : ℕ) (h1 : 359 ≤ i) (h2 : i < 472) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 382 then case6NBound_c8 i h1 h else case6MTree_9_11_nb i (by omega) h2

private theorem case6MTree_8_11_mb (i : ℕ) (h1 : 359 ≤ i) (h2 : i < 472) :
    case6MTree_8_11.getD (i - 359) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_8_11
  by_cases h : i < 382
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_8_len]; omega)]; exact case6MRow_bind_c8 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_8_len]; omega), case6MRows_8_len, Nat.sub_sub]
    simpa [show 359 + (382 - 359) = 382 by omega] using case6MTree_9_11_mb i (by omega) h2

private theorem case6MTree_8_11_rk (i : ℕ) (h1 : 359 ≤ i) (h2 : i < 472) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_8_11.getD (i - 359) []) case6NPacked) = true := by
  unfold case6MTree_8_11
  by_cases h : i < 382
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_8_len]; omega)]; exact case6Row_ok_c8 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_8_len]; omega), case6MRows_8_len, Nat.sub_sub]
    simpa [show 359 + (382 - 359) = 382 by omega] using case6MTree_9_11_rk i (by omega) h2

private theorem case6MTree_5_11_nb (i : ℕ) (h1 : 225 ≤ i) (h2 : i < 472) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 359 then case6MTree_5_8_nb i h1 h else case6MTree_8_11_nb i (by omega) h2

private theorem case6MTree_5_11_mb (i : ℕ) (h1 : 225 ≤ i) (h2 : i < 472) :
    case6MTree_5_11.getD (i - 225) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_5_11
  by_cases h : i < 359
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_5_8_len]; omega)]; exact case6MTree_5_8_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_5_8_len]; omega), case6MTree_5_8_len, Nat.sub_sub]
    simpa [show 225 + (359 - 225) = 359 by omega] using case6MTree_8_11_mb i (by omega) h2

private theorem case6MTree_5_11_rk (i : ℕ) (h1 : 225 ≤ i) (h2 : i < 472) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_5_11.getD (i - 225) []) case6NPacked) = true := by
  unfold case6MTree_5_11
  by_cases h : i < 359
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_5_8_len]; omega)]; exact case6MTree_5_8_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_5_8_len]; omega), case6MTree_5_8_len, Nat.sub_sub]
    simpa [show 225 + (359 - 225) = 359 by omega] using case6MTree_8_11_rk i (by omega) h2

private theorem case6MTree_0_11_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 472) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 225 then case6MTree_0_5_nb i h1 h else case6MTree_5_11_nb i (by omega) h2

private theorem case6MTree_0_11_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 472) :
    case6MTree_0_11.getD (i - 0) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_0_11
  by_cases h : i < 225
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_0_5_len]; omega)]; exact case6MTree_0_5_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_0_5_len]; omega), case6MTree_0_5_len, Nat.sub_sub]
    simpa [show 0 + (225 - 0) = 225 by omega] using case6MTree_5_11_mb i (by omega) h2

private theorem case6MTree_0_11_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 472) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_0_11.getD (i - 0) []) case6NPacked) = true := by
  unfold case6MTree_0_11
  by_cases h : i < 225
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_0_5_len]; omega)]; exact case6MTree_0_5_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_0_5_len]; omega), case6MTree_0_5_len, Nat.sub_sub]
    simpa [show 0 + (225 - 0) = 225 by omega] using case6MTree_5_11_rk i (by omega) h2

private theorem case6MTree_12_14_nb (i : ℕ) (h1 : 506 ≤ i) (h2 : i < 549) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 529 then case6NBound_c12 i h1 h else case6NBound_c13 i (by omega) h2

private theorem case6MTree_12_14_mb (i : ℕ) (h1 : 506 ≤ i) (h2 : i < 549) :
    case6MTree_12_14.getD (i - 506) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_12_14
  by_cases h : i < 529
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_12_len]; omega)]; exact case6MRow_bind_c12 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_12_len]; omega), case6MRows_12_len, Nat.sub_sub]
    simpa [show 506 + (529 - 506) = 529 by omega] using case6MRow_bind_c13 i (by omega) h2

private theorem case6MTree_12_14_rk (i : ℕ) (h1 : 506 ≤ i) (h2 : i < 549) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_12_14.getD (i - 506) []) case6NPacked) = true := by
  unfold case6MTree_12_14
  by_cases h : i < 529
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_12_len]; omega)]; exact case6Row_ok_c12 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_12_len]; omega), case6MRows_12_len, Nat.sub_sub]
    simpa [show 506 + (529 - 506) = 529 by omega] using case6Row_ok_c13 i (by omega) h2

private theorem case6MTree_11_14_nb (i : ℕ) (h1 : 472 ≤ i) (h2 : i < 549) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 506 then case6NBound_c11 i h1 h else case6MTree_12_14_nb i (by omega) h2

private theorem case6MTree_11_14_mb (i : ℕ) (h1 : 472 ≤ i) (h2 : i < 549) :
    case6MTree_11_14.getD (i - 472) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_11_14
  by_cases h : i < 506
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_11_len]; omega)]; exact case6MRow_bind_c11 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_11_len]; omega), case6MRows_11_len, Nat.sub_sub]
    simpa [show 472 + (506 - 472) = 506 by omega] using case6MTree_12_14_mb i (by omega) h2

private theorem case6MTree_11_14_rk (i : ℕ) (h1 : 472 ≤ i) (h2 : i < 549) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_11_14.getD (i - 472) []) case6NPacked) = true := by
  unfold case6MTree_11_14
  by_cases h : i < 506
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_11_len]; omega)]; exact case6Row_ok_c11 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_11_len]; omega), case6MRows_11_len, Nat.sub_sub]
    simpa [show 472 + (506 - 472) = 506 by omega] using case6MTree_12_14_rk i (by omega) h2

private theorem case6MTree_15_17_nb (i : ℕ) (h1 : 594 ≤ i) (h2 : i < 652) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 628 then case6NBound_c15 i h1 h else case6NBound_c16 i (by omega) h2

private theorem case6MTree_15_17_mb (i : ℕ) (h1 : 594 ≤ i) (h2 : i < 652) :
    case6MTree_15_17.getD (i - 594) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_15_17
  by_cases h : i < 628
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_15_len]; omega)]; exact case6MRow_bind_c15 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_15_len]; omega), case6MRows_15_len, Nat.sub_sub]
    simpa [show 594 + (628 - 594) = 628 by omega] using case6MRow_bind_c16 i (by omega) h2

private theorem case6MTree_15_17_rk (i : ℕ) (h1 : 594 ≤ i) (h2 : i < 652) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_15_17.getD (i - 594) []) case6NPacked) = true := by
  unfold case6MTree_15_17
  by_cases h : i < 628
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_15_len]; omega)]; exact case6Row_ok_c15 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_15_len]; omega), case6MRows_15_len, Nat.sub_sub]
    simpa [show 594 + (628 - 594) = 628 by omega] using case6Row_ok_c16 i (by omega) h2

private theorem case6MTree_14_17_nb (i : ℕ) (h1 : 549 ≤ i) (h2 : i < 652) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 594 then case6NBound_c14 i h1 h else case6MTree_15_17_nb i (by omega) h2

private theorem case6MTree_14_17_mb (i : ℕ) (h1 : 549 ≤ i) (h2 : i < 652) :
    case6MTree_14_17.getD (i - 549) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_14_17
  by_cases h : i < 594
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_14_len]; omega)]; exact case6MRow_bind_c14 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_14_len]; omega), case6MRows_14_len, Nat.sub_sub]
    simpa [show 549 + (594 - 549) = 594 by omega] using case6MTree_15_17_mb i (by omega) h2

private theorem case6MTree_14_17_rk (i : ℕ) (h1 : 549 ≤ i) (h2 : i < 652) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_14_17.getD (i - 549) []) case6NPacked) = true := by
  unfold case6MTree_14_17
  by_cases h : i < 594
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_14_len]; omega)]; exact case6Row_ok_c14 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_14_len]; omega), case6MRows_14_len, Nat.sub_sub]
    simpa [show 549 + (594 - 549) = 594 by omega] using case6MTree_15_17_rk i (by omega) h2

private theorem case6MTree_11_17_nb (i : ℕ) (h1 : 472 ≤ i) (h2 : i < 652) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 549 then case6MTree_11_14_nb i h1 h else case6MTree_14_17_nb i (by omega) h2

private theorem case6MTree_11_17_mb (i : ℕ) (h1 : 472 ≤ i) (h2 : i < 652) :
    case6MTree_11_17.getD (i - 472) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_11_17
  by_cases h : i < 549
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_11_14_len]; omega)]; exact case6MTree_11_14_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_11_14_len]; omega), case6MTree_11_14_len, Nat.sub_sub]
    simpa [show 472 + (549 - 472) = 549 by omega] using case6MTree_14_17_mb i (by omega) h2

private theorem case6MTree_11_17_rk (i : ℕ) (h1 : 472 ≤ i) (h2 : i < 652) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_11_17.getD (i - 472) []) case6NPacked) = true := by
  unfold case6MTree_11_17
  by_cases h : i < 549
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_11_14_len]; omega)]; exact case6MTree_11_14_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_11_14_len]; omega), case6MTree_11_14_len, Nat.sub_sub]
    simpa [show 472 + (549 - 472) = 549 by omega] using case6MTree_14_17_rk i (by omega) h2

private theorem case6MTree_18_20_nb (i : ℕ) (h1 : 674 ≤ i) (h2 : i < 737) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 713 then case6NBound_c18 i h1 h else case6NBound_c19 i (by omega) h2

private theorem case6MTree_18_20_mb (i : ℕ) (h1 : 674 ≤ i) (h2 : i < 737) :
    case6MTree_18_20.getD (i - 674) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_18_20
  by_cases h : i < 713
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_18_len]; omega)]; exact case6MRow_bind_c18 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_18_len]; omega), case6MRows_18_len, Nat.sub_sub]
    simpa [show 674 + (713 - 674) = 713 by omega] using case6MRow_bind_c19 i (by omega) h2

private theorem case6MTree_18_20_rk (i : ℕ) (h1 : 674 ≤ i) (h2 : i < 737) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_18_20.getD (i - 674) []) case6NPacked) = true := by
  unfold case6MTree_18_20
  by_cases h : i < 713
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_18_len]; omega)]; exact case6Row_ok_c18 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_18_len]; omega), case6MRows_18_len, Nat.sub_sub]
    simpa [show 674 + (713 - 674) = 713 by omega] using case6Row_ok_c19 i (by omega) h2

private theorem case6MTree_17_20_nb (i : ℕ) (h1 : 652 ≤ i) (h2 : i < 737) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 674 then case6NBound_c17 i h1 h else case6MTree_18_20_nb i (by omega) h2

private theorem case6MTree_17_20_mb (i : ℕ) (h1 : 652 ≤ i) (h2 : i < 737) :
    case6MTree_17_20.getD (i - 652) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_17_20
  by_cases h : i < 674
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_17_len]; omega)]; exact case6MRow_bind_c17 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_17_len]; omega), case6MRows_17_len, Nat.sub_sub]
    simpa [show 652 + (674 - 652) = 674 by omega] using case6MTree_18_20_mb i (by omega) h2

private theorem case6MTree_17_20_rk (i : ℕ) (h1 : 652 ≤ i) (h2 : i < 737) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_17_20.getD (i - 652) []) case6NPacked) = true := by
  unfold case6MTree_17_20
  by_cases h : i < 674
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_17_len]; omega)]; exact case6Row_ok_c17 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_17_len]; omega), case6MRows_17_len, Nat.sub_sub]
    simpa [show 652 + (674 - 652) = 674 by omega] using case6MTree_18_20_rk i (by omega) h2

private theorem case6MTree_21_23_nb (i : ℕ) (h1 : 765 ≤ i) (h2 : i < 831) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 798 then case6NBound_c21 i h1 h else case6NBound_c22 i (by omega) h2

private theorem case6MTree_21_23_mb (i : ℕ) (h1 : 765 ≤ i) (h2 : i < 831) :
    case6MTree_21_23.getD (i - 765) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_21_23
  by_cases h : i < 798
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_21_len]; omega)]; exact case6MRow_bind_c21 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_21_len]; omega), case6MRows_21_len, Nat.sub_sub]
    simpa [show 765 + (798 - 765) = 798 by omega] using case6MRow_bind_c22 i (by omega) h2

private theorem case6MTree_21_23_rk (i : ℕ) (h1 : 765 ≤ i) (h2 : i < 831) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_21_23.getD (i - 765) []) case6NPacked) = true := by
  unfold case6MTree_21_23
  by_cases h : i < 798
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_21_len]; omega)]; exact case6Row_ok_c21 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_21_len]; omega), case6MRows_21_len, Nat.sub_sub]
    simpa [show 765 + (798 - 765) = 798 by omega] using case6Row_ok_c22 i (by omega) h2

private theorem case6MTree_20_23_nb (i : ℕ) (h1 : 737 ≤ i) (h2 : i < 831) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 765 then case6NBound_c20 i h1 h else case6MTree_21_23_nb i (by omega) h2

private theorem case6MTree_20_23_mb (i : ℕ) (h1 : 737 ≤ i) (h2 : i < 831) :
    case6MTree_20_23.getD (i - 737) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_20_23
  by_cases h : i < 765
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_20_len]; omega)]; exact case6MRow_bind_c20 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_20_len]; omega), case6MRows_20_len, Nat.sub_sub]
    simpa [show 737 + (765 - 737) = 765 by omega] using case6MTree_21_23_mb i (by omega) h2

private theorem case6MTree_20_23_rk (i : ℕ) (h1 : 737 ≤ i) (h2 : i < 831) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_20_23.getD (i - 737) []) case6NPacked) = true := by
  unfold case6MTree_20_23
  by_cases h : i < 765
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_20_len]; omega)]; exact case6Row_ok_c20 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_20_len]; omega), case6MRows_20_len, Nat.sub_sub]
    simpa [show 737 + (765 - 737) = 765 by omega] using case6MTree_21_23_rk i (by omega) h2

private theorem case6MTree_17_23_nb (i : ℕ) (h1 : 652 ≤ i) (h2 : i < 831) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 737 then case6MTree_17_20_nb i h1 h else case6MTree_20_23_nb i (by omega) h2

private theorem case6MTree_17_23_mb (i : ℕ) (h1 : 652 ≤ i) (h2 : i < 831) :
    case6MTree_17_23.getD (i - 652) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_17_23
  by_cases h : i < 737
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_17_20_len]; omega)]; exact case6MTree_17_20_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_17_20_len]; omega), case6MTree_17_20_len, Nat.sub_sub]
    simpa [show 652 + (737 - 652) = 737 by omega] using case6MTree_20_23_mb i (by omega) h2

private theorem case6MTree_17_23_rk (i : ℕ) (h1 : 652 ≤ i) (h2 : i < 831) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_17_23.getD (i - 652) []) case6NPacked) = true := by
  unfold case6MTree_17_23
  by_cases h : i < 737
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_17_20_len]; omega)]; exact case6MTree_17_20_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_17_20_len]; omega), case6MTree_17_20_len, Nat.sub_sub]
    simpa [show 652 + (737 - 652) = 737 by omega] using case6MTree_20_23_rk i (by omega) h2

private theorem case6MTree_11_23_nb (i : ℕ) (h1 : 472 ≤ i) (h2 : i < 831) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 652 then case6MTree_11_17_nb i h1 h else case6MTree_17_23_nb i (by omega) h2

private theorem case6MTree_11_23_mb (i : ℕ) (h1 : 472 ≤ i) (h2 : i < 831) :
    case6MTree_11_23.getD (i - 472) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_11_23
  by_cases h : i < 652
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_11_17_len]; omega)]; exact case6MTree_11_17_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_11_17_len]; omega), case6MTree_11_17_len, Nat.sub_sub]
    simpa [show 472 + (652 - 472) = 652 by omega] using case6MTree_17_23_mb i (by omega) h2

private theorem case6MTree_11_23_rk (i : ℕ) (h1 : 472 ≤ i) (h2 : i < 831) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_11_23.getD (i - 472) []) case6NPacked) = true := by
  unfold case6MTree_11_23
  by_cases h : i < 652
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_11_17_len]; omega)]; exact case6MTree_11_17_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_11_17_len]; omega), case6MTree_11_17_len, Nat.sub_sub]
    simpa [show 472 + (652 - 472) = 652 by omega] using case6MTree_17_23_rk i (by omega) h2

private theorem case6MTree_0_23_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 831) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 472 then case6MTree_0_11_nb i h1 h else case6MTree_11_23_nb i (by omega) h2

private theorem case6MTree_0_23_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 831) :
    case6MTree_0_23.getD (i - 0) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_0_23
  by_cases h : i < 472
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_0_11_len]; omega)]; exact case6MTree_0_11_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_0_11_len]; omega), case6MTree_0_11_len, Nat.sub_sub]
    simpa [show 0 + (472 - 0) = 472 by omega] using case6MTree_11_23_mb i (by omega) h2

private theorem case6MTree_0_23_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 831) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_0_23.getD (i - 0) []) case6NPacked) = true := by
  unfold case6MTree_0_23
  by_cases h : i < 472
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_0_11_len]; omega)]; exact case6MTree_0_11_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_0_11_len]; omega), case6MTree_0_11_len, Nat.sub_sub]
    simpa [show 0 + (472 - 0) = 472 by omega] using case6MTree_11_23_rk i (by omega) h2

private theorem case6MTree_24_26_nb (i : ℕ) (h1 : 856 ≤ i) (h2 : i < 922) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 888 then case6NBound_c24 i h1 h else case6NBound_c25 i (by omega) h2

private theorem case6MTree_24_26_mb (i : ℕ) (h1 : 856 ≤ i) (h2 : i < 922) :
    case6MTree_24_26.getD (i - 856) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_24_26
  by_cases h : i < 888
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_24_len]; omega)]; exact case6MRow_bind_c24 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_24_len]; omega), case6MRows_24_len, Nat.sub_sub]
    simpa [show 856 + (888 - 856) = 888 by omega] using case6MRow_bind_c25 i (by omega) h2

private theorem case6MTree_24_26_rk (i : ℕ) (h1 : 856 ≤ i) (h2 : i < 922) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_24_26.getD (i - 856) []) case6NPacked) = true := by
  unfold case6MTree_24_26
  by_cases h : i < 888
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_24_len]; omega)]; exact case6Row_ok_c24 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_24_len]; omega), case6MRows_24_len, Nat.sub_sub]
    simpa [show 856 + (888 - 856) = 888 by omega] using case6Row_ok_c25 i (by omega) h2

private theorem case6MTree_23_26_nb (i : ℕ) (h1 : 831 ≤ i) (h2 : i < 922) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 856 then case6NBound_c23 i h1 h else case6MTree_24_26_nb i (by omega) h2

private theorem case6MTree_23_26_mb (i : ℕ) (h1 : 831 ≤ i) (h2 : i < 922) :
    case6MTree_23_26.getD (i - 831) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_23_26
  by_cases h : i < 856
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_23_len]; omega)]; exact case6MRow_bind_c23 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_23_len]; omega), case6MRows_23_len, Nat.sub_sub]
    simpa [show 831 + (856 - 831) = 856 by omega] using case6MTree_24_26_mb i (by omega) h2

private theorem case6MTree_23_26_rk (i : ℕ) (h1 : 831 ≤ i) (h2 : i < 922) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_23_26.getD (i - 831) []) case6NPacked) = true := by
  unfold case6MTree_23_26
  by_cases h : i < 856
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_23_len]; omega)]; exact case6Row_ok_c23 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_23_len]; omega), case6MRows_23_len, Nat.sub_sub]
    simpa [show 831 + (856 - 831) = 856 by omega] using case6MTree_24_26_rk i (by omega) h2

private theorem case6MTree_27_29_nb (i : ℕ) (h1 : 967 ≤ i) (h2 : i < 1036) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 1012 then case6NBound_c27 i h1 h else case6NBound_c28 i (by omega) h2

private theorem case6MTree_27_29_mb (i : ℕ) (h1 : 967 ≤ i) (h2 : i < 1036) :
    case6MTree_27_29.getD (i - 967) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_27_29
  by_cases h : i < 1012
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_27_len]; omega)]; exact case6MRow_bind_c27 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_27_len]; omega), case6MRows_27_len, Nat.sub_sub]
    simpa [show 967 + (1012 - 967) = 1012 by omega] using case6MRow_bind_c28 i (by omega) h2

private theorem case6MTree_27_29_rk (i : ℕ) (h1 : 967 ≤ i) (h2 : i < 1036) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_27_29.getD (i - 967) []) case6NPacked) = true := by
  unfold case6MTree_27_29
  by_cases h : i < 1012
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_27_len]; omega)]; exact case6Row_ok_c27 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_27_len]; omega), case6MRows_27_len, Nat.sub_sub]
    simpa [show 967 + (1012 - 967) = 1012 by omega] using case6Row_ok_c28 i (by omega) h2

private theorem case6MTree_26_29_nb (i : ℕ) (h1 : 922 ≤ i) (h2 : i < 1036) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 967 then case6NBound_c26 i h1 h else case6MTree_27_29_nb i (by omega) h2

private theorem case6MTree_26_29_mb (i : ℕ) (h1 : 922 ≤ i) (h2 : i < 1036) :
    case6MTree_26_29.getD (i - 922) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_26_29
  by_cases h : i < 967
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_26_len]; omega)]; exact case6MRow_bind_c26 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_26_len]; omega), case6MRows_26_len, Nat.sub_sub]
    simpa [show 922 + (967 - 922) = 967 by omega] using case6MTree_27_29_mb i (by omega) h2

private theorem case6MTree_26_29_rk (i : ℕ) (h1 : 922 ≤ i) (h2 : i < 1036) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_26_29.getD (i - 922) []) case6NPacked) = true := by
  unfold case6MTree_26_29
  by_cases h : i < 967
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_26_len]; omega)]; exact case6Row_ok_c26 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_26_len]; omega), case6MRows_26_len, Nat.sub_sub]
    simpa [show 922 + (967 - 922) = 967 by omega] using case6MTree_27_29_rk i (by omega) h2

private theorem case6MTree_23_29_nb (i : ℕ) (h1 : 831 ≤ i) (h2 : i < 1036) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 922 then case6MTree_23_26_nb i h1 h else case6MTree_26_29_nb i (by omega) h2

private theorem case6MTree_23_29_mb (i : ℕ) (h1 : 831 ≤ i) (h2 : i < 1036) :
    case6MTree_23_29.getD (i - 831) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_23_29
  by_cases h : i < 922
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_23_26_len]; omega)]; exact case6MTree_23_26_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_23_26_len]; omega), case6MTree_23_26_len, Nat.sub_sub]
    simpa [show 831 + (922 - 831) = 922 by omega] using case6MTree_26_29_mb i (by omega) h2

private theorem case6MTree_23_29_rk (i : ℕ) (h1 : 831 ≤ i) (h2 : i < 1036) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_23_29.getD (i - 831) []) case6NPacked) = true := by
  unfold case6MTree_23_29
  by_cases h : i < 922
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_23_26_len]; omega)]; exact case6MTree_23_26_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_23_26_len]; omega), case6MTree_23_26_len, Nat.sub_sub]
    simpa [show 831 + (922 - 831) = 922 by omega] using case6MTree_26_29_rk i (by omega) h2

private theorem case6MTree_30_32_nb (i : ℕ) (h1 : 1057 ≤ i) (h2 : i < 1147) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 1102 then case6NBound_c30 i h1 h else case6NBound_c31 i (by omega) h2

private theorem case6MTree_30_32_mb (i : ℕ) (h1 : 1057 ≤ i) (h2 : i < 1147) :
    case6MTree_30_32.getD (i - 1057) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_30_32
  by_cases h : i < 1102
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_30_len]; omega)]; exact case6MRow_bind_c30 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_30_len]; omega), case6MRows_30_len, Nat.sub_sub]
    simpa [show 1057 + (1102 - 1057) = 1102 by omega] using case6MRow_bind_c31 i (by omega) h2

private theorem case6MTree_30_32_rk (i : ℕ) (h1 : 1057 ≤ i) (h2 : i < 1147) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_30_32.getD (i - 1057) []) case6NPacked) = true := by
  unfold case6MTree_30_32
  by_cases h : i < 1102
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_30_len]; omega)]; exact case6Row_ok_c30 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_30_len]; omega), case6MRows_30_len, Nat.sub_sub]
    simpa [show 1057 + (1102 - 1057) = 1102 by omega] using case6Row_ok_c31 i (by omega) h2

private theorem case6MTree_29_32_nb (i : ℕ) (h1 : 1036 ≤ i) (h2 : i < 1147) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 1057 then case6NBound_c29 i h1 h else case6MTree_30_32_nb i (by omega) h2

private theorem case6MTree_29_32_mb (i : ℕ) (h1 : 1036 ≤ i) (h2 : i < 1147) :
    case6MTree_29_32.getD (i - 1036) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_29_32
  by_cases h : i < 1057
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_29_len]; omega)]; exact case6MRow_bind_c29 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_29_len]; omega), case6MRows_29_len, Nat.sub_sub]
    simpa [show 1036 + (1057 - 1036) = 1057 by omega] using case6MTree_30_32_mb i (by omega) h2

private theorem case6MTree_29_32_rk (i : ℕ) (h1 : 1036 ≤ i) (h2 : i < 1147) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_29_32.getD (i - 1036) []) case6NPacked) = true := by
  unfold case6MTree_29_32
  by_cases h : i < 1057
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_29_len]; omega)]; exact case6Row_ok_c29 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_29_len]; omega), case6MRows_29_len, Nat.sub_sub]
    simpa [show 1036 + (1057 - 1036) = 1057 by omega] using case6MTree_30_32_rk i (by omega) h2

private theorem case6MTree_33_35_nb (i : ℕ) (h1 : 1173 ≤ i) (h2 : i < 1239) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 1194 then case6NBound_c33 i h1 h else case6NBound_c34 i (by omega) h2

private theorem case6MTree_33_35_mb (i : ℕ) (h1 : 1173 ≤ i) (h2 : i < 1239) :
    case6MTree_33_35.getD (i - 1173) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_33_35
  by_cases h : i < 1194
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_33_len]; omega)]; exact case6MRow_bind_c33 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_33_len]; omega), case6MRows_33_len, Nat.sub_sub]
    simpa [show 1173 + (1194 - 1173) = 1194 by omega] using case6MRow_bind_c34 i (by omega) h2

private theorem case6MTree_33_35_rk (i : ℕ) (h1 : 1173 ≤ i) (h2 : i < 1239) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_33_35.getD (i - 1173) []) case6NPacked) = true := by
  unfold case6MTree_33_35
  by_cases h : i < 1194
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_33_len]; omega)]; exact case6Row_ok_c33 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_33_len]; omega), case6MRows_33_len, Nat.sub_sub]
    simpa [show 1173 + (1194 - 1173) = 1194 by omega] using case6Row_ok_c34 i (by omega) h2

private theorem case6MTree_32_35_nb (i : ℕ) (h1 : 1147 ≤ i) (h2 : i < 1239) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 1173 then case6NBound_c32 i h1 h else case6MTree_33_35_nb i (by omega) h2

private theorem case6MTree_32_35_mb (i : ℕ) (h1 : 1147 ≤ i) (h2 : i < 1239) :
    case6MTree_32_35.getD (i - 1147) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_32_35
  by_cases h : i < 1173
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_32_len]; omega)]; exact case6MRow_bind_c32 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_32_len]; omega), case6MRows_32_len, Nat.sub_sub]
    simpa [show 1147 + (1173 - 1147) = 1173 by omega] using case6MTree_33_35_mb i (by omega) h2

private theorem case6MTree_32_35_rk (i : ℕ) (h1 : 1147 ≤ i) (h2 : i < 1239) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_32_35.getD (i - 1147) []) case6NPacked) = true := by
  unfold case6MTree_32_35
  by_cases h : i < 1173
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_32_len]; omega)]; exact case6Row_ok_c32 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_32_len]; omega), case6MRows_32_len, Nat.sub_sub]
    simpa [show 1147 + (1173 - 1147) = 1173 by omega] using case6MTree_33_35_rk i (by omega) h2

private theorem case6MTree_29_35_nb (i : ℕ) (h1 : 1036 ≤ i) (h2 : i < 1239) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 1147 then case6MTree_29_32_nb i h1 h else case6MTree_32_35_nb i (by omega) h2

private theorem case6MTree_29_35_mb (i : ℕ) (h1 : 1036 ≤ i) (h2 : i < 1239) :
    case6MTree_29_35.getD (i - 1036) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_29_35
  by_cases h : i < 1147
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_29_32_len]; omega)]; exact case6MTree_29_32_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_29_32_len]; omega), case6MTree_29_32_len, Nat.sub_sub]
    simpa [show 1036 + (1147 - 1036) = 1147 by omega] using case6MTree_32_35_mb i (by omega) h2

private theorem case6MTree_29_35_rk (i : ℕ) (h1 : 1036 ≤ i) (h2 : i < 1239) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_29_35.getD (i - 1036) []) case6NPacked) = true := by
  unfold case6MTree_29_35
  by_cases h : i < 1147
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_29_32_len]; omega)]; exact case6MTree_29_32_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_29_32_len]; omega), case6MTree_29_32_len, Nat.sub_sub]
    simpa [show 1036 + (1147 - 1036) = 1147 by omega] using case6MTree_32_35_rk i (by omega) h2

private theorem case6MTree_23_35_nb (i : ℕ) (h1 : 831 ≤ i) (h2 : i < 1239) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 1036 then case6MTree_23_29_nb i h1 h else case6MTree_29_35_nb i (by omega) h2

private theorem case6MTree_23_35_mb (i : ℕ) (h1 : 831 ≤ i) (h2 : i < 1239) :
    case6MTree_23_35.getD (i - 831) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_23_35
  by_cases h : i < 1036
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_23_29_len]; omega)]; exact case6MTree_23_29_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_23_29_len]; omega), case6MTree_23_29_len, Nat.sub_sub]
    simpa [show 831 + (1036 - 831) = 1036 by omega] using case6MTree_29_35_mb i (by omega) h2

private theorem case6MTree_23_35_rk (i : ℕ) (h1 : 831 ≤ i) (h2 : i < 1239) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_23_35.getD (i - 831) []) case6NPacked) = true := by
  unfold case6MTree_23_35
  by_cases h : i < 1036
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_23_29_len]; omega)]; exact case6MTree_23_29_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_23_29_len]; omega), case6MTree_23_29_len, Nat.sub_sub]
    simpa [show 831 + (1036 - 831) = 1036 by omega] using case6MTree_29_35_rk i (by omega) h2

private theorem case6MTree_36_38_nb (i : ℕ) (h1 : 1283 ≤ i) (h2 : i < 1329) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 1306 then case6NBound_c36 i h1 h else case6NBound_c37 i (by omega) h2

private theorem case6MTree_36_38_mb (i : ℕ) (h1 : 1283 ≤ i) (h2 : i < 1329) :
    case6MTree_36_38.getD (i - 1283) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_36_38
  by_cases h : i < 1306
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_36_len]; omega)]; exact case6MRow_bind_c36 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_36_len]; omega), case6MRows_36_len, Nat.sub_sub]
    simpa [show 1283 + (1306 - 1283) = 1306 by omega] using case6MRow_bind_c37 i (by omega) h2

private theorem case6MTree_36_38_rk (i : ℕ) (h1 : 1283 ≤ i) (h2 : i < 1329) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_36_38.getD (i - 1283) []) case6NPacked) = true := by
  unfold case6MTree_36_38
  by_cases h : i < 1306
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_36_len]; omega)]; exact case6Row_ok_c36 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_36_len]; omega), case6MRows_36_len, Nat.sub_sub]
    simpa [show 1283 + (1306 - 1283) = 1306 by omega] using case6Row_ok_c37 i (by omega) h2

private theorem case6MTree_35_38_nb (i : ℕ) (h1 : 1239 ≤ i) (h2 : i < 1329) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 1283 then case6NBound_c35 i h1 h else case6MTree_36_38_nb i (by omega) h2

private theorem case6MTree_35_38_mb (i : ℕ) (h1 : 1239 ≤ i) (h2 : i < 1329) :
    case6MTree_35_38.getD (i - 1239) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_35_38
  by_cases h : i < 1283
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_35_len]; omega)]; exact case6MRow_bind_c35 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_35_len]; omega), case6MRows_35_len, Nat.sub_sub]
    simpa [show 1239 + (1283 - 1239) = 1283 by omega] using case6MTree_36_38_mb i (by omega) h2

private theorem case6MTree_35_38_rk (i : ℕ) (h1 : 1239 ≤ i) (h2 : i < 1329) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_35_38.getD (i - 1239) []) case6NPacked) = true := by
  unfold case6MTree_35_38
  by_cases h : i < 1283
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_35_len]; omega)]; exact case6Row_ok_c35 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_35_len]; omega), case6MRows_35_len, Nat.sub_sub]
    simpa [show 1239 + (1283 - 1239) = 1283 by omega] using case6MTree_36_38_rk i (by omega) h2

private theorem case6MTree_39_41_nb (i : ℕ) (h1 : 1368 ≤ i) (h2 : i < 1414) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 1392 then case6NBound_c39 i h1 h else case6NBound_c40 i (by omega) h2

private theorem case6MTree_39_41_mb (i : ℕ) (h1 : 1368 ≤ i) (h2 : i < 1414) :
    case6MTree_39_41.getD (i - 1368) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_39_41
  by_cases h : i < 1392
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_39_len]; omega)]; exact case6MRow_bind_c39 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_39_len]; omega), case6MRows_39_len, Nat.sub_sub]
    simpa [show 1368 + (1392 - 1368) = 1392 by omega] using case6MRow_bind_c40 i (by omega) h2

private theorem case6MTree_39_41_rk (i : ℕ) (h1 : 1368 ≤ i) (h2 : i < 1414) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_39_41.getD (i - 1368) []) case6NPacked) = true := by
  unfold case6MTree_39_41
  by_cases h : i < 1392
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_39_len]; omega)]; exact case6Row_ok_c39 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_39_len]; omega), case6MRows_39_len, Nat.sub_sub]
    simpa [show 1368 + (1392 - 1368) = 1392 by omega] using case6Row_ok_c40 i (by omega) h2

private theorem case6MTree_38_41_nb (i : ℕ) (h1 : 1329 ≤ i) (h2 : i < 1414) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 1368 then case6NBound_c38 i h1 h else case6MTree_39_41_nb i (by omega) h2

private theorem case6MTree_38_41_mb (i : ℕ) (h1 : 1329 ≤ i) (h2 : i < 1414) :
    case6MTree_38_41.getD (i - 1329) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_38_41
  by_cases h : i < 1368
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_38_len]; omega)]; exact case6MRow_bind_c38 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_38_len]; omega), case6MRows_38_len, Nat.sub_sub]
    simpa [show 1329 + (1368 - 1329) = 1368 by omega] using case6MTree_39_41_mb i (by omega) h2

private theorem case6MTree_38_41_rk (i : ℕ) (h1 : 1329 ≤ i) (h2 : i < 1414) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_38_41.getD (i - 1329) []) case6NPacked) = true := by
  unfold case6MTree_38_41
  by_cases h : i < 1368
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_38_len]; omega)]; exact case6Row_ok_c38 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_38_len]; omega), case6MRows_38_len, Nat.sub_sub]
    simpa [show 1329 + (1368 - 1329) = 1368 by omega] using case6MTree_39_41_rk i (by omega) h2

private theorem case6MTree_35_41_nb (i : ℕ) (h1 : 1239 ≤ i) (h2 : i < 1414) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 1329 then case6MTree_35_38_nb i h1 h else case6MTree_38_41_nb i (by omega) h2

private theorem case6MTree_35_41_mb (i : ℕ) (h1 : 1239 ≤ i) (h2 : i < 1414) :
    case6MTree_35_41.getD (i - 1239) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_35_41
  by_cases h : i < 1329
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_35_38_len]; omega)]; exact case6MTree_35_38_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_35_38_len]; omega), case6MTree_35_38_len, Nat.sub_sub]
    simpa [show 1239 + (1329 - 1239) = 1329 by omega] using case6MTree_38_41_mb i (by omega) h2

private theorem case6MTree_35_41_rk (i : ℕ) (h1 : 1239 ≤ i) (h2 : i < 1414) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_35_41.getD (i - 1239) []) case6NPacked) = true := by
  unfold case6MTree_35_41
  by_cases h : i < 1329
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_35_38_len]; omega)]; exact case6MTree_35_38_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_35_38_len]; omega), case6MTree_35_38_len, Nat.sub_sub]
    simpa [show 1239 + (1329 - 1239) = 1329 by omega] using case6MTree_38_41_rk i (by omega) h2

private theorem case6MTree_42_44_nb (i : ℕ) (h1 : 1452 ≤ i) (h2 : i < 1510) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 1482 then case6NBound_c42 i h1 h else case6NBound_c43 i (by omega) h2

private theorem case6MTree_42_44_mb (i : ℕ) (h1 : 1452 ≤ i) (h2 : i < 1510) :
    case6MTree_42_44.getD (i - 1452) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_42_44
  by_cases h : i < 1482
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_42_len]; omega)]; exact case6MRow_bind_c42 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_42_len]; omega), case6MRows_42_len, Nat.sub_sub]
    simpa [show 1452 + (1482 - 1452) = 1482 by omega] using case6MRow_bind_c43 i (by omega) h2

private theorem case6MTree_42_44_rk (i : ℕ) (h1 : 1452 ≤ i) (h2 : i < 1510) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_42_44.getD (i - 1452) []) case6NPacked) = true := by
  unfold case6MTree_42_44
  by_cases h : i < 1482
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_42_len]; omega)]; exact case6Row_ok_c42 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_42_len]; omega), case6MRows_42_len, Nat.sub_sub]
    simpa [show 1452 + (1482 - 1452) = 1482 by omega] using case6Row_ok_c43 i (by omega) h2

private theorem case6MTree_41_44_nb (i : ℕ) (h1 : 1414 ≤ i) (h2 : i < 1510) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 1452 then case6NBound_c41 i h1 h else case6MTree_42_44_nb i (by omega) h2

private theorem case6MTree_41_44_mb (i : ℕ) (h1 : 1414 ≤ i) (h2 : i < 1510) :
    case6MTree_41_44.getD (i - 1414) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_41_44
  by_cases h : i < 1452
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_41_len]; omega)]; exact case6MRow_bind_c41 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_41_len]; omega), case6MRows_41_len, Nat.sub_sub]
    simpa [show 1414 + (1452 - 1414) = 1452 by omega] using case6MTree_42_44_mb i (by omega) h2

private theorem case6MTree_41_44_rk (i : ℕ) (h1 : 1414 ≤ i) (h2 : i < 1510) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_41_44.getD (i - 1414) []) case6NPacked) = true := by
  unfold case6MTree_41_44
  by_cases h : i < 1452
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_41_len]; omega)]; exact case6Row_ok_c41 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_41_len]; omega), case6MRows_41_len, Nat.sub_sub]
    simpa [show 1414 + (1452 - 1414) = 1452 by omega] using case6MTree_42_44_rk i (by omega) h2

private theorem case6MTree_45_47_nb (i : ℕ) (h1 : 1542 ≤ i) (h2 : i < 1601) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 1573 then case6NBound_c45 i h1 h else case6NBound_c46 i (by omega) h2

private theorem case6MTree_45_47_mb (i : ℕ) (h1 : 1542 ≤ i) (h2 : i < 1601) :
    case6MTree_45_47.getD (i - 1542) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_45_47
  by_cases h : i < 1573
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_45_len]; omega)]; exact case6MRow_bind_c45 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_45_len]; omega), case6MRows_45_len, Nat.sub_sub]
    simpa [show 1542 + (1573 - 1542) = 1573 by omega] using case6MRow_bind_c46 i (by omega) h2

private theorem case6MTree_45_47_rk (i : ℕ) (h1 : 1542 ≤ i) (h2 : i < 1601) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_45_47.getD (i - 1542) []) case6NPacked) = true := by
  unfold case6MTree_45_47
  by_cases h : i < 1573
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_45_len]; omega)]; exact case6Row_ok_c45 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_45_len]; omega), case6MRows_45_len, Nat.sub_sub]
    simpa [show 1542 + (1573 - 1542) = 1573 by omega] using case6Row_ok_c46 i (by omega) h2

private theorem case6MTree_44_47_nb (i : ℕ) (h1 : 1510 ≤ i) (h2 : i < 1601) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 1542 then case6NBound_c44 i h1 h else case6MTree_45_47_nb i (by omega) h2

private theorem case6MTree_44_47_mb (i : ℕ) (h1 : 1510 ≤ i) (h2 : i < 1601) :
    case6MTree_44_47.getD (i - 1510) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_44_47
  by_cases h : i < 1542
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_44_len]; omega)]; exact case6MRow_bind_c44 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_44_len]; omega), case6MRows_44_len, Nat.sub_sub]
    simpa [show 1510 + (1542 - 1510) = 1542 by omega] using case6MTree_45_47_mb i (by omega) h2

private theorem case6MTree_44_47_rk (i : ℕ) (h1 : 1510 ≤ i) (h2 : i < 1601) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_44_47.getD (i - 1510) []) case6NPacked) = true := by
  unfold case6MTree_44_47
  by_cases h : i < 1542
  · rw [getD_append_left_eq _ _ _ (by rw [case6MRows_44_len]; omega)]; exact case6Row_ok_c44 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MRows_44_len]; omega), case6MRows_44_len, Nat.sub_sub]
    simpa [show 1510 + (1542 - 1510) = 1542 by omega] using case6MTree_45_47_rk i (by omega) h2

private theorem case6MTree_41_47_nb (i : ℕ) (h1 : 1414 ≤ i) (h2 : i < 1601) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 1510 then case6MTree_41_44_nb i h1 h else case6MTree_44_47_nb i (by omega) h2

private theorem case6MTree_41_47_mb (i : ℕ) (h1 : 1414 ≤ i) (h2 : i < 1601) :
    case6MTree_41_47.getD (i - 1414) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_41_47
  by_cases h : i < 1510
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_41_44_len]; omega)]; exact case6MTree_41_44_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_41_44_len]; omega), case6MTree_41_44_len, Nat.sub_sub]
    simpa [show 1414 + (1510 - 1414) = 1510 by omega] using case6MTree_44_47_mb i (by omega) h2

private theorem case6MTree_41_47_rk (i : ℕ) (h1 : 1414 ≤ i) (h2 : i < 1601) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_41_47.getD (i - 1414) []) case6NPacked) = true := by
  unfold case6MTree_41_47
  by_cases h : i < 1510
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_41_44_len]; omega)]; exact case6MTree_41_44_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_41_44_len]; omega), case6MTree_41_44_len, Nat.sub_sub]
    simpa [show 1414 + (1510 - 1414) = 1510 by omega] using case6MTree_44_47_rk i (by omega) h2

private theorem case6MTree_35_47_nb (i : ℕ) (h1 : 1239 ≤ i) (h2 : i < 1601) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 1414 then case6MTree_35_41_nb i h1 h else case6MTree_41_47_nb i (by omega) h2

private theorem case6MTree_35_47_mb (i : ℕ) (h1 : 1239 ≤ i) (h2 : i < 1601) :
    case6MTree_35_47.getD (i - 1239) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_35_47
  by_cases h : i < 1414
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_35_41_len]; omega)]; exact case6MTree_35_41_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_35_41_len]; omega), case6MTree_35_41_len, Nat.sub_sub]
    simpa [show 1239 + (1414 - 1239) = 1414 by omega] using case6MTree_41_47_mb i (by omega) h2

private theorem case6MTree_35_47_rk (i : ℕ) (h1 : 1239 ≤ i) (h2 : i < 1601) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_35_47.getD (i - 1239) []) case6NPacked) = true := by
  unfold case6MTree_35_47
  by_cases h : i < 1414
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_35_41_len]; omega)]; exact case6MTree_35_41_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_35_41_len]; omega), case6MTree_35_41_len, Nat.sub_sub]
    simpa [show 1239 + (1414 - 1239) = 1414 by omega] using case6MTree_41_47_rk i (by omega) h2

private theorem case6MTree_23_47_nb (i : ℕ) (h1 : 831 ≤ i) (h2 : i < 1601) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 1239 then case6MTree_23_35_nb i h1 h else case6MTree_35_47_nb i (by omega) h2

private theorem case6MTree_23_47_mb (i : ℕ) (h1 : 831 ≤ i) (h2 : i < 1601) :
    case6MTree_23_47.getD (i - 831) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_23_47
  by_cases h : i < 1239
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_23_35_len]; omega)]; exact case6MTree_23_35_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_23_35_len]; omega), case6MTree_23_35_len, Nat.sub_sub]
    simpa [show 831 + (1239 - 831) = 1239 by omega] using case6MTree_35_47_mb i (by omega) h2

private theorem case6MTree_23_47_rk (i : ℕ) (h1 : 831 ≤ i) (h2 : i < 1601) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_23_47.getD (i - 831) []) case6NPacked) = true := by
  unfold case6MTree_23_47
  by_cases h : i < 1239
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_23_35_len]; omega)]; exact case6MTree_23_35_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_23_35_len]; omega), case6MTree_23_35_len, Nat.sub_sub]
    simpa [show 831 + (1239 - 831) = 1239 by omega] using case6MTree_35_47_rk i (by omega) h2

private theorem case6MTree_0_47_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1601) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true :=
  if h : i < 831 then case6MTree_0_23_nb i h1 h else case6MTree_23_47_nb i (by omega) h2

private theorem case6MTree_0_47_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1601) :
    case6MTree_0_47.getD (i - 0) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case6MTree_0_47
  by_cases h : i < 831
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_0_23_len]; omega)]; exact case6MTree_0_23_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_0_23_len]; omega), case6MTree_0_23_len, Nat.sub_sub]
    simpa [show 0 + (831 - 0) = 831 by omega] using case6MTree_23_47_mb i (by omega) h2

private theorem case6MTree_0_47_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1601) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MTree_0_47.getD (i - 0) []) case6NPacked) = true := by
  unfold case6MTree_0_47
  by_cases h : i < 831
  · rw [getD_append_left_eq _ _ _ (by rw [case6MTree_0_23_len]; omega)]; exact case6MTree_0_23_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case6MTree_0_23_len]; omega), case6MTree_0_23_len, Nat.sub_sub]
    simpa [show 0 + (831 - 0) = 831 by omega] using case6MTree_23_47_rk i (by omega) h2

private theorem case6NPacked_all_ok : ∀ x ∈ case6NPacked, checkLimbBoundB 32 4294967296 1009 1601 x = true := by
  intro x hx
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
  have hi' : i < 1601 := by simpa [case6NPacked_length] using hi
  have hx_eq : x = case6NPacked.getD i 0 := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hx_eq]; exact case6MTree_0_47_nb i (Nat.zero_le _) hi'

private theorem case6N_bound : ∀ r ∈ case6N, ∀ b ∈ r, b < 1009 := by
  intro r hr b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
  exact (checkLimbBoundB_sound 32 4294967296 1009 (by norm_num) (by omega) (by omega) 1601 x (case6NPacked_all_ok x hx)).1 j

private theorem case6NPacked_eq_map_gen (w : ℕ) (l : List ℕ)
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

private theorem case6NPacked_eq_map : case6NPacked = case6N.map (packLimbs 32) :=
  case6NPacked_eq_map_gen 1601 case6NPacked case6NPacked_all_ok

private theorem case6MRow_getD_bind (i : ℕ) (hi : i < 1601) :
    case6MRows.getD i [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  simpa using case6MTree_0_47_mb i (Nat.zero_le _) hi

private theorem case6_row_checks : ∀ i : ℕ, i < 1601 →
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows.getD i []) case6NPacked) = true := fun i hi => by
  simpa using case6MTree_0_47_rk i (Nat.zero_le _) hi

private theorem case6MRows_len : ∀ r ∈ case6MRows, r.length ≤ 1601 := by
  intro r hr
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 1601 := by simpa [case6MRows_length] using hi
  have hr_eq : r = case6MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case6MRow_getD_bind i hi', List.length_map, case6PivLow_length]

private theorem case6MRows_bound : ∀ r ∈ case6MRows, ∀ a ∈ r, a < 1009 := by
  intro r hr a ha
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 1601 := by simpa [case6MRows_length] using hi
  have hr_eq : r = case6MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case6MRow_getD_bind i hi'] at ha
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp ha
  unfold entryMod53
  have hlt := Int.emod_lt_of_pos (entryInt53 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (0 : ℤ) < 1009)
  have hnn := Int.emod_nonneg (entryInt53 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (1009 : ℤ) ≠ 0)
  exact (Int.toNat_lt hnn).mpr hlt

private theorem case6M_bind (i j : Fin 1601) :
    (case6MRows.getD i.val []).getD j.val 0 =
      entryMod53 1009 case6.n case6.V (case6Rows.getD i.val ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)
        (case6Low.getD (case6Cols j).val ⟨0, 0, 0⟩) := by
  rw [case6MRow_getD_bind i.val i.isLt]
  have hj : j.val < case6PivLow.length := by rw [case6PivLow_length]; exact j.isLt
  simp only [case6]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
    ← List.getD_eq_getElem case6PivLow ⟨0, 0, 0⟩ hj, case6PivLow_getD j]

theorem fiveThreeWitness_case6 {K : Type*} [Field K] [CharZero K] [DecidableEq K] :
    FiveThreeWitness K case6 :=
  fiveThreeWitness_of_row_checks_B case6_valid (R := 1601) (N := 1606) (p := 1009) (B := 32) (base := 4294967296)
    (by omega) (by norm_num) case6Cols case6Cols_inj
    case6Low case6Low_length case6Low_nodup case6Low_all_lower
    case6Rows case6Rows_length (expectedAllRows53_cover case6_valid case6Rows_eq_expected)
    case6MRows case6N case6MRows_length case6N_length case6MRows_len
    case6MRows_bound case6N_bound (by norm_num)
    case6M_bind case6NPacked case6NPacked_eq_map case6_row_checks

/-- Unconditional exclusion of slope cell `(7/4, 7/4)` for 5+3. -/
theorem fiveThree_case6_excludes {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    (F G : InfinityPoleMap K)
    (hPoles : F.poles = G.poles)
    (hE : (((F.marks (labelsFive K) \ G.marks (labelsThree K)).card +
      (G.marks (labelsThree K) \ F.marks (labelsFive K)).card : ℕ) : ℤ) ≤ 2 - (F.b : ℤ))
    (hz_fin : ∀ q ∈ F.poles,
      InSlopeCell case6.left case6.right
        ((rootMultiplicity q G.map.denom : ℚ) / (rootMultiplicity q F.map.denom : ℚ)))
    (hz_inf : InSlopeCell case6.left case6.right
      (((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ))) : False :=
  fiveThree_firstOrder_excludes case6_mem fiveThreeWitness_case6 F G hPoles hE hz_fin hz_inf

end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.fiveThreeWitness_case6
#print axioms Conjectures.Erdos.P931.fiveThree_case6_excludes
