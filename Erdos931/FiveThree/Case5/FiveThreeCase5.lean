module
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check0
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check1
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check2
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check3
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check4
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check5
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check6
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check7
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check8
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check9
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check10
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check11
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check12
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check13
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check14
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check15
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check16
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check17
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check18
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check19
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check20
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check21
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check22
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check23
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check24
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check25
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check26
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check27
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check28
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check29
public import Erdos931.FiveThree.Case5.FiveThreeCase5Check30

@[expose] public section

/-!
# Verified Case 5 (`(5/3, 7/4)`) of Proposition 5.1 for Erdős #931 (5+3)

Assembles 31 adaptive kernel-checked mod-1009 inverse chunks
(1397×1397, `B=32`-bit limbs) with `FiveThreeGenBridge`,
`FiveThreeFirstOrder`, and `FiveThreeWeights`. Zero `sorry`, zero
`native_decide`, zero extra axioms.
-/

namespace Conjectures.Erdos.P931
open Polynomial

private def case5MTree_1_3 : List (List ℕ) := case5MRows_1 ++ case5MRows_2
private theorem case5MTree_1_3_len : case5MTree_1_3.length = 100 := by simp only [case5MTree_1_3, List.length_append, case5MRows_1_len, case5MRows_2_len]
private def case5MTree_0_3 : List (List ℕ) := case5MRows_0 ++ case5MTree_1_3
private theorem case5MTree_0_3_len : case5MTree_0_3.length = 150 := by simp only [case5MTree_0_3, List.length_append, case5MRows_0_len, case5MTree_1_3_len]
private def case5MTree_3_5 : List (List ℕ) := case5MRows_3 ++ case5MRows_4
private theorem case5MTree_3_5_len : case5MTree_3_5.length = 100 := by simp only [case5MTree_3_5, List.length_append, case5MRows_3_len, case5MRows_4_len]
private def case5MTree_5_7 : List (List ℕ) := case5MRows_5 ++ case5MRows_6
private theorem case5MTree_5_7_len : case5MTree_5_7.length = 100 := by simp only [case5MTree_5_7, List.length_append, case5MRows_5_len, case5MRows_6_len]
private def case5MTree_3_7 : List (List ℕ) := case5MTree_3_5 ++ case5MTree_5_7
private theorem case5MTree_3_7_len : case5MTree_3_7.length = 200 := by simp only [case5MTree_3_7, List.length_append, case5MTree_3_5_len, case5MTree_5_7_len]
private def case5MTree_0_7 : List (List ℕ) := case5MTree_0_3 ++ case5MTree_3_7
private theorem case5MTree_0_7_len : case5MTree_0_7.length = 350 := by simp only [case5MTree_0_7, List.length_append, case5MTree_0_3_len, case5MTree_3_7_len]
private def case5MTree_7_9 : List (List ℕ) := case5MRows_7 ++ case5MRows_8
private theorem case5MTree_7_9_len : case5MTree_7_9.length = 69 := by simp only [case5MTree_7_9, List.length_append, case5MRows_7_len, case5MRows_8_len]
private def case5MTree_9_11 : List (List ℕ) := case5MRows_9 ++ case5MRows_10
private theorem case5MTree_9_11_len : case5MTree_9_11.length = 100 := by simp only [case5MTree_9_11, List.length_append, case5MRows_9_len, case5MRows_10_len]
private def case5MTree_7_11 : List (List ℕ) := case5MTree_7_9 ++ case5MTree_9_11
private theorem case5MTree_7_11_len : case5MTree_7_11.length = 169 := by simp only [case5MTree_7_11, List.length_append, case5MTree_7_9_len, case5MTree_9_11_len]
private def case5MTree_11_13 : List (List ℕ) := case5MRows_11 ++ case5MRows_12
private theorem case5MTree_11_13_len : case5MTree_11_13.length = 82 := by simp only [case5MTree_11_13, List.length_append, case5MRows_11_len, case5MRows_12_len]
private def case5MTree_13_15 : List (List ℕ) := case5MRows_13 ++ case5MRows_14
private theorem case5MTree_13_15_len : case5MTree_13_15.length = 83 := by simp only [case5MTree_13_15, List.length_append, case5MRows_13_len, case5MRows_14_len]
private def case5MTree_11_15 : List (List ℕ) := case5MTree_11_13 ++ case5MTree_13_15
private theorem case5MTree_11_15_len : case5MTree_11_15.length = 165 := by simp only [case5MTree_11_15, List.length_append, case5MTree_11_13_len, case5MTree_13_15_len]
private def case5MTree_7_15 : List (List ℕ) := case5MTree_7_11 ++ case5MTree_11_15
private theorem case5MTree_7_15_len : case5MTree_7_15.length = 334 := by simp only [case5MTree_7_15, List.length_append, case5MTree_7_11_len, case5MTree_11_15_len]
private def case5MTree_0_15 : List (List ℕ) := case5MTree_0_7 ++ case5MTree_7_15
private theorem case5MTree_0_15_len : case5MTree_0_15.length = 684 := by simp only [case5MTree_0_15, List.length_append, case5MTree_0_7_len, case5MTree_7_15_len]
private def case5MTree_15_17 : List (List ℕ) := case5MRows_15 ++ case5MRows_16
private theorem case5MTree_15_17_len : case5MTree_15_17.length = 93 := by simp only [case5MTree_15_17, List.length_append, case5MRows_15_len, case5MRows_16_len]
private def case5MTree_17_19 : List (List ℕ) := case5MRows_17 ++ case5MRows_18
private theorem case5MTree_17_19_len : case5MTree_17_19.length = 99 := by simp only [case5MTree_17_19, List.length_append, case5MRows_17_len, case5MRows_18_len]
private def case5MTree_15_19 : List (List ℕ) := case5MTree_15_17 ++ case5MTree_17_19
private theorem case5MTree_15_19_len : case5MTree_15_19.length = 192 := by simp only [case5MTree_15_19, List.length_append, case5MTree_15_17_len, case5MTree_17_19_len]
private def case5MTree_19_21 : List (List ℕ) := case5MRows_19 ++ case5MRows_20
private theorem case5MTree_19_21_len : case5MTree_19_21.length = 78 := by simp only [case5MTree_19_21, List.length_append, case5MRows_19_len, case5MRows_20_len]
private def case5MTree_21_23 : List (List ℕ) := case5MRows_21 ++ case5MRows_22
private theorem case5MTree_21_23_len : case5MTree_21_23.length = 100 := by simp only [case5MTree_21_23, List.length_append, case5MRows_21_len, case5MRows_22_len]
private def case5MTree_19_23 : List (List ℕ) := case5MTree_19_21 ++ case5MTree_21_23
private theorem case5MTree_19_23_len : case5MTree_19_23.length = 178 := by simp only [case5MTree_19_23, List.length_append, case5MTree_19_21_len, case5MTree_21_23_len]
private def case5MTree_15_23 : List (List ℕ) := case5MTree_15_19 ++ case5MTree_19_23
private theorem case5MTree_15_23_len : case5MTree_15_23.length = 370 := by simp only [case5MTree_15_23, List.length_append, case5MTree_15_19_len, case5MTree_19_23_len]
private def case5MTree_23_25 : List (List ℕ) := case5MRows_23 ++ case5MRows_24
private theorem case5MTree_23_25_len : case5MTree_23_25.length = 82 := by simp only [case5MTree_23_25, List.length_append, case5MRows_23_len, case5MRows_24_len]
private def case5MTree_25_27 : List (List ℕ) := case5MRows_25 ++ case5MRows_26
private theorem case5MTree_25_27_len : case5MTree_25_27.length = 85 := by simp only [case5MTree_25_27, List.length_append, case5MRows_25_len, case5MRows_26_len]
private def case5MTree_23_27 : List (List ℕ) := case5MTree_23_25 ++ case5MTree_25_27
private theorem case5MTree_23_27_len : case5MTree_23_27.length = 167 := by simp only [case5MTree_23_27, List.length_append, case5MTree_23_25_len, case5MTree_25_27_len]
private def case5MTree_27_29 : List (List ℕ) := case5MRows_27 ++ case5MRows_28
private theorem case5MTree_27_29_len : case5MTree_27_29.length = 88 := by simp only [case5MTree_27_29, List.length_append, case5MRows_27_len, case5MRows_28_len]
private def case5MTree_29_31 : List (List ℕ) := case5MRows_29 ++ case5MRows_30
private theorem case5MTree_29_31_len : case5MTree_29_31.length = 88 := by simp only [case5MTree_29_31, List.length_append, case5MRows_29_len, case5MRows_30_len]
private def case5MTree_27_31 : List (List ℕ) := case5MTree_27_29 ++ case5MTree_29_31
private theorem case5MTree_27_31_len : case5MTree_27_31.length = 176 := by simp only [case5MTree_27_31, List.length_append, case5MTree_27_29_len, case5MTree_29_31_len]
private def case5MTree_23_31 : List (List ℕ) := case5MTree_23_27 ++ case5MTree_27_31
private theorem case5MTree_23_31_len : case5MTree_23_31.length = 343 := by simp only [case5MTree_23_31, List.length_append, case5MTree_23_27_len, case5MTree_27_31_len]
private def case5MTree_15_31 : List (List ℕ) := case5MTree_15_23 ++ case5MTree_23_31
private theorem case5MTree_15_31_len : case5MTree_15_31.length = 713 := by simp only [case5MTree_15_31, List.length_append, case5MTree_15_23_len, case5MTree_23_31_len]
private def case5MTree_0_31 : List (List ℕ) := case5MTree_0_15 ++ case5MTree_15_31
private theorem case5MTree_0_31_len : case5MTree_0_31.length = 1397 := by simp only [case5MTree_0_31, List.length_append, case5MTree_0_15_len, case5MTree_15_31_len]

private abbrev case5MRows : List (List ℕ) := case5MTree_0_31
private theorem case5MRows_length : case5MRows.length = 1397 := case5MTree_0_31_len

private theorem case5MTree_1_3_nb (i : ℕ) (h1 : 50 ≤ i) (h2 : i < 150) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 100 then case5NBound_c1 i h1 h else case5NBound_c2 i (by omega) h2

private theorem case5MTree_1_3_mb (i : ℕ) (h1 : 50 ≤ i) (h2 : i < 150) :
    case5MTree_1_3.getD (i - 50) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_1_3
  by_cases h : i < 100
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_1_len]; omega)]; exact case5MRow_bind_c1 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_1_len]; omega), case5MRows_1_len, Nat.sub_sub]
    simpa [show 50 + (100 - 50) = 100 by omega] using case5MRow_bind_c2 i (by omega) h2

private theorem case5MTree_1_3_rk (i : ℕ) (h1 : 50 ≤ i) (h2 : i < 150) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_1_3.getD (i - 50) []) case5NPacked) = true := by
  unfold case5MTree_1_3
  by_cases h : i < 100
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_1_len]; omega)]; exact case5Row_ok_c1 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_1_len]; omega), case5MRows_1_len, Nat.sub_sub]
    simpa [show 50 + (100 - 50) = 100 by omega] using case5Row_ok_c2 i (by omega) h2

private theorem case5MTree_0_3_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 150) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 50 then case5NBound_c0 i h1 h else case5MTree_1_3_nb i (by omega) h2

private theorem case5MTree_0_3_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 150) :
    case5MTree_0_3.getD (i - 0) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_0_3
  by_cases h : i < 50
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_0_len]; omega)]; exact case5MRow_bind_c0 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_0_len]; omega), case5MRows_0_len, Nat.sub_sub]
    simpa [show 0 + (50 - 0) = 50 by omega] using case5MTree_1_3_mb i (by omega) h2

private theorem case5MTree_0_3_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 150) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_0_3.getD (i - 0) []) case5NPacked) = true := by
  unfold case5MTree_0_3
  by_cases h : i < 50
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_0_len]; omega)]; exact case5Row_ok_c0 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_0_len]; omega), case5MRows_0_len, Nat.sub_sub]
    simpa [show 0 + (50 - 0) = 50 by omega] using case5MTree_1_3_rk i (by omega) h2

private theorem case5MTree_3_5_nb (i : ℕ) (h1 : 150 ≤ i) (h2 : i < 250) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 200 then case5NBound_c3 i h1 h else case5NBound_c4 i (by omega) h2

private theorem case5MTree_3_5_mb (i : ℕ) (h1 : 150 ≤ i) (h2 : i < 250) :
    case5MTree_3_5.getD (i - 150) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_3_5
  by_cases h : i < 200
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_3_len]; omega)]; exact case5MRow_bind_c3 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_3_len]; omega), case5MRows_3_len, Nat.sub_sub]
    simpa [show 150 + (200 - 150) = 200 by omega] using case5MRow_bind_c4 i (by omega) h2

private theorem case5MTree_3_5_rk (i : ℕ) (h1 : 150 ≤ i) (h2 : i < 250) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_3_5.getD (i - 150) []) case5NPacked) = true := by
  unfold case5MTree_3_5
  by_cases h : i < 200
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_3_len]; omega)]; exact case5Row_ok_c3 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_3_len]; omega), case5MRows_3_len, Nat.sub_sub]
    simpa [show 150 + (200 - 150) = 200 by omega] using case5Row_ok_c4 i (by omega) h2

private theorem case5MTree_5_7_nb (i : ℕ) (h1 : 250 ≤ i) (h2 : i < 350) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 300 then case5NBound_c5 i h1 h else case5NBound_c6 i (by omega) h2

private theorem case5MTree_5_7_mb (i : ℕ) (h1 : 250 ≤ i) (h2 : i < 350) :
    case5MTree_5_7.getD (i - 250) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_5_7
  by_cases h : i < 300
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_5_len]; omega)]; exact case5MRow_bind_c5 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_5_len]; omega), case5MRows_5_len, Nat.sub_sub]
    simpa [show 250 + (300 - 250) = 300 by omega] using case5MRow_bind_c6 i (by omega) h2

private theorem case5MTree_5_7_rk (i : ℕ) (h1 : 250 ≤ i) (h2 : i < 350) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_5_7.getD (i - 250) []) case5NPacked) = true := by
  unfold case5MTree_5_7
  by_cases h : i < 300
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_5_len]; omega)]; exact case5Row_ok_c5 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_5_len]; omega), case5MRows_5_len, Nat.sub_sub]
    simpa [show 250 + (300 - 250) = 300 by omega] using case5Row_ok_c6 i (by omega) h2

private theorem case5MTree_3_7_nb (i : ℕ) (h1 : 150 ≤ i) (h2 : i < 350) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 250 then case5MTree_3_5_nb i h1 h else case5MTree_5_7_nb i (by omega) h2

private theorem case5MTree_3_7_mb (i : ℕ) (h1 : 150 ≤ i) (h2 : i < 350) :
    case5MTree_3_7.getD (i - 150) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_3_7
  by_cases h : i < 250
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_3_5_len]; omega)]; exact case5MTree_3_5_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_3_5_len]; omega), case5MTree_3_5_len, Nat.sub_sub]
    simpa [show 150 + (250 - 150) = 250 by omega] using case5MTree_5_7_mb i (by omega) h2

private theorem case5MTree_3_7_rk (i : ℕ) (h1 : 150 ≤ i) (h2 : i < 350) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_3_7.getD (i - 150) []) case5NPacked) = true := by
  unfold case5MTree_3_7
  by_cases h : i < 250
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_3_5_len]; omega)]; exact case5MTree_3_5_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_3_5_len]; omega), case5MTree_3_5_len, Nat.sub_sub]
    simpa [show 150 + (250 - 150) = 250 by omega] using case5MTree_5_7_rk i (by omega) h2

private theorem case5MTree_0_7_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 350) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 150 then case5MTree_0_3_nb i h1 h else case5MTree_3_7_nb i (by omega) h2

private theorem case5MTree_0_7_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 350) :
    case5MTree_0_7.getD (i - 0) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_0_7
  by_cases h : i < 150
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_0_3_len]; omega)]; exact case5MTree_0_3_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_0_3_len]; omega), case5MTree_0_3_len, Nat.sub_sub]
    simpa [show 0 + (150 - 0) = 150 by omega] using case5MTree_3_7_mb i (by omega) h2

private theorem case5MTree_0_7_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 350) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_0_7.getD (i - 0) []) case5NPacked) = true := by
  unfold case5MTree_0_7
  by_cases h : i < 150
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_0_3_len]; omega)]; exact case5MTree_0_3_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_0_3_len]; omega), case5MTree_0_3_len, Nat.sub_sub]
    simpa [show 0 + (150 - 0) = 150 by omega] using case5MTree_3_7_rk i (by omega) h2

private theorem case5MTree_7_9_nb (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 419) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 389 then case5NBound_c7 i h1 h else case5NBound_c8 i (by omega) h2

private theorem case5MTree_7_9_mb (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 419) :
    case5MTree_7_9.getD (i - 350) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_7_9
  by_cases h : i < 389
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_7_len]; omega)]; exact case5MRow_bind_c7 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_7_len]; omega), case5MRows_7_len, Nat.sub_sub]
    simpa [show 350 + (389 - 350) = 389 by omega] using case5MRow_bind_c8 i (by omega) h2

private theorem case5MTree_7_9_rk (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 419) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_7_9.getD (i - 350) []) case5NPacked) = true := by
  unfold case5MTree_7_9
  by_cases h : i < 389
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_7_len]; omega)]; exact case5Row_ok_c7 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_7_len]; omega), case5MRows_7_len, Nat.sub_sub]
    simpa [show 350 + (389 - 350) = 389 by omega] using case5Row_ok_c8 i (by omega) h2

private theorem case5MTree_9_11_nb (i : ℕ) (h1 : 419 ≤ i) (h2 : i < 519) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 469 then case5NBound_c9 i h1 h else case5NBound_c10 i (by omega) h2

private theorem case5MTree_9_11_mb (i : ℕ) (h1 : 419 ≤ i) (h2 : i < 519) :
    case5MTree_9_11.getD (i - 419) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_9_11
  by_cases h : i < 469
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_9_len]; omega)]; exact case5MRow_bind_c9 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_9_len]; omega), case5MRows_9_len, Nat.sub_sub]
    simpa [show 419 + (469 - 419) = 469 by omega] using case5MRow_bind_c10 i (by omega) h2

private theorem case5MTree_9_11_rk (i : ℕ) (h1 : 419 ≤ i) (h2 : i < 519) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_9_11.getD (i - 419) []) case5NPacked) = true := by
  unfold case5MTree_9_11
  by_cases h : i < 469
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_9_len]; omega)]; exact case5Row_ok_c9 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_9_len]; omega), case5MRows_9_len, Nat.sub_sub]
    simpa [show 419 + (469 - 419) = 469 by omega] using case5Row_ok_c10 i (by omega) h2

private theorem case5MTree_7_11_nb (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 519) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 419 then case5MTree_7_9_nb i h1 h else case5MTree_9_11_nb i (by omega) h2

private theorem case5MTree_7_11_mb (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 519) :
    case5MTree_7_11.getD (i - 350) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_7_11
  by_cases h : i < 419
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_7_9_len]; omega)]; exact case5MTree_7_9_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_7_9_len]; omega), case5MTree_7_9_len, Nat.sub_sub]
    simpa [show 350 + (419 - 350) = 419 by omega] using case5MTree_9_11_mb i (by omega) h2

private theorem case5MTree_7_11_rk (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 519) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_7_11.getD (i - 350) []) case5NPacked) = true := by
  unfold case5MTree_7_11
  by_cases h : i < 419
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_7_9_len]; omega)]; exact case5MTree_7_9_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_7_9_len]; omega), case5MTree_7_9_len, Nat.sub_sub]
    simpa [show 350 + (419 - 350) = 419 by omega] using case5MTree_9_11_rk i (by omega) h2

private theorem case5MTree_11_13_nb (i : ℕ) (h1 : 519 ≤ i) (h2 : i < 601) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 551 then case5NBound_c11 i h1 h else case5NBound_c12 i (by omega) h2

private theorem case5MTree_11_13_mb (i : ℕ) (h1 : 519 ≤ i) (h2 : i < 601) :
    case5MTree_11_13.getD (i - 519) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_11_13
  by_cases h : i < 551
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_11_len]; omega)]; exact case5MRow_bind_c11 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_11_len]; omega), case5MRows_11_len, Nat.sub_sub]
    simpa [show 519 + (551 - 519) = 551 by omega] using case5MRow_bind_c12 i (by omega) h2

private theorem case5MTree_11_13_rk (i : ℕ) (h1 : 519 ≤ i) (h2 : i < 601) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_11_13.getD (i - 519) []) case5NPacked) = true := by
  unfold case5MTree_11_13
  by_cases h : i < 551
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_11_len]; omega)]; exact case5Row_ok_c11 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_11_len]; omega), case5MRows_11_len, Nat.sub_sub]
    simpa [show 519 + (551 - 519) = 551 by omega] using case5Row_ok_c12 i (by omega) h2

private theorem case5MTree_13_15_nb (i : ℕ) (h1 : 601 ≤ i) (h2 : i < 684) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 635 then case5NBound_c13 i h1 h else case5NBound_c14 i (by omega) h2

private theorem case5MTree_13_15_mb (i : ℕ) (h1 : 601 ≤ i) (h2 : i < 684) :
    case5MTree_13_15.getD (i - 601) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_13_15
  by_cases h : i < 635
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_13_len]; omega)]; exact case5MRow_bind_c13 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_13_len]; omega), case5MRows_13_len, Nat.sub_sub]
    simpa [show 601 + (635 - 601) = 635 by omega] using case5MRow_bind_c14 i (by omega) h2

private theorem case5MTree_13_15_rk (i : ℕ) (h1 : 601 ≤ i) (h2 : i < 684) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_13_15.getD (i - 601) []) case5NPacked) = true := by
  unfold case5MTree_13_15
  by_cases h : i < 635
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_13_len]; omega)]; exact case5Row_ok_c13 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_13_len]; omega), case5MRows_13_len, Nat.sub_sub]
    simpa [show 601 + (635 - 601) = 635 by omega] using case5Row_ok_c14 i (by omega) h2

private theorem case5MTree_11_15_nb (i : ℕ) (h1 : 519 ≤ i) (h2 : i < 684) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 601 then case5MTree_11_13_nb i h1 h else case5MTree_13_15_nb i (by omega) h2

private theorem case5MTree_11_15_mb (i : ℕ) (h1 : 519 ≤ i) (h2 : i < 684) :
    case5MTree_11_15.getD (i - 519) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_11_15
  by_cases h : i < 601
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_11_13_len]; omega)]; exact case5MTree_11_13_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_11_13_len]; omega), case5MTree_11_13_len, Nat.sub_sub]
    simpa [show 519 + (601 - 519) = 601 by omega] using case5MTree_13_15_mb i (by omega) h2

private theorem case5MTree_11_15_rk (i : ℕ) (h1 : 519 ≤ i) (h2 : i < 684) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_11_15.getD (i - 519) []) case5NPacked) = true := by
  unfold case5MTree_11_15
  by_cases h : i < 601
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_11_13_len]; omega)]; exact case5MTree_11_13_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_11_13_len]; omega), case5MTree_11_13_len, Nat.sub_sub]
    simpa [show 519 + (601 - 519) = 601 by omega] using case5MTree_13_15_rk i (by omega) h2

private theorem case5MTree_7_15_nb (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 684) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 519 then case5MTree_7_11_nb i h1 h else case5MTree_11_15_nb i (by omega) h2

private theorem case5MTree_7_15_mb (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 684) :
    case5MTree_7_15.getD (i - 350) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_7_15
  by_cases h : i < 519
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_7_11_len]; omega)]; exact case5MTree_7_11_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_7_11_len]; omega), case5MTree_7_11_len, Nat.sub_sub]
    simpa [show 350 + (519 - 350) = 519 by omega] using case5MTree_11_15_mb i (by omega) h2

private theorem case5MTree_7_15_rk (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 684) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_7_15.getD (i - 350) []) case5NPacked) = true := by
  unfold case5MTree_7_15
  by_cases h : i < 519
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_7_11_len]; omega)]; exact case5MTree_7_11_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_7_11_len]; omega), case5MTree_7_11_len, Nat.sub_sub]
    simpa [show 350 + (519 - 350) = 519 by omega] using case5MTree_11_15_rk i (by omega) h2

private theorem case5MTree_0_15_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 684) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 350 then case5MTree_0_7_nb i h1 h else case5MTree_7_15_nb i (by omega) h2

private theorem case5MTree_0_15_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 684) :
    case5MTree_0_15.getD (i - 0) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_0_15
  by_cases h : i < 350
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_0_7_len]; omega)]; exact case5MTree_0_7_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_0_7_len]; omega), case5MTree_0_7_len, Nat.sub_sub]
    simpa [show 0 + (350 - 0) = 350 by omega] using case5MTree_7_15_mb i (by omega) h2

private theorem case5MTree_0_15_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 684) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_0_15.getD (i - 0) []) case5NPacked) = true := by
  unfold case5MTree_0_15
  by_cases h : i < 350
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_0_7_len]; omega)]; exact case5MTree_0_7_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_0_7_len]; omega), case5MTree_0_7_len, Nat.sub_sub]
    simpa [show 0 + (350 - 0) = 350 by omega] using case5MTree_7_15_rk i (by omega) h2

private theorem case5MTree_15_17_nb (i : ℕ) (h1 : 684 ≤ i) (h2 : i < 777) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 731 then case5NBound_c15 i h1 h else case5NBound_c16 i (by omega) h2

private theorem case5MTree_15_17_mb (i : ℕ) (h1 : 684 ≤ i) (h2 : i < 777) :
    case5MTree_15_17.getD (i - 684) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_15_17
  by_cases h : i < 731
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_15_len]; omega)]; exact case5MRow_bind_c15 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_15_len]; omega), case5MRows_15_len, Nat.sub_sub]
    simpa [show 684 + (731 - 684) = 731 by omega] using case5MRow_bind_c16 i (by omega) h2

private theorem case5MTree_15_17_rk (i : ℕ) (h1 : 684 ≤ i) (h2 : i < 777) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_15_17.getD (i - 684) []) case5NPacked) = true := by
  unfold case5MTree_15_17
  by_cases h : i < 731
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_15_len]; omega)]; exact case5Row_ok_c15 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_15_len]; omega), case5MRows_15_len, Nat.sub_sub]
    simpa [show 684 + (731 - 684) = 731 by omega] using case5Row_ok_c16 i (by omega) h2

private theorem case5MTree_17_19_nb (i : ℕ) (h1 : 777 ≤ i) (h2 : i < 876) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 826 then case5NBound_c17 i h1 h else case5NBound_c18 i (by omega) h2

private theorem case5MTree_17_19_mb (i : ℕ) (h1 : 777 ≤ i) (h2 : i < 876) :
    case5MTree_17_19.getD (i - 777) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_17_19
  by_cases h : i < 826
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_17_len]; omega)]; exact case5MRow_bind_c17 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_17_len]; omega), case5MRows_17_len, Nat.sub_sub]
    simpa [show 777 + (826 - 777) = 826 by omega] using case5MRow_bind_c18 i (by omega) h2

private theorem case5MTree_17_19_rk (i : ℕ) (h1 : 777 ≤ i) (h2 : i < 876) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_17_19.getD (i - 777) []) case5NPacked) = true := by
  unfold case5MTree_17_19
  by_cases h : i < 826
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_17_len]; omega)]; exact case5Row_ok_c17 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_17_len]; omega), case5MRows_17_len, Nat.sub_sub]
    simpa [show 777 + (826 - 777) = 826 by omega] using case5Row_ok_c18 i (by omega) h2

private theorem case5MTree_15_19_nb (i : ℕ) (h1 : 684 ≤ i) (h2 : i < 876) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 777 then case5MTree_15_17_nb i h1 h else case5MTree_17_19_nb i (by omega) h2

private theorem case5MTree_15_19_mb (i : ℕ) (h1 : 684 ≤ i) (h2 : i < 876) :
    case5MTree_15_19.getD (i - 684) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_15_19
  by_cases h : i < 777
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_15_17_len]; omega)]; exact case5MTree_15_17_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_15_17_len]; omega), case5MTree_15_17_len, Nat.sub_sub]
    simpa [show 684 + (777 - 684) = 777 by omega] using case5MTree_17_19_mb i (by omega) h2

private theorem case5MTree_15_19_rk (i : ℕ) (h1 : 684 ≤ i) (h2 : i < 876) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_15_19.getD (i - 684) []) case5NPacked) = true := by
  unfold case5MTree_15_19
  by_cases h : i < 777
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_15_17_len]; omega)]; exact case5MTree_15_17_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_15_17_len]; omega), case5MTree_15_17_len, Nat.sub_sub]
    simpa [show 684 + (777 - 684) = 777 by omega] using case5MTree_17_19_rk i (by omega) h2

private theorem case5MTree_19_21_nb (i : ℕ) (h1 : 876 ≤ i) (h2 : i < 954) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 924 then case5NBound_c19 i h1 h else case5NBound_c20 i (by omega) h2

private theorem case5MTree_19_21_mb (i : ℕ) (h1 : 876 ≤ i) (h2 : i < 954) :
    case5MTree_19_21.getD (i - 876) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_19_21
  by_cases h : i < 924
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_19_len]; omega)]; exact case5MRow_bind_c19 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_19_len]; omega), case5MRows_19_len, Nat.sub_sub]
    simpa [show 876 + (924 - 876) = 924 by omega] using case5MRow_bind_c20 i (by omega) h2

private theorem case5MTree_19_21_rk (i : ℕ) (h1 : 876 ≤ i) (h2 : i < 954) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_19_21.getD (i - 876) []) case5NPacked) = true := by
  unfold case5MTree_19_21
  by_cases h : i < 924
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_19_len]; omega)]; exact case5Row_ok_c19 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_19_len]; omega), case5MRows_19_len, Nat.sub_sub]
    simpa [show 876 + (924 - 876) = 924 by omega] using case5Row_ok_c20 i (by omega) h2

private theorem case5MTree_21_23_nb (i : ℕ) (h1 : 954 ≤ i) (h2 : i < 1054) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 1004 then case5NBound_c21 i h1 h else case5NBound_c22 i (by omega) h2

private theorem case5MTree_21_23_mb (i : ℕ) (h1 : 954 ≤ i) (h2 : i < 1054) :
    case5MTree_21_23.getD (i - 954) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_21_23
  by_cases h : i < 1004
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_21_len]; omega)]; exact case5MRow_bind_c21 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_21_len]; omega), case5MRows_21_len, Nat.sub_sub]
    simpa [show 954 + (1004 - 954) = 1004 by omega] using case5MRow_bind_c22 i (by omega) h2

private theorem case5MTree_21_23_rk (i : ℕ) (h1 : 954 ≤ i) (h2 : i < 1054) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_21_23.getD (i - 954) []) case5NPacked) = true := by
  unfold case5MTree_21_23
  by_cases h : i < 1004
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_21_len]; omega)]; exact case5Row_ok_c21 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_21_len]; omega), case5MRows_21_len, Nat.sub_sub]
    simpa [show 954 + (1004 - 954) = 1004 by omega] using case5Row_ok_c22 i (by omega) h2

private theorem case5MTree_19_23_nb (i : ℕ) (h1 : 876 ≤ i) (h2 : i < 1054) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 954 then case5MTree_19_21_nb i h1 h else case5MTree_21_23_nb i (by omega) h2

private theorem case5MTree_19_23_mb (i : ℕ) (h1 : 876 ≤ i) (h2 : i < 1054) :
    case5MTree_19_23.getD (i - 876) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_19_23
  by_cases h : i < 954
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_19_21_len]; omega)]; exact case5MTree_19_21_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_19_21_len]; omega), case5MTree_19_21_len, Nat.sub_sub]
    simpa [show 876 + (954 - 876) = 954 by omega] using case5MTree_21_23_mb i (by omega) h2

private theorem case5MTree_19_23_rk (i : ℕ) (h1 : 876 ≤ i) (h2 : i < 1054) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_19_23.getD (i - 876) []) case5NPacked) = true := by
  unfold case5MTree_19_23
  by_cases h : i < 954
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_19_21_len]; omega)]; exact case5MTree_19_21_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_19_21_len]; omega), case5MTree_19_21_len, Nat.sub_sub]
    simpa [show 876 + (954 - 876) = 954 by omega] using case5MTree_21_23_rk i (by omega) h2

private theorem case5MTree_15_23_nb (i : ℕ) (h1 : 684 ≤ i) (h2 : i < 1054) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 876 then case5MTree_15_19_nb i h1 h else case5MTree_19_23_nb i (by omega) h2

private theorem case5MTree_15_23_mb (i : ℕ) (h1 : 684 ≤ i) (h2 : i < 1054) :
    case5MTree_15_23.getD (i - 684) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_15_23
  by_cases h : i < 876
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_15_19_len]; omega)]; exact case5MTree_15_19_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_15_19_len]; omega), case5MTree_15_19_len, Nat.sub_sub]
    simpa [show 684 + (876 - 684) = 876 by omega] using case5MTree_19_23_mb i (by omega) h2

private theorem case5MTree_15_23_rk (i : ℕ) (h1 : 684 ≤ i) (h2 : i < 1054) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_15_23.getD (i - 684) []) case5NPacked) = true := by
  unfold case5MTree_15_23
  by_cases h : i < 876
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_15_19_len]; omega)]; exact case5MTree_15_19_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_15_19_len]; omega), case5MTree_15_19_len, Nat.sub_sub]
    simpa [show 684 + (876 - 684) = 876 by omega] using case5MTree_19_23_rk i (by omega) h2

private theorem case5MTree_23_25_nb (i : ℕ) (h1 : 1054 ≤ i) (h2 : i < 1136) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 1087 then case5NBound_c23 i h1 h else case5NBound_c24 i (by omega) h2

private theorem case5MTree_23_25_mb (i : ℕ) (h1 : 1054 ≤ i) (h2 : i < 1136) :
    case5MTree_23_25.getD (i - 1054) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_23_25
  by_cases h : i < 1087
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_23_len]; omega)]; exact case5MRow_bind_c23 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_23_len]; omega), case5MRows_23_len, Nat.sub_sub]
    simpa [show 1054 + (1087 - 1054) = 1087 by omega] using case5MRow_bind_c24 i (by omega) h2

private theorem case5MTree_23_25_rk (i : ℕ) (h1 : 1054 ≤ i) (h2 : i < 1136) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_23_25.getD (i - 1054) []) case5NPacked) = true := by
  unfold case5MTree_23_25
  by_cases h : i < 1087
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_23_len]; omega)]; exact case5Row_ok_c23 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_23_len]; omega), case5MRows_23_len, Nat.sub_sub]
    simpa [show 1054 + (1087 - 1054) = 1087 by omega] using case5Row_ok_c24 i (by omega) h2

private theorem case5MTree_25_27_nb (i : ℕ) (h1 : 1136 ≤ i) (h2 : i < 1221) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 1173 then case5NBound_c25 i h1 h else case5NBound_c26 i (by omega) h2

private theorem case5MTree_25_27_mb (i : ℕ) (h1 : 1136 ≤ i) (h2 : i < 1221) :
    case5MTree_25_27.getD (i - 1136) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_25_27
  by_cases h : i < 1173
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_25_len]; omega)]; exact case5MRow_bind_c25 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_25_len]; omega), case5MRows_25_len, Nat.sub_sub]
    simpa [show 1136 + (1173 - 1136) = 1173 by omega] using case5MRow_bind_c26 i (by omega) h2

private theorem case5MTree_25_27_rk (i : ℕ) (h1 : 1136 ≤ i) (h2 : i < 1221) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_25_27.getD (i - 1136) []) case5NPacked) = true := by
  unfold case5MTree_25_27
  by_cases h : i < 1173
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_25_len]; omega)]; exact case5Row_ok_c25 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_25_len]; omega), case5MRows_25_len, Nat.sub_sub]
    simpa [show 1136 + (1173 - 1136) = 1173 by omega] using case5Row_ok_c26 i (by omega) h2

private theorem case5MTree_23_27_nb (i : ℕ) (h1 : 1054 ≤ i) (h2 : i < 1221) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 1136 then case5MTree_23_25_nb i h1 h else case5MTree_25_27_nb i (by omega) h2

private theorem case5MTree_23_27_mb (i : ℕ) (h1 : 1054 ≤ i) (h2 : i < 1221) :
    case5MTree_23_27.getD (i - 1054) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_23_27
  by_cases h : i < 1136
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_23_25_len]; omega)]; exact case5MTree_23_25_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_23_25_len]; omega), case5MTree_23_25_len, Nat.sub_sub]
    simpa [show 1054 + (1136 - 1054) = 1136 by omega] using case5MTree_25_27_mb i (by omega) h2

private theorem case5MTree_23_27_rk (i : ℕ) (h1 : 1054 ≤ i) (h2 : i < 1221) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_23_27.getD (i - 1054) []) case5NPacked) = true := by
  unfold case5MTree_23_27
  by_cases h : i < 1136
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_23_25_len]; omega)]; exact case5MTree_23_25_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_23_25_len]; omega), case5MTree_23_25_len, Nat.sub_sub]
    simpa [show 1054 + (1136 - 1054) = 1136 by omega] using case5MTree_25_27_rk i (by omega) h2

private theorem case5MTree_27_29_nb (i : ℕ) (h1 : 1221 ≤ i) (h2 : i < 1309) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 1263 then case5NBound_c27 i h1 h else case5NBound_c28 i (by omega) h2

private theorem case5MTree_27_29_mb (i : ℕ) (h1 : 1221 ≤ i) (h2 : i < 1309) :
    case5MTree_27_29.getD (i - 1221) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_27_29
  by_cases h : i < 1263
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_27_len]; omega)]; exact case5MRow_bind_c27 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_27_len]; omega), case5MRows_27_len, Nat.sub_sub]
    simpa [show 1221 + (1263 - 1221) = 1263 by omega] using case5MRow_bind_c28 i (by omega) h2

private theorem case5MTree_27_29_rk (i : ℕ) (h1 : 1221 ≤ i) (h2 : i < 1309) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_27_29.getD (i - 1221) []) case5NPacked) = true := by
  unfold case5MTree_27_29
  by_cases h : i < 1263
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_27_len]; omega)]; exact case5Row_ok_c27 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_27_len]; omega), case5MRows_27_len, Nat.sub_sub]
    simpa [show 1221 + (1263 - 1221) = 1263 by omega] using case5Row_ok_c28 i (by omega) h2

private theorem case5MTree_29_31_nb (i : ℕ) (h1 : 1309 ≤ i) (h2 : i < 1397) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 1359 then case5NBound_c29 i h1 h else case5NBound_c30 i (by omega) h2

private theorem case5MTree_29_31_mb (i : ℕ) (h1 : 1309 ≤ i) (h2 : i < 1397) :
    case5MTree_29_31.getD (i - 1309) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_29_31
  by_cases h : i < 1359
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_29_len]; omega)]; exact case5MRow_bind_c29 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_29_len]; omega), case5MRows_29_len, Nat.sub_sub]
    simpa [show 1309 + (1359 - 1309) = 1359 by omega] using case5MRow_bind_c30 i (by omega) h2

private theorem case5MTree_29_31_rk (i : ℕ) (h1 : 1309 ≤ i) (h2 : i < 1397) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_29_31.getD (i - 1309) []) case5NPacked) = true := by
  unfold case5MTree_29_31
  by_cases h : i < 1359
  · rw [getD_append_left_eq _ _ _ (by rw [case5MRows_29_len]; omega)]; exact case5Row_ok_c29 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MRows_29_len]; omega), case5MRows_29_len, Nat.sub_sub]
    simpa [show 1309 + (1359 - 1309) = 1359 by omega] using case5Row_ok_c30 i (by omega) h2

private theorem case5MTree_27_31_nb (i : ℕ) (h1 : 1221 ≤ i) (h2 : i < 1397) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 1309 then case5MTree_27_29_nb i h1 h else case5MTree_29_31_nb i (by omega) h2

private theorem case5MTree_27_31_mb (i : ℕ) (h1 : 1221 ≤ i) (h2 : i < 1397) :
    case5MTree_27_31.getD (i - 1221) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_27_31
  by_cases h : i < 1309
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_27_29_len]; omega)]; exact case5MTree_27_29_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_27_29_len]; omega), case5MTree_27_29_len, Nat.sub_sub]
    simpa [show 1221 + (1309 - 1221) = 1309 by omega] using case5MTree_29_31_mb i (by omega) h2

private theorem case5MTree_27_31_rk (i : ℕ) (h1 : 1221 ≤ i) (h2 : i < 1397) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_27_31.getD (i - 1221) []) case5NPacked) = true := by
  unfold case5MTree_27_31
  by_cases h : i < 1309
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_27_29_len]; omega)]; exact case5MTree_27_29_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_27_29_len]; omega), case5MTree_27_29_len, Nat.sub_sub]
    simpa [show 1221 + (1309 - 1221) = 1309 by omega] using case5MTree_29_31_rk i (by omega) h2

private theorem case5MTree_23_31_nb (i : ℕ) (h1 : 1054 ≤ i) (h2 : i < 1397) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 1221 then case5MTree_23_27_nb i h1 h else case5MTree_27_31_nb i (by omega) h2

private theorem case5MTree_23_31_mb (i : ℕ) (h1 : 1054 ≤ i) (h2 : i < 1397) :
    case5MTree_23_31.getD (i - 1054) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_23_31
  by_cases h : i < 1221
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_23_27_len]; omega)]; exact case5MTree_23_27_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_23_27_len]; omega), case5MTree_23_27_len, Nat.sub_sub]
    simpa [show 1054 + (1221 - 1054) = 1221 by omega] using case5MTree_27_31_mb i (by omega) h2

private theorem case5MTree_23_31_rk (i : ℕ) (h1 : 1054 ≤ i) (h2 : i < 1397) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_23_31.getD (i - 1054) []) case5NPacked) = true := by
  unfold case5MTree_23_31
  by_cases h : i < 1221
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_23_27_len]; omega)]; exact case5MTree_23_27_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_23_27_len]; omega), case5MTree_23_27_len, Nat.sub_sub]
    simpa [show 1054 + (1221 - 1054) = 1221 by omega] using case5MTree_27_31_rk i (by omega) h2

private theorem case5MTree_15_31_nb (i : ℕ) (h1 : 684 ≤ i) (h2 : i < 1397) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 1054 then case5MTree_15_23_nb i h1 h else case5MTree_23_31_nb i (by omega) h2

private theorem case5MTree_15_31_mb (i : ℕ) (h1 : 684 ≤ i) (h2 : i < 1397) :
    case5MTree_15_31.getD (i - 684) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_15_31
  by_cases h : i < 1054
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_15_23_len]; omega)]; exact case5MTree_15_23_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_15_23_len]; omega), case5MTree_15_23_len, Nat.sub_sub]
    simpa [show 684 + (1054 - 684) = 1054 by omega] using case5MTree_23_31_mb i (by omega) h2

private theorem case5MTree_15_31_rk (i : ℕ) (h1 : 684 ≤ i) (h2 : i < 1397) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_15_31.getD (i - 684) []) case5NPacked) = true := by
  unfold case5MTree_15_31
  by_cases h : i < 1054
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_15_23_len]; omega)]; exact case5MTree_15_23_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_15_23_len]; omega), case5MTree_15_23_len, Nat.sub_sub]
    simpa [show 684 + (1054 - 684) = 1054 by omega] using case5MTree_23_31_rk i (by omega) h2

private theorem case5MTree_0_31_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1397) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true :=
  if h : i < 684 then case5MTree_0_15_nb i h1 h else case5MTree_15_31_nb i (by omega) h2

private theorem case5MTree_0_31_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1397) :
    case5MTree_0_31.getD (i - 0) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case5MTree_0_31
  by_cases h : i < 684
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_0_15_len]; omega)]; exact case5MTree_0_15_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_0_15_len]; omega), case5MTree_0_15_len, Nat.sub_sub]
    simpa [show 0 + (684 - 0) = 684 by omega] using case5MTree_15_31_mb i (by omega) h2

private theorem case5MTree_0_31_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1397) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MTree_0_31.getD (i - 0) []) case5NPacked) = true := by
  unfold case5MTree_0_31
  by_cases h : i < 684
  · rw [getD_append_left_eq _ _ _ (by rw [case5MTree_0_15_len]; omega)]; exact case5MTree_0_15_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case5MTree_0_15_len]; omega), case5MTree_0_15_len, Nat.sub_sub]
    simpa [show 0 + (684 - 0) = 684 by omega] using case5MTree_15_31_rk i (by omega) h2

private theorem case5NPacked_all_ok : ∀ x ∈ case5NPacked, checkLimbBoundB 32 4294967296 1009 1397 x = true := by
  intro x hx
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
  have hi' : i < 1397 := by simpa [case5NPacked_length] using hi
  have hx_eq : x = case5NPacked.getD i 0 := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hx_eq]; exact case5MTree_0_31_nb i (Nat.zero_le _) hi'

private theorem case5N_bound : ∀ r ∈ case5N, ∀ b ∈ r, b < 1009 := by
  intro r hr b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
  exact (checkLimbBoundB_sound 32 4294967296 1009 (by norm_num) (by omega) (by omega) 1397 x (case5NPacked_all_ok x hx)).1 j

private theorem case5NPacked_eq_map_gen (w : ℕ) (l : List ℕ)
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

private theorem case5NPacked_eq_map : case5NPacked = case5N.map (packLimbs 32) :=
  case5NPacked_eq_map_gen 1397 case5NPacked case5NPacked_all_ok

private theorem case5MRow_getD_bind (i : ℕ) (hi : i < 1397) :
    case5MRows.getD i [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  simpa using case5MTree_0_31_mb i (Nat.zero_le _) hi

private theorem case5_row_checks : ∀ i : ℕ, i < 1397 →
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows.getD i []) case5NPacked) = true := fun i hi => by
  simpa using case5MTree_0_31_rk i (Nat.zero_le _) hi

private theorem case5MRows_len : ∀ r ∈ case5MRows, r.length ≤ 1397 := by
  intro r hr
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 1397 := by simpa [case5MRows_length] using hi
  have hr_eq : r = case5MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case5MRow_getD_bind i hi', List.length_map, case5PivLow_length]

private theorem case5MRows_bound : ∀ r ∈ case5MRows, ∀ a ∈ r, a < 1009 := by
  intro r hr a ha
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 1397 := by simpa [case5MRows_length] using hi
  have hr_eq : r = case5MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case5MRow_getD_bind i hi'] at ha
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp ha
  unfold entryMod53
  have hlt := Int.emod_lt_of_pos (entryInt53 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (0 : ℤ) < 1009)
  have hnn := Int.emod_nonneg (entryInt53 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (1009 : ℤ) ≠ 0)
  exact (Int.toNat_lt hnn).mpr hlt

private theorem case5M_bind (i j : Fin 1397) :
    (case5MRows.getD i.val []).getD j.val 0 =
      entryMod53 1009 case5.n case5.V (case5Rows.getD i.val ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)
        (case5Low.getD (case5Cols j).val ⟨0, 0, 0⟩) := by
  rw [case5MRow_getD_bind i.val i.isLt]
  have hj : j.val < case5PivLow.length := by rw [case5PivLow_length]; exact j.isLt
  simp only [case5]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
    ← List.getD_eq_getElem case5PivLow ⟨0, 0, 0⟩ hj, case5PivLow_getD j]

theorem fiveThreeWitness_case5 {K : Type*} [Field K] [CharZero K] [DecidableEq K] :
    FiveThreeWitness K case5 :=
  fiveThreeWitness_of_row_checks_B case5_valid (R := 1397) (N := 1399) (p := 1009) (B := 32) (base := 4294967296)
    (by omega) (by norm_num) case5Cols case5Cols_inj
    case5Low case5Low_length case5Low_nodup case5Low_all_lower
    case5Rows case5Rows_length (expectedAllRows53_cover case5_valid case5Rows_eq_expected)
    case5MRows case5N case5MRows_length case5N_length case5MRows_len
    case5MRows_bound case5N_bound (by norm_num)
    case5M_bind case5NPacked case5NPacked_eq_map case5_row_checks

/-- Unconditional exclusion of slope cell `(5/3, 7/4)` for 5+3. -/
theorem fiveThree_case5_excludes {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    (F G : InfinityPoleMap K)
    (hPoles : F.poles = G.poles)
    (hE : (((F.marks (labelsFive K) \ G.marks (labelsThree K)).card +
      (G.marks (labelsThree K) \ F.marks (labelsFive K)).card : ℕ) : ℤ) ≤ 2 - (F.b : ℤ))
    (hz_fin : ∀ q ∈ F.poles,
      InSlopeCell case5.left case5.right
        ((rootMultiplicity q G.map.denom : ℚ) / (rootMultiplicity q F.map.denom : ℚ)))
    (hz_inf : InSlopeCell case5.left case5.right
      (((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ))) : False :=
  fiveThree_firstOrder_excludes case5_mem fiveThreeWitness_case5 F G hPoles hE hz_fin hz_inf

end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.fiveThreeWitness_case5
#print axioms Conjectures.Erdos.P931.fiveThree_case5_excludes
