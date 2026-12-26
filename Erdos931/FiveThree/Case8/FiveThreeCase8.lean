module
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check0
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check1
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check2
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check3
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check4
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check5
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check6
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check7
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check8
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check9
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check10
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check11
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check12
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check13
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check14
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check15
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check16
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check17
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check18
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check19
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check20
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check21
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check22
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check23
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check24
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check25
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check26
public import Erdos931.FiveThree.Case8.FiveThreeCase8Check27

@[expose] public section

/-!
# Verified Case 8 (`(11/6, 11/6)`) of Proposition 5.1 for Erdős #931 (5+3)

Assembles 28 adaptive kernel-checked mod-1009 inverse chunks
(1286×1286, `B=32`-bit limbs) with `FiveThreeGenBridge`,
`FiveThreeFirstOrder`, and `FiveThreeWeights`. Zero `sorry`, zero
`native_decide`, zero extra axioms.
-/

namespace Conjectures.Erdos.P931
open Polynomial

private def case8MTree_1_3 : List (List ℕ) := case8MRows_1 ++ case8MRows_2
private theorem case8MTree_1_3_len : case8MTree_1_3.length = 100 := by simp only [case8MTree_1_3, List.length_append, case8MRows_1_len, case8MRows_2_len]
private def case8MTree_0_3 : List (List ℕ) := case8MRows_0 ++ case8MTree_1_3
private theorem case8MTree_0_3_len : case8MTree_0_3.length = 150 := by simp only [case8MTree_0_3, List.length_append, case8MRows_0_len, case8MTree_1_3_len]
private def case8MTree_3_5 : List (List ℕ) := case8MRows_3 ++ case8MRows_4
private theorem case8MTree_3_5_len : case8MTree_3_5.length = 100 := by simp only [case8MTree_3_5, List.length_append, case8MRows_3_len, case8MRows_4_len]
private def case8MTree_5_7 : List (List ℕ) := case8MRows_5 ++ case8MRows_6
private theorem case8MTree_5_7_len : case8MTree_5_7.length = 100 := by simp only [case8MTree_5_7, List.length_append, case8MRows_5_len, case8MRows_6_len]
private def case8MTree_3_7 : List (List ℕ) := case8MTree_3_5 ++ case8MTree_5_7
private theorem case8MTree_3_7_len : case8MTree_3_7.length = 200 := by simp only [case8MTree_3_7, List.length_append, case8MTree_3_5_len, case8MTree_5_7_len]
private def case8MTree_0_7 : List (List ℕ) := case8MTree_0_3 ++ case8MTree_3_7
private theorem case8MTree_0_7_len : case8MTree_0_7.length = 350 := by simp only [case8MTree_0_7, List.length_append, case8MTree_0_3_len, case8MTree_3_7_len]
private def case8MTree_8_10 : List (List ℕ) := case8MRows_8 ++ case8MRows_9
private theorem case8MTree_8_10_len : case8MTree_8_10.length = 99 := by simp only [case8MTree_8_10, List.length_append, case8MRows_8_len, case8MRows_9_len]
private def case8MTree_7_10 : List (List ℕ) := case8MRows_7 ++ case8MTree_8_10
private theorem case8MTree_7_10_len : case8MTree_7_10.length = 133 := by simp only [case8MTree_7_10, List.length_append, case8MRows_7_len, case8MTree_8_10_len]
private def case8MTree_10_12 : List (List ℕ) := case8MRows_10 ++ case8MRows_11
private theorem case8MTree_10_12_len : case8MTree_10_12.length = 97 := by simp only [case8MTree_10_12, List.length_append, case8MRows_10_len, case8MRows_11_len]
private def case8MTree_12_14 : List (List ℕ) := case8MRows_12 ++ case8MRows_13
private theorem case8MTree_12_14_len : case8MTree_12_14.length = 96 := by simp only [case8MTree_12_14, List.length_append, case8MRows_12_len, case8MRows_13_len]
private def case8MTree_10_14 : List (List ℕ) := case8MTree_10_12 ++ case8MTree_12_14
private theorem case8MTree_10_14_len : case8MTree_10_14.length = 193 := by simp only [case8MTree_10_14, List.length_append, case8MTree_10_12_len, case8MTree_12_14_len]
private def case8MTree_7_14 : List (List ℕ) := case8MTree_7_10 ++ case8MTree_10_14
private theorem case8MTree_7_14_len : case8MTree_7_14.length = 326 := by simp only [case8MTree_7_14, List.length_append, case8MTree_7_10_len, case8MTree_10_14_len]
private def case8MTree_0_14 : List (List ℕ) := case8MTree_0_7 ++ case8MTree_7_14
private theorem case8MTree_0_14_len : case8MTree_0_14.length = 676 := by simp only [case8MTree_0_14, List.length_append, case8MTree_0_7_len, case8MTree_7_14_len]
private def case8MTree_15_17 : List (List ℕ) := case8MRows_15 ++ case8MRows_16
private theorem case8MTree_15_17_len : case8MTree_15_17.length = 100 := by simp only [case8MTree_15_17, List.length_append, case8MRows_15_len, case8MRows_16_len]
private def case8MTree_14_17 : List (List ℕ) := case8MRows_14 ++ case8MTree_15_17
private theorem case8MTree_14_17_len : case8MTree_14_17.length = 146 := by simp only [case8MTree_14_17, List.length_append, case8MRows_14_len, case8MTree_15_17_len]
private def case8MTree_17_19 : List (List ℕ) := case8MRows_17 ++ case8MRows_18
private theorem case8MTree_17_19_len : case8MTree_17_19.length = 73 := by simp only [case8MTree_17_19, List.length_append, case8MRows_17_len, case8MRows_18_len]
private def case8MTree_19_21 : List (List ℕ) := case8MRows_19 ++ case8MRows_20
private theorem case8MTree_19_21_len : case8MTree_19_21.length = 92 := by simp only [case8MTree_19_21, List.length_append, case8MRows_19_len, case8MRows_20_len]
private def case8MTree_17_21 : List (List ℕ) := case8MTree_17_19 ++ case8MTree_19_21
private theorem case8MTree_17_21_len : case8MTree_17_21.length = 165 := by simp only [case8MTree_17_21, List.length_append, case8MTree_17_19_len, case8MTree_19_21_len]
private def case8MTree_14_21 : List (List ℕ) := case8MTree_14_17 ++ case8MTree_17_21
private theorem case8MTree_14_21_len : case8MTree_14_21.length = 311 := by simp only [case8MTree_14_21, List.length_append, case8MTree_14_17_len, case8MTree_17_21_len]
private def case8MTree_22_24 : List (List ℕ) := case8MRows_22 ++ case8MRows_23
private theorem case8MTree_22_24_len : case8MTree_22_24.length = 92 := by simp only [case8MTree_22_24, List.length_append, case8MRows_22_len, case8MRows_23_len]
private def case8MTree_21_24 : List (List ℕ) := case8MRows_21 ++ case8MTree_22_24
private theorem case8MTree_21_24_len : case8MTree_21_24.length = 142 := by simp only [case8MTree_21_24, List.length_append, case8MRows_21_len, case8MTree_22_24_len]
private def case8MTree_24_26 : List (List ℕ) := case8MRows_24 ++ case8MRows_25
private theorem case8MTree_24_26_len : case8MTree_24_26.length = 95 := by simp only [case8MTree_24_26, List.length_append, case8MRows_24_len, case8MRows_25_len]
private def case8MTree_26_28 : List (List ℕ) := case8MRows_26 ++ case8MRows_27
private theorem case8MTree_26_28_len : case8MTree_26_28.length = 62 := by simp only [case8MTree_26_28, List.length_append, case8MRows_26_len, case8MRows_27_len]
private def case8MTree_24_28 : List (List ℕ) := case8MTree_24_26 ++ case8MTree_26_28
private theorem case8MTree_24_28_len : case8MTree_24_28.length = 157 := by simp only [case8MTree_24_28, List.length_append, case8MTree_24_26_len, case8MTree_26_28_len]
private def case8MTree_21_28 : List (List ℕ) := case8MTree_21_24 ++ case8MTree_24_28
private theorem case8MTree_21_28_len : case8MTree_21_28.length = 299 := by simp only [case8MTree_21_28, List.length_append, case8MTree_21_24_len, case8MTree_24_28_len]
private def case8MTree_14_28 : List (List ℕ) := case8MTree_14_21 ++ case8MTree_21_28
private theorem case8MTree_14_28_len : case8MTree_14_28.length = 610 := by simp only [case8MTree_14_28, List.length_append, case8MTree_14_21_len, case8MTree_21_28_len]
private def case8MTree_0_28 : List (List ℕ) := case8MTree_0_14 ++ case8MTree_14_28
private theorem case8MTree_0_28_len : case8MTree_0_28.length = 1286 := by simp only [case8MTree_0_28, List.length_append, case8MTree_0_14_len, case8MTree_14_28_len]

private abbrev case8MRows : List (List ℕ) := case8MTree_0_28
private theorem case8MRows_length : case8MRows.length = 1286 := case8MTree_0_28_len

private theorem case8MTree_1_3_nb (i : ℕ) (h1 : 50 ≤ i) (h2 : i < 150) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 100 then case8NBound_c1 i h1 h else case8NBound_c2 i (by omega) h2

private theorem case8MTree_1_3_mb (i : ℕ) (h1 : 50 ≤ i) (h2 : i < 150) :
    case8MTree_1_3.getD (i - 50) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_1_3
  by_cases h : i < 100
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_1_len]; omega)]; exact case8MRow_bind_c1 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_1_len]; omega), case8MRows_1_len, Nat.sub_sub]
    simpa [show 50 + (100 - 50) = 100 by omega] using case8MRow_bind_c2 i (by omega) h2

private theorem case8MTree_1_3_rk (i : ℕ) (h1 : 50 ≤ i) (h2 : i < 150) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_1_3.getD (i - 50) []) case8NPacked) = true := by
  unfold case8MTree_1_3
  by_cases h : i < 100
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_1_len]; omega)]; exact case8Row_ok_c1 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_1_len]; omega), case8MRows_1_len, Nat.sub_sub]
    simpa [show 50 + (100 - 50) = 100 by omega] using case8Row_ok_c2 i (by omega) h2

private theorem case8MTree_0_3_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 150) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 50 then case8NBound_c0 i h1 h else case8MTree_1_3_nb i (by omega) h2

private theorem case8MTree_0_3_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 150) :
    case8MTree_0_3.getD (i - 0) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_0_3
  by_cases h : i < 50
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_0_len]; omega)]; exact case8MRow_bind_c0 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_0_len]; omega), case8MRows_0_len, Nat.sub_sub]
    simpa [show 0 + (50 - 0) = 50 by omega] using case8MTree_1_3_mb i (by omega) h2

private theorem case8MTree_0_3_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 150) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_0_3.getD (i - 0) []) case8NPacked) = true := by
  unfold case8MTree_0_3
  by_cases h : i < 50
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_0_len]; omega)]; exact case8Row_ok_c0 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_0_len]; omega), case8MRows_0_len, Nat.sub_sub]
    simpa [show 0 + (50 - 0) = 50 by omega] using case8MTree_1_3_rk i (by omega) h2

private theorem case8MTree_3_5_nb (i : ℕ) (h1 : 150 ≤ i) (h2 : i < 250) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 200 then case8NBound_c3 i h1 h else case8NBound_c4 i (by omega) h2

private theorem case8MTree_3_5_mb (i : ℕ) (h1 : 150 ≤ i) (h2 : i < 250) :
    case8MTree_3_5.getD (i - 150) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_3_5
  by_cases h : i < 200
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_3_len]; omega)]; exact case8MRow_bind_c3 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_3_len]; omega), case8MRows_3_len, Nat.sub_sub]
    simpa [show 150 + (200 - 150) = 200 by omega] using case8MRow_bind_c4 i (by omega) h2

private theorem case8MTree_3_5_rk (i : ℕ) (h1 : 150 ≤ i) (h2 : i < 250) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_3_5.getD (i - 150) []) case8NPacked) = true := by
  unfold case8MTree_3_5
  by_cases h : i < 200
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_3_len]; omega)]; exact case8Row_ok_c3 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_3_len]; omega), case8MRows_3_len, Nat.sub_sub]
    simpa [show 150 + (200 - 150) = 200 by omega] using case8Row_ok_c4 i (by omega) h2

private theorem case8MTree_5_7_nb (i : ℕ) (h1 : 250 ≤ i) (h2 : i < 350) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 300 then case8NBound_c5 i h1 h else case8NBound_c6 i (by omega) h2

private theorem case8MTree_5_7_mb (i : ℕ) (h1 : 250 ≤ i) (h2 : i < 350) :
    case8MTree_5_7.getD (i - 250) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_5_7
  by_cases h : i < 300
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_5_len]; omega)]; exact case8MRow_bind_c5 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_5_len]; omega), case8MRows_5_len, Nat.sub_sub]
    simpa [show 250 + (300 - 250) = 300 by omega] using case8MRow_bind_c6 i (by omega) h2

private theorem case8MTree_5_7_rk (i : ℕ) (h1 : 250 ≤ i) (h2 : i < 350) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_5_7.getD (i - 250) []) case8NPacked) = true := by
  unfold case8MTree_5_7
  by_cases h : i < 300
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_5_len]; omega)]; exact case8Row_ok_c5 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_5_len]; omega), case8MRows_5_len, Nat.sub_sub]
    simpa [show 250 + (300 - 250) = 300 by omega] using case8Row_ok_c6 i (by omega) h2

private theorem case8MTree_3_7_nb (i : ℕ) (h1 : 150 ≤ i) (h2 : i < 350) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 250 then case8MTree_3_5_nb i h1 h else case8MTree_5_7_nb i (by omega) h2

private theorem case8MTree_3_7_mb (i : ℕ) (h1 : 150 ≤ i) (h2 : i < 350) :
    case8MTree_3_7.getD (i - 150) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_3_7
  by_cases h : i < 250
  · rw [getD_append_left_eq _ _ _ (by rw [case8MTree_3_5_len]; omega)]; exact case8MTree_3_5_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MTree_3_5_len]; omega), case8MTree_3_5_len, Nat.sub_sub]
    simpa [show 150 + (250 - 150) = 250 by omega] using case8MTree_5_7_mb i (by omega) h2

private theorem case8MTree_3_7_rk (i : ℕ) (h1 : 150 ≤ i) (h2 : i < 350) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_3_7.getD (i - 150) []) case8NPacked) = true := by
  unfold case8MTree_3_7
  by_cases h : i < 250
  · rw [getD_append_left_eq _ _ _ (by rw [case8MTree_3_5_len]; omega)]; exact case8MTree_3_5_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MTree_3_5_len]; omega), case8MTree_3_5_len, Nat.sub_sub]
    simpa [show 150 + (250 - 150) = 250 by omega] using case8MTree_5_7_rk i (by omega) h2

private theorem case8MTree_0_7_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 350) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 150 then case8MTree_0_3_nb i h1 h else case8MTree_3_7_nb i (by omega) h2

private theorem case8MTree_0_7_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 350) :
    case8MTree_0_7.getD (i - 0) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_0_7
  by_cases h : i < 150
  · rw [getD_append_left_eq _ _ _ (by rw [case8MTree_0_3_len]; omega)]; exact case8MTree_0_3_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MTree_0_3_len]; omega), case8MTree_0_3_len, Nat.sub_sub]
    simpa [show 0 + (150 - 0) = 150 by omega] using case8MTree_3_7_mb i (by omega) h2

private theorem case8MTree_0_7_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 350) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_0_7.getD (i - 0) []) case8NPacked) = true := by
  unfold case8MTree_0_7
  by_cases h : i < 150
  · rw [getD_append_left_eq _ _ _ (by rw [case8MTree_0_3_len]; omega)]; exact case8MTree_0_3_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MTree_0_3_len]; omega), case8MTree_0_3_len, Nat.sub_sub]
    simpa [show 0 + (150 - 0) = 150 by omega] using case8MTree_3_7_rk i (by omega) h2

private theorem case8MTree_8_10_nb (i : ℕ) (h1 : 384 ≤ i) (h2 : i < 483) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 434 then case8NBound_c8 i h1 h else case8NBound_c9 i (by omega) h2

private theorem case8MTree_8_10_mb (i : ℕ) (h1 : 384 ≤ i) (h2 : i < 483) :
    case8MTree_8_10.getD (i - 384) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_8_10
  by_cases h : i < 434
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_8_len]; omega)]; exact case8MRow_bind_c8 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_8_len]; omega), case8MRows_8_len, Nat.sub_sub]
    simpa [show 384 + (434 - 384) = 434 by omega] using case8MRow_bind_c9 i (by omega) h2

private theorem case8MTree_8_10_rk (i : ℕ) (h1 : 384 ≤ i) (h2 : i < 483) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_8_10.getD (i - 384) []) case8NPacked) = true := by
  unfold case8MTree_8_10
  by_cases h : i < 434
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_8_len]; omega)]; exact case8Row_ok_c8 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_8_len]; omega), case8MRows_8_len, Nat.sub_sub]
    simpa [show 384 + (434 - 384) = 434 by omega] using case8Row_ok_c9 i (by omega) h2

private theorem case8MTree_7_10_nb (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 483) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 384 then case8NBound_c7 i h1 h else case8MTree_8_10_nb i (by omega) h2

private theorem case8MTree_7_10_mb (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 483) :
    case8MTree_7_10.getD (i - 350) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_7_10
  by_cases h : i < 384
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_7_len]; omega)]; exact case8MRow_bind_c7 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_7_len]; omega), case8MRows_7_len, Nat.sub_sub]
    simpa [show 350 + (384 - 350) = 384 by omega] using case8MTree_8_10_mb i (by omega) h2

private theorem case8MTree_7_10_rk (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 483) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_7_10.getD (i - 350) []) case8NPacked) = true := by
  unfold case8MTree_7_10
  by_cases h : i < 384
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_7_len]; omega)]; exact case8Row_ok_c7 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_7_len]; omega), case8MRows_7_len, Nat.sub_sub]
    simpa [show 350 + (384 - 350) = 384 by omega] using case8MTree_8_10_rk i (by omega) h2

private theorem case8MTree_10_12_nb (i : ℕ) (h1 : 483 ≤ i) (h2 : i < 580) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 533 then case8NBound_c10 i h1 h else case8NBound_c11 i (by omega) h2

private theorem case8MTree_10_12_mb (i : ℕ) (h1 : 483 ≤ i) (h2 : i < 580) :
    case8MTree_10_12.getD (i - 483) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_10_12
  by_cases h : i < 533
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_10_len]; omega)]; exact case8MRow_bind_c10 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_10_len]; omega), case8MRows_10_len, Nat.sub_sub]
    simpa [show 483 + (533 - 483) = 533 by omega] using case8MRow_bind_c11 i (by omega) h2

private theorem case8MTree_10_12_rk (i : ℕ) (h1 : 483 ≤ i) (h2 : i < 580) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_10_12.getD (i - 483) []) case8NPacked) = true := by
  unfold case8MTree_10_12
  by_cases h : i < 533
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_10_len]; omega)]; exact case8Row_ok_c10 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_10_len]; omega), case8MRows_10_len, Nat.sub_sub]
    simpa [show 483 + (533 - 483) = 533 by omega] using case8Row_ok_c11 i (by omega) h2

private theorem case8MTree_12_14_nb (i : ℕ) (h1 : 580 ≤ i) (h2 : i < 676) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 628 then case8NBound_c12 i h1 h else case8NBound_c13 i (by omega) h2

private theorem case8MTree_12_14_mb (i : ℕ) (h1 : 580 ≤ i) (h2 : i < 676) :
    case8MTree_12_14.getD (i - 580) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_12_14
  by_cases h : i < 628
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_12_len]; omega)]; exact case8MRow_bind_c12 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_12_len]; omega), case8MRows_12_len, Nat.sub_sub]
    simpa [show 580 + (628 - 580) = 628 by omega] using case8MRow_bind_c13 i (by omega) h2

private theorem case8MTree_12_14_rk (i : ℕ) (h1 : 580 ≤ i) (h2 : i < 676) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_12_14.getD (i - 580) []) case8NPacked) = true := by
  unfold case8MTree_12_14
  by_cases h : i < 628
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_12_len]; omega)]; exact case8Row_ok_c12 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_12_len]; omega), case8MRows_12_len, Nat.sub_sub]
    simpa [show 580 + (628 - 580) = 628 by omega] using case8Row_ok_c13 i (by omega) h2

private theorem case8MTree_10_14_nb (i : ℕ) (h1 : 483 ≤ i) (h2 : i < 676) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 580 then case8MTree_10_12_nb i h1 h else case8MTree_12_14_nb i (by omega) h2

private theorem case8MTree_10_14_mb (i : ℕ) (h1 : 483 ≤ i) (h2 : i < 676) :
    case8MTree_10_14.getD (i - 483) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_10_14
  by_cases h : i < 580
  · rw [getD_append_left_eq _ _ _ (by rw [case8MTree_10_12_len]; omega)]; exact case8MTree_10_12_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MTree_10_12_len]; omega), case8MTree_10_12_len, Nat.sub_sub]
    simpa [show 483 + (580 - 483) = 580 by omega] using case8MTree_12_14_mb i (by omega) h2

private theorem case8MTree_10_14_rk (i : ℕ) (h1 : 483 ≤ i) (h2 : i < 676) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_10_14.getD (i - 483) []) case8NPacked) = true := by
  unfold case8MTree_10_14
  by_cases h : i < 580
  · rw [getD_append_left_eq _ _ _ (by rw [case8MTree_10_12_len]; omega)]; exact case8MTree_10_12_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MTree_10_12_len]; omega), case8MTree_10_12_len, Nat.sub_sub]
    simpa [show 483 + (580 - 483) = 580 by omega] using case8MTree_12_14_rk i (by omega) h2

private theorem case8MTree_7_14_nb (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 676) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 483 then case8MTree_7_10_nb i h1 h else case8MTree_10_14_nb i (by omega) h2

private theorem case8MTree_7_14_mb (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 676) :
    case8MTree_7_14.getD (i - 350) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_7_14
  by_cases h : i < 483
  · rw [getD_append_left_eq _ _ _ (by rw [case8MTree_7_10_len]; omega)]; exact case8MTree_7_10_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MTree_7_10_len]; omega), case8MTree_7_10_len, Nat.sub_sub]
    simpa [show 350 + (483 - 350) = 483 by omega] using case8MTree_10_14_mb i (by omega) h2

private theorem case8MTree_7_14_rk (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 676) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_7_14.getD (i - 350) []) case8NPacked) = true := by
  unfold case8MTree_7_14
  by_cases h : i < 483
  · rw [getD_append_left_eq _ _ _ (by rw [case8MTree_7_10_len]; omega)]; exact case8MTree_7_10_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MTree_7_10_len]; omega), case8MTree_7_10_len, Nat.sub_sub]
    simpa [show 350 + (483 - 350) = 483 by omega] using case8MTree_10_14_rk i (by omega) h2

private theorem case8MTree_0_14_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 676) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 350 then case8MTree_0_7_nb i h1 h else case8MTree_7_14_nb i (by omega) h2

private theorem case8MTree_0_14_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 676) :
    case8MTree_0_14.getD (i - 0) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_0_14
  by_cases h : i < 350
  · rw [getD_append_left_eq _ _ _ (by rw [case8MTree_0_7_len]; omega)]; exact case8MTree_0_7_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MTree_0_7_len]; omega), case8MTree_0_7_len, Nat.sub_sub]
    simpa [show 0 + (350 - 0) = 350 by omega] using case8MTree_7_14_mb i (by omega) h2

private theorem case8MTree_0_14_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 676) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_0_14.getD (i - 0) []) case8NPacked) = true := by
  unfold case8MTree_0_14
  by_cases h : i < 350
  · rw [getD_append_left_eq _ _ _ (by rw [case8MTree_0_7_len]; omega)]; exact case8MTree_0_7_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MTree_0_7_len]; omega), case8MTree_0_7_len, Nat.sub_sub]
    simpa [show 0 + (350 - 0) = 350 by omega] using case8MTree_7_14_rk i (by omega) h2

private theorem case8MTree_15_17_nb (i : ℕ) (h1 : 722 ≤ i) (h2 : i < 822) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 772 then case8NBound_c15 i h1 h else case8NBound_c16 i (by omega) h2

private theorem case8MTree_15_17_mb (i : ℕ) (h1 : 722 ≤ i) (h2 : i < 822) :
    case8MTree_15_17.getD (i - 722) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_15_17
  by_cases h : i < 772
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_15_len]; omega)]; exact case8MRow_bind_c15 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_15_len]; omega), case8MRows_15_len, Nat.sub_sub]
    simpa [show 722 + (772 - 722) = 772 by omega] using case8MRow_bind_c16 i (by omega) h2

private theorem case8MTree_15_17_rk (i : ℕ) (h1 : 722 ≤ i) (h2 : i < 822) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_15_17.getD (i - 722) []) case8NPacked) = true := by
  unfold case8MTree_15_17
  by_cases h : i < 772
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_15_len]; omega)]; exact case8Row_ok_c15 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_15_len]; omega), case8MRows_15_len, Nat.sub_sub]
    simpa [show 722 + (772 - 722) = 772 by omega] using case8Row_ok_c16 i (by omega) h2

private theorem case8MTree_14_17_nb (i : ℕ) (h1 : 676 ≤ i) (h2 : i < 822) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 722 then case8NBound_c14 i h1 h else case8MTree_15_17_nb i (by omega) h2

private theorem case8MTree_14_17_mb (i : ℕ) (h1 : 676 ≤ i) (h2 : i < 822) :
    case8MTree_14_17.getD (i - 676) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_14_17
  by_cases h : i < 722
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_14_len]; omega)]; exact case8MRow_bind_c14 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_14_len]; omega), case8MRows_14_len, Nat.sub_sub]
    simpa [show 676 + (722 - 676) = 722 by omega] using case8MTree_15_17_mb i (by omega) h2

private theorem case8MTree_14_17_rk (i : ℕ) (h1 : 676 ≤ i) (h2 : i < 822) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_14_17.getD (i - 676) []) case8NPacked) = true := by
  unfold case8MTree_14_17
  by_cases h : i < 722
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_14_len]; omega)]; exact case8Row_ok_c14 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_14_len]; omega), case8MRows_14_len, Nat.sub_sub]
    simpa [show 676 + (722 - 676) = 722 by omega] using case8MTree_15_17_rk i (by omega) h2

private theorem case8MTree_17_19_nb (i : ℕ) (h1 : 822 ≤ i) (h2 : i < 895) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 863 then case8NBound_c17 i h1 h else case8NBound_c18 i (by omega) h2

private theorem case8MTree_17_19_mb (i : ℕ) (h1 : 822 ≤ i) (h2 : i < 895) :
    case8MTree_17_19.getD (i - 822) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_17_19
  by_cases h : i < 863
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_17_len]; omega)]; exact case8MRow_bind_c17 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_17_len]; omega), case8MRows_17_len, Nat.sub_sub]
    simpa [show 822 + (863 - 822) = 863 by omega] using case8MRow_bind_c18 i (by omega) h2

private theorem case8MTree_17_19_rk (i : ℕ) (h1 : 822 ≤ i) (h2 : i < 895) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_17_19.getD (i - 822) []) case8NPacked) = true := by
  unfold case8MTree_17_19
  by_cases h : i < 863
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_17_len]; omega)]; exact case8Row_ok_c17 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_17_len]; omega), case8MRows_17_len, Nat.sub_sub]
    simpa [show 822 + (863 - 822) = 863 by omega] using case8Row_ok_c18 i (by omega) h2

private theorem case8MTree_19_21_nb (i : ℕ) (h1 : 895 ≤ i) (h2 : i < 987) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 945 then case8NBound_c19 i h1 h else case8NBound_c20 i (by omega) h2

private theorem case8MTree_19_21_mb (i : ℕ) (h1 : 895 ≤ i) (h2 : i < 987) :
    case8MTree_19_21.getD (i - 895) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_19_21
  by_cases h : i < 945
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_19_len]; omega)]; exact case8MRow_bind_c19 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_19_len]; omega), case8MRows_19_len, Nat.sub_sub]
    simpa [show 895 + (945 - 895) = 945 by omega] using case8MRow_bind_c20 i (by omega) h2

private theorem case8MTree_19_21_rk (i : ℕ) (h1 : 895 ≤ i) (h2 : i < 987) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_19_21.getD (i - 895) []) case8NPacked) = true := by
  unfold case8MTree_19_21
  by_cases h : i < 945
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_19_len]; omega)]; exact case8Row_ok_c19 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_19_len]; omega), case8MRows_19_len, Nat.sub_sub]
    simpa [show 895 + (945 - 895) = 945 by omega] using case8Row_ok_c20 i (by omega) h2

private theorem case8MTree_17_21_nb (i : ℕ) (h1 : 822 ≤ i) (h2 : i < 987) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 895 then case8MTree_17_19_nb i h1 h else case8MTree_19_21_nb i (by omega) h2

private theorem case8MTree_17_21_mb (i : ℕ) (h1 : 822 ≤ i) (h2 : i < 987) :
    case8MTree_17_21.getD (i - 822) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_17_21
  by_cases h : i < 895
  · rw [getD_append_left_eq _ _ _ (by rw [case8MTree_17_19_len]; omega)]; exact case8MTree_17_19_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MTree_17_19_len]; omega), case8MTree_17_19_len, Nat.sub_sub]
    simpa [show 822 + (895 - 822) = 895 by omega] using case8MTree_19_21_mb i (by omega) h2

private theorem case8MTree_17_21_rk (i : ℕ) (h1 : 822 ≤ i) (h2 : i < 987) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_17_21.getD (i - 822) []) case8NPacked) = true := by
  unfold case8MTree_17_21
  by_cases h : i < 895
  · rw [getD_append_left_eq _ _ _ (by rw [case8MTree_17_19_len]; omega)]; exact case8MTree_17_19_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MTree_17_19_len]; omega), case8MTree_17_19_len, Nat.sub_sub]
    simpa [show 822 + (895 - 822) = 895 by omega] using case8MTree_19_21_rk i (by omega) h2

private theorem case8MTree_14_21_nb (i : ℕ) (h1 : 676 ≤ i) (h2 : i < 987) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 822 then case8MTree_14_17_nb i h1 h else case8MTree_17_21_nb i (by omega) h2

private theorem case8MTree_14_21_mb (i : ℕ) (h1 : 676 ≤ i) (h2 : i < 987) :
    case8MTree_14_21.getD (i - 676) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_14_21
  by_cases h : i < 822
  · rw [getD_append_left_eq _ _ _ (by rw [case8MTree_14_17_len]; omega)]; exact case8MTree_14_17_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MTree_14_17_len]; omega), case8MTree_14_17_len, Nat.sub_sub]
    simpa [show 676 + (822 - 676) = 822 by omega] using case8MTree_17_21_mb i (by omega) h2

private theorem case8MTree_14_21_rk (i : ℕ) (h1 : 676 ≤ i) (h2 : i < 987) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_14_21.getD (i - 676) []) case8NPacked) = true := by
  unfold case8MTree_14_21
  by_cases h : i < 822
  · rw [getD_append_left_eq _ _ _ (by rw [case8MTree_14_17_len]; omega)]; exact case8MTree_14_17_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MTree_14_17_len]; omega), case8MTree_14_17_len, Nat.sub_sub]
    simpa [show 676 + (822 - 676) = 822 by omega] using case8MTree_17_21_rk i (by omega) h2

private theorem case8MTree_22_24_nb (i : ℕ) (h1 : 1037 ≤ i) (h2 : i < 1129) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 1081 then case8NBound_c22 i h1 h else case8NBound_c23 i (by omega) h2

private theorem case8MTree_22_24_mb (i : ℕ) (h1 : 1037 ≤ i) (h2 : i < 1129) :
    case8MTree_22_24.getD (i - 1037) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_22_24
  by_cases h : i < 1081
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_22_len]; omega)]; exact case8MRow_bind_c22 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_22_len]; omega), case8MRows_22_len, Nat.sub_sub]
    simpa [show 1037 + (1081 - 1037) = 1081 by omega] using case8MRow_bind_c23 i (by omega) h2

private theorem case8MTree_22_24_rk (i : ℕ) (h1 : 1037 ≤ i) (h2 : i < 1129) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_22_24.getD (i - 1037) []) case8NPacked) = true := by
  unfold case8MTree_22_24
  by_cases h : i < 1081
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_22_len]; omega)]; exact case8Row_ok_c22 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_22_len]; omega), case8MRows_22_len, Nat.sub_sub]
    simpa [show 1037 + (1081 - 1037) = 1081 by omega] using case8Row_ok_c23 i (by omega) h2

private theorem case8MTree_21_24_nb (i : ℕ) (h1 : 987 ≤ i) (h2 : i < 1129) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 1037 then case8NBound_c21 i h1 h else case8MTree_22_24_nb i (by omega) h2

private theorem case8MTree_21_24_mb (i : ℕ) (h1 : 987 ≤ i) (h2 : i < 1129) :
    case8MTree_21_24.getD (i - 987) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_21_24
  by_cases h : i < 1037
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_21_len]; omega)]; exact case8MRow_bind_c21 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_21_len]; omega), case8MRows_21_len, Nat.sub_sub]
    simpa [show 987 + (1037 - 987) = 1037 by omega] using case8MTree_22_24_mb i (by omega) h2

private theorem case8MTree_21_24_rk (i : ℕ) (h1 : 987 ≤ i) (h2 : i < 1129) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_21_24.getD (i - 987) []) case8NPacked) = true := by
  unfold case8MTree_21_24
  by_cases h : i < 1037
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_21_len]; omega)]; exact case8Row_ok_c21 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_21_len]; omega), case8MRows_21_len, Nat.sub_sub]
    simpa [show 987 + (1037 - 987) = 1037 by omega] using case8MTree_22_24_rk i (by omega) h2

private theorem case8MTree_24_26_nb (i : ℕ) (h1 : 1129 ≤ i) (h2 : i < 1224) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 1178 then case8NBound_c24 i h1 h else case8NBound_c25 i (by omega) h2

private theorem case8MTree_24_26_mb (i : ℕ) (h1 : 1129 ≤ i) (h2 : i < 1224) :
    case8MTree_24_26.getD (i - 1129) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_24_26
  by_cases h : i < 1178
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_24_len]; omega)]; exact case8MRow_bind_c24 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_24_len]; omega), case8MRows_24_len, Nat.sub_sub]
    simpa [show 1129 + (1178 - 1129) = 1178 by omega] using case8MRow_bind_c25 i (by omega) h2

private theorem case8MTree_24_26_rk (i : ℕ) (h1 : 1129 ≤ i) (h2 : i < 1224) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_24_26.getD (i - 1129) []) case8NPacked) = true := by
  unfold case8MTree_24_26
  by_cases h : i < 1178
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_24_len]; omega)]; exact case8Row_ok_c24 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_24_len]; omega), case8MRows_24_len, Nat.sub_sub]
    simpa [show 1129 + (1178 - 1129) = 1178 by omega] using case8Row_ok_c25 i (by omega) h2

private theorem case8MTree_26_28_nb (i : ℕ) (h1 : 1224 ≤ i) (h2 : i < 1286) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 1274 then case8NBound_c26 i h1 h else case8NBound_c27 i (by omega) h2

private theorem case8MTree_26_28_mb (i : ℕ) (h1 : 1224 ≤ i) (h2 : i < 1286) :
    case8MTree_26_28.getD (i - 1224) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_26_28
  by_cases h : i < 1274
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_26_len]; omega)]; exact case8MRow_bind_c26 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_26_len]; omega), case8MRows_26_len, Nat.sub_sub]
    simpa [show 1224 + (1274 - 1224) = 1274 by omega] using case8MRow_bind_c27 i (by omega) h2

private theorem case8MTree_26_28_rk (i : ℕ) (h1 : 1224 ≤ i) (h2 : i < 1286) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_26_28.getD (i - 1224) []) case8NPacked) = true := by
  unfold case8MTree_26_28
  by_cases h : i < 1274
  · rw [getD_append_left_eq _ _ _ (by rw [case8MRows_26_len]; omega)]; exact case8Row_ok_c26 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MRows_26_len]; omega), case8MRows_26_len, Nat.sub_sub]
    simpa [show 1224 + (1274 - 1224) = 1274 by omega] using case8Row_ok_c27 i (by omega) h2

private theorem case8MTree_24_28_nb (i : ℕ) (h1 : 1129 ≤ i) (h2 : i < 1286) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 1224 then case8MTree_24_26_nb i h1 h else case8MTree_26_28_nb i (by omega) h2

private theorem case8MTree_24_28_mb (i : ℕ) (h1 : 1129 ≤ i) (h2 : i < 1286) :
    case8MTree_24_28.getD (i - 1129) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_24_28
  by_cases h : i < 1224
  · rw [getD_append_left_eq _ _ _ (by rw [case8MTree_24_26_len]; omega)]; exact case8MTree_24_26_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MTree_24_26_len]; omega), case8MTree_24_26_len, Nat.sub_sub]
    simpa [show 1129 + (1224 - 1129) = 1224 by omega] using case8MTree_26_28_mb i (by omega) h2

private theorem case8MTree_24_28_rk (i : ℕ) (h1 : 1129 ≤ i) (h2 : i < 1286) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_24_28.getD (i - 1129) []) case8NPacked) = true := by
  unfold case8MTree_24_28
  by_cases h : i < 1224
  · rw [getD_append_left_eq _ _ _ (by rw [case8MTree_24_26_len]; omega)]; exact case8MTree_24_26_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MTree_24_26_len]; omega), case8MTree_24_26_len, Nat.sub_sub]
    simpa [show 1129 + (1224 - 1129) = 1224 by omega] using case8MTree_26_28_rk i (by omega) h2

private theorem case8MTree_21_28_nb (i : ℕ) (h1 : 987 ≤ i) (h2 : i < 1286) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 1129 then case8MTree_21_24_nb i h1 h else case8MTree_24_28_nb i (by omega) h2

private theorem case8MTree_21_28_mb (i : ℕ) (h1 : 987 ≤ i) (h2 : i < 1286) :
    case8MTree_21_28.getD (i - 987) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_21_28
  by_cases h : i < 1129
  · rw [getD_append_left_eq _ _ _ (by rw [case8MTree_21_24_len]; omega)]; exact case8MTree_21_24_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MTree_21_24_len]; omega), case8MTree_21_24_len, Nat.sub_sub]
    simpa [show 987 + (1129 - 987) = 1129 by omega] using case8MTree_24_28_mb i (by omega) h2

private theorem case8MTree_21_28_rk (i : ℕ) (h1 : 987 ≤ i) (h2 : i < 1286) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_21_28.getD (i - 987) []) case8NPacked) = true := by
  unfold case8MTree_21_28
  by_cases h : i < 1129
  · rw [getD_append_left_eq _ _ _ (by rw [case8MTree_21_24_len]; omega)]; exact case8MTree_21_24_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MTree_21_24_len]; omega), case8MTree_21_24_len, Nat.sub_sub]
    simpa [show 987 + (1129 - 987) = 1129 by omega] using case8MTree_24_28_rk i (by omega) h2

private theorem case8MTree_14_28_nb (i : ℕ) (h1 : 676 ≤ i) (h2 : i < 1286) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 987 then case8MTree_14_21_nb i h1 h else case8MTree_21_28_nb i (by omega) h2

private theorem case8MTree_14_28_mb (i : ℕ) (h1 : 676 ≤ i) (h2 : i < 1286) :
    case8MTree_14_28.getD (i - 676) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_14_28
  by_cases h : i < 987
  · rw [getD_append_left_eq _ _ _ (by rw [case8MTree_14_21_len]; omega)]; exact case8MTree_14_21_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MTree_14_21_len]; omega), case8MTree_14_21_len, Nat.sub_sub]
    simpa [show 676 + (987 - 676) = 987 by omega] using case8MTree_21_28_mb i (by omega) h2

private theorem case8MTree_14_28_rk (i : ℕ) (h1 : 676 ≤ i) (h2 : i < 1286) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_14_28.getD (i - 676) []) case8NPacked) = true := by
  unfold case8MTree_14_28
  by_cases h : i < 987
  · rw [getD_append_left_eq _ _ _ (by rw [case8MTree_14_21_len]; omega)]; exact case8MTree_14_21_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MTree_14_21_len]; omega), case8MTree_14_21_len, Nat.sub_sub]
    simpa [show 676 + (987 - 676) = 987 by omega] using case8MTree_21_28_rk i (by omega) h2

private theorem case8MTree_0_28_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1286) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true :=
  if h : i < 676 then case8MTree_0_14_nb i h1 h else case8MTree_14_28_nb i (by omega) h2

private theorem case8MTree_0_28_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1286) :
    case8MTree_0_28.getD (i - 0) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case8MTree_0_28
  by_cases h : i < 676
  · rw [getD_append_left_eq _ _ _ (by rw [case8MTree_0_14_len]; omega)]; exact case8MTree_0_14_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MTree_0_14_len]; omega), case8MTree_0_14_len, Nat.sub_sub]
    simpa [show 0 + (676 - 0) = 676 by omega] using case8MTree_14_28_mb i (by omega) h2

private theorem case8MTree_0_28_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1286) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MTree_0_28.getD (i - 0) []) case8NPacked) = true := by
  unfold case8MTree_0_28
  by_cases h : i < 676
  · rw [getD_append_left_eq _ _ _ (by rw [case8MTree_0_14_len]; omega)]; exact case8MTree_0_14_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case8MTree_0_14_len]; omega), case8MTree_0_14_len, Nat.sub_sub]
    simpa [show 0 + (676 - 0) = 676 by omega] using case8MTree_14_28_rk i (by omega) h2

private theorem case8NPacked_all_ok : ∀ x ∈ case8NPacked, checkLimbBoundB 32 4294967296 1009 1286 x = true := by
  intro x hx
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
  have hi' : i < 1286 := by simpa [case8NPacked_length] using hi
  have hx_eq : x = case8NPacked.getD i 0 := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hx_eq]; exact case8MTree_0_28_nb i (Nat.zero_le _) hi'

private theorem case8N_bound : ∀ r ∈ case8N, ∀ b ∈ r, b < 1009 := by
  intro r hr b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
  exact (checkLimbBoundB_sound 32 4294967296 1009 (by norm_num) (by omega) (by omega) 1286 x (case8NPacked_all_ok x hx)).1 j

private theorem case8NPacked_eq_map_gen (w : ℕ) (l : List ℕ)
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

private theorem case8NPacked_eq_map : case8NPacked = case8N.map (packLimbs 32) :=
  case8NPacked_eq_map_gen 1286 case8NPacked case8NPacked_all_ok

private theorem case8MRow_getD_bind (i : ℕ) (hi : i < 1286) :
    case8MRows.getD i [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  simpa using case8MTree_0_28_mb i (Nat.zero_le _) hi

private theorem case8_row_checks : ∀ i : ℕ, i < 1286 →
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MRows.getD i []) case8NPacked) = true := fun i hi => by
  simpa using case8MTree_0_28_rk i (Nat.zero_le _) hi

private theorem case8MRows_len : ∀ r ∈ case8MRows, r.length ≤ 1286 := by
  intro r hr
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 1286 := by simpa [case8MRows_length] using hi
  have hr_eq : r = case8MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case8MRow_getD_bind i hi', List.length_map, case8PivLow_length]

private theorem case8MRows_bound : ∀ r ∈ case8MRows, ∀ a ∈ r, a < 1009 := by
  intro r hr a ha
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 1286 := by simpa [case8MRows_length] using hi
  have hr_eq : r = case8MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case8MRow_getD_bind i hi'] at ha
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp ha
  unfold entryMod53
  have hlt := Int.emod_lt_of_pos (entryInt53 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (0 : ℤ) < 1009)
  have hnn := Int.emod_nonneg (entryInt53 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (1009 : ℤ) ≠ 0)
  exact (Int.toNat_lt hnn).mpr hlt

private theorem case8M_bind (i j : Fin 1286) :
    (case8MRows.getD i.val []).getD j.val 0 =
      entryMod53 1009 case8.n case8.V (case8Rows.getD i.val ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)
        (case8Low.getD (case8Cols j).val ⟨0, 0, 0⟩) := by
  rw [case8MRow_getD_bind i.val i.isLt]
  have hj : j.val < case8PivLow.length := by rw [case8PivLow_length]; exact j.isLt
  simp only [case8]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
    ← List.getD_eq_getElem case8PivLow ⟨0, 0, 0⟩ hj, case8PivLow_getD j]

theorem fiveThreeWitness_case8 {K : Type*} [Field K] [CharZero K] [DecidableEq K] :
    FiveThreeWitness K case8 :=
  fiveThreeWitness_of_row_checks_B case8_valid (R := 1286) (N := 1287) (p := 1009) (B := 32) (base := 4294967296)
    (by omega) (by norm_num) case8Cols case8Cols_inj
    case8Low case8Low_length case8Low_nodup case8Low_all_lower
    case8Rows case8Rows_length (expectedAllRows53_cover case8_valid case8Rows_eq_expected)
    case8MRows case8N case8MRows_length case8N_length case8MRows_len
    case8MRows_bound case8N_bound (by norm_num)
    case8M_bind case8NPacked case8NPacked_eq_map case8_row_checks

/-- Unconditional exclusion of slope cell `(11/6, 11/6)` for 5+3. -/
theorem fiveThree_case8_excludes {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    (F G : InfinityPoleMap K)
    (hPoles : F.poles = G.poles)
    (hE : (((F.marks (labelsFive K) \ G.marks (labelsThree K)).card +
      (G.marks (labelsThree K) \ F.marks (labelsFive K)).card : ℕ) : ℤ) ≤ 2 - (F.b : ℤ))
    (hz_fin : ∀ q ∈ F.poles,
      InSlopeCell case8.left case8.right
        ((rootMultiplicity q G.map.denom : ℚ) / (rootMultiplicity q F.map.denom : ℚ)))
    (hz_inf : InSlopeCell case8.left case8.right
      (((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ))) : False :=
  fiveThree_firstOrder_excludes case8_mem fiveThreeWitness_case8 F G hPoles hE hz_fin hz_inf

end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.fiveThreeWitness_case8
#print axioms Conjectures.Erdos.P931.fiveThree_case8_excludes
