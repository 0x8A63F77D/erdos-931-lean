module
public import Erdos931.FiveThree.Case2.FiveThreeCase2Dispatch0
public import Erdos931.FiveThree.Case2.FiveThreeCase2Dispatch1

@[expose] public section

/-!
# Verified Case 2 (`(3/2, 3/2)`) of Proposition 5.1 for Erdős #931 (5+3)

Assembles 18 adaptive kernel-checked mod-1009 inverse chunks
(1050×1050, `B=32`-bit limbs) with `FiveThreeGenBridge`,
`FiveThreeFirstOrder`, and `FiveThreeWeights`. Zero `sorry`, zero
`native_decide`, zero extra axioms.
-/

namespace Conjectures.Erdos.P931
open Polynomial

open FiveThreeCase2Dispatch

private def case2MTree_0_2 : List (List ℕ) := case2MRows_0 ++ case2MRows_1
private theorem case2MTree_0_2_len : case2MTree_0_2.length = 120 := by simp only [case2MTree_0_2, List.length_append, case2MRows_0_len, case2MRows_1_len]
private def case2MTree_2_4 : List (List ℕ) := case2MRows_2 ++ case2MRows_3
private theorem case2MTree_2_4_len : case2MTree_2_4.length = 120 := by simp only [case2MTree_2_4, List.length_append, case2MRows_2_len, case2MRows_3_len]
private def case2MTree_0_4 : List (List ℕ) := case2MTree_0_2 ++ case2MTree_2_4
private theorem case2MTree_0_4_len : case2MTree_0_4.length = 240 := by simp only [case2MTree_0_4, List.length_append, case2MTree_0_2_len, case2MTree_2_4_len]
private def case2MTree_4_6 : List (List ℕ) := case2MRows_4 ++ case2MRows_5
private theorem case2MTree_4_6_len : case2MTree_4_6.length = 110 := by simp only [case2MTree_4_6, List.length_append, case2MRows_4_len, case2MRows_5_len]
private def case2MTree_7_9 : List (List ℕ) := case2MRows_7 ++ case2MRows_8
private theorem case2MTree_7_9_len : case2MTree_7_9.length = 120 := by simp only [case2MTree_7_9, List.length_append, case2MRows_7_len, case2MRows_8_len]
private def case2MTree_6_9 : List (List ℕ) := case2MRows_6 ++ case2MTree_7_9
private theorem case2MTree_6_9_len : case2MTree_6_9.length = 170 := by simp only [case2MTree_6_9, List.length_append, case2MRows_6_len, case2MTree_7_9_len]
private def case2MTree_4_9 : List (List ℕ) := case2MTree_4_6 ++ case2MTree_6_9
private theorem case2MTree_4_9_len : case2MTree_4_9.length = 280 := by simp only [case2MTree_4_9, List.length_append, case2MTree_4_6_len, case2MTree_6_9_len]
private def case2MTree_0_9 : List (List ℕ) := case2MTree_0_4 ++ case2MTree_4_9
private theorem case2MTree_0_9_len : case2MTree_0_9.length = 520 := by simp only [case2MTree_0_9, List.length_append, case2MTree_0_4_len, case2MTree_4_9_len]
private def case2MTree_9_11 : List (List ℕ) := case2MRows_9 ++ case2MRows_10
private theorem case2MTree_9_11_len : case2MTree_9_11.length = 120 := by simp only [case2MTree_9_11, List.length_append, case2MRows_9_len, case2MRows_10_len]
private def case2MTree_11_13 : List (List ℕ) := case2MRows_11 ++ case2MRows_12
private theorem case2MTree_11_13_len : case2MTree_11_13.length = 120 := by simp only [case2MTree_11_13, List.length_append, case2MRows_11_len, case2MRows_12_len]
private def case2MTree_9_13 : List (List ℕ) := case2MTree_9_11 ++ case2MTree_11_13
private theorem case2MTree_9_13_len : case2MTree_9_13.length = 240 := by simp only [case2MTree_9_13, List.length_append, case2MTree_9_11_len, case2MTree_11_13_len]
private def case2MTree_13_15 : List (List ℕ) := case2MRows_13 ++ case2MRows_14
private theorem case2MTree_13_15_len : case2MTree_13_15.length = 120 := by simp only [case2MTree_13_15, List.length_append, case2MRows_13_len, case2MRows_14_len]
private def case2MTree_16_18 : List (List ℕ) := case2MRows_16 ++ case2MRows_17
private theorem case2MTree_16_18_len : case2MTree_16_18.length = 110 := by simp only [case2MTree_16_18, List.length_append, case2MRows_16_len, case2MRows_17_len]
private def case2MTree_15_18 : List (List ℕ) := case2MRows_15 ++ case2MTree_16_18
private theorem case2MTree_15_18_len : case2MTree_15_18.length = 170 := by simp only [case2MTree_15_18, List.length_append, case2MRows_15_len, case2MTree_16_18_len]
private def case2MTree_13_18 : List (List ℕ) := case2MTree_13_15 ++ case2MTree_15_18
private theorem case2MTree_13_18_len : case2MTree_13_18.length = 290 := by simp only [case2MTree_13_18, List.length_append, case2MTree_13_15_len, case2MTree_15_18_len]
private def case2MTree_9_18 : List (List ℕ) := case2MTree_9_13 ++ case2MTree_13_18
private theorem case2MTree_9_18_len : case2MTree_9_18.length = 530 := by simp only [case2MTree_9_18, List.length_append, case2MTree_9_13_len, case2MTree_13_18_len]
private def case2MTree_0_18 : List (List ℕ) := case2MTree_0_9 ++ case2MTree_9_18
private theorem case2MTree_0_18_len : case2MTree_0_18.length = 1050 := by simp only [case2MTree_0_18, List.length_append, case2MTree_0_9_len, case2MTree_9_18_len]

private abbrev case2MRows : List (List ℕ) := case2MTree_0_18
private theorem case2MRows_length : case2MRows.length = 1050 := case2MTree_0_18_len

private theorem case2MTree_0_2_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 120) :
    checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD i 0) = true :=
  if h : i < 60 then case2NBound_c0 i h1 h else case2NBound_c1 i (by omega) h2

private theorem case2MTree_0_2_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 120) :
    case2MTree_0_2.getD (i - 0) [] =
      case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case2MTree_0_2
  by_cases h : i < 60
  · rw [getD_append_left_eq _ _ _ (by rw [case2MRows_0_len]; omega)]; exact case2MRow_bind_c0 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MRows_0_len]; omega), case2MRows_0_len, Nat.sub_sub]
    simpa [show 0 + (60 - 0) = 60 by omega] using case2MRow_bind_c1 i (by omega) h2

private theorem case2MTree_0_2_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 120) :
    checkLimbsB 32 4294967296 1009 1050 i 0 (spComb 0 (case2MTree_0_2.getD (i - 0) []) case2NPacked) = true := by
  unfold case2MTree_0_2
  by_cases h : i < 60
  · rw [getD_append_left_eq _ _ _ (by rw [case2MRows_0_len]; omega)]; exact case2Row_ok_c0 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MRows_0_len]; omega), case2MRows_0_len, Nat.sub_sub]
    simpa [show 0 + (60 - 0) = 60 by omega] using case2Row_ok_c1 i (by omega) h2

private theorem case2MTree_2_4_nb (i : ℕ) (h1 : 120 ≤ i) (h2 : i < 240) :
    checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD i 0) = true :=
  if h : i < 180 then case2NBound_c2 i h1 h else case2NBound_c3 i (by omega) h2

private theorem case2MTree_2_4_mb (i : ℕ) (h1 : 120 ≤ i) (h2 : i < 240) :
    case2MTree_2_4.getD (i - 120) [] =
      case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case2MTree_2_4
  by_cases h : i < 180
  · rw [getD_append_left_eq _ _ _ (by rw [case2MRows_2_len]; omega)]; exact case2MRow_bind_c2 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MRows_2_len]; omega), case2MRows_2_len, Nat.sub_sub]
    simpa [show 120 + (180 - 120) = 180 by omega] using case2MRow_bind_c3 i (by omega) h2

private theorem case2MTree_2_4_rk (i : ℕ) (h1 : 120 ≤ i) (h2 : i < 240) :
    checkLimbsB 32 4294967296 1009 1050 i 0 (spComb 0 (case2MTree_2_4.getD (i - 120) []) case2NPacked) = true := by
  unfold case2MTree_2_4
  by_cases h : i < 180
  · rw [getD_append_left_eq _ _ _ (by rw [case2MRows_2_len]; omega)]; exact case2Row_ok_c2 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MRows_2_len]; omega), case2MRows_2_len, Nat.sub_sub]
    simpa [show 120 + (180 - 120) = 180 by omega] using case2Row_ok_c3 i (by omega) h2

private theorem case2MTree_0_4_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 240) :
    checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD i 0) = true :=
  if h : i < 120 then case2MTree_0_2_nb i h1 h else case2MTree_2_4_nb i (by omega) h2

private theorem case2MTree_0_4_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 240) :
    case2MTree_0_4.getD (i - 0) [] =
      case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case2MTree_0_4
  by_cases h : i < 120
  · rw [getD_append_left_eq _ _ _ (by rw [case2MTree_0_2_len]; omega)]; exact case2MTree_0_2_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MTree_0_2_len]; omega), case2MTree_0_2_len, Nat.sub_sub]
    simpa [show 0 + (120 - 0) = 120 by omega] using case2MTree_2_4_mb i (by omega) h2

private theorem case2MTree_0_4_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 240) :
    checkLimbsB 32 4294967296 1009 1050 i 0 (spComb 0 (case2MTree_0_4.getD (i - 0) []) case2NPacked) = true := by
  unfold case2MTree_0_4
  by_cases h : i < 120
  · rw [getD_append_left_eq _ _ _ (by rw [case2MTree_0_2_len]; omega)]; exact case2MTree_0_2_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MTree_0_2_len]; omega), case2MTree_0_2_len, Nat.sub_sub]
    simpa [show 0 + (120 - 0) = 120 by omega] using case2MTree_2_4_rk i (by omega) h2

private theorem case2MTree_4_6_nb (i : ℕ) (h1 : 240 ≤ i) (h2 : i < 350) :
    checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD i 0) = true :=
  if h : i < 290 then case2NBound_c4 i h1 h else case2NBound_c5 i (by omega) h2

private theorem case2MTree_4_6_mb (i : ℕ) (h1 : 240 ≤ i) (h2 : i < 350) :
    case2MTree_4_6.getD (i - 240) [] =
      case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case2MTree_4_6
  by_cases h : i < 290
  · rw [getD_append_left_eq _ _ _ (by rw [case2MRows_4_len]; omega)]; exact case2MRow_bind_c4 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MRows_4_len]; omega), case2MRows_4_len, Nat.sub_sub]
    simpa [show 240 + (290 - 240) = 290 by omega] using case2MRow_bind_c5 i (by omega) h2

private theorem case2MTree_4_6_rk (i : ℕ) (h1 : 240 ≤ i) (h2 : i < 350) :
    checkLimbsB 32 4294967296 1009 1050 i 0 (spComb 0 (case2MTree_4_6.getD (i - 240) []) case2NPacked) = true := by
  unfold case2MTree_4_6
  by_cases h : i < 290
  · rw [getD_append_left_eq _ _ _ (by rw [case2MRows_4_len]; omega)]; exact case2Row_ok_c4 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MRows_4_len]; omega), case2MRows_4_len, Nat.sub_sub]
    simpa [show 240 + (290 - 240) = 290 by omega] using case2Row_ok_c5 i (by omega) h2

private theorem case2MTree_7_9_nb (i : ℕ) (h1 : 400 ≤ i) (h2 : i < 520) :
    checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD i 0) = true :=
  if h : i < 460 then case2NBound_c7 i h1 h else case2NBound_c8 i (by omega) h2

private theorem case2MTree_7_9_mb (i : ℕ) (h1 : 400 ≤ i) (h2 : i < 520) :
    case2MTree_7_9.getD (i - 400) [] =
      case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case2MTree_7_9
  by_cases h : i < 460
  · rw [getD_append_left_eq _ _ _ (by rw [case2MRows_7_len]; omega)]; exact case2MRow_bind_c7 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MRows_7_len]; omega), case2MRows_7_len, Nat.sub_sub]
    simpa [show 400 + (460 - 400) = 460 by omega] using case2MRow_bind_c8 i (by omega) h2

private theorem case2MTree_7_9_rk (i : ℕ) (h1 : 400 ≤ i) (h2 : i < 520) :
    checkLimbsB 32 4294967296 1009 1050 i 0 (spComb 0 (case2MTree_7_9.getD (i - 400) []) case2NPacked) = true := by
  unfold case2MTree_7_9
  by_cases h : i < 460
  · rw [getD_append_left_eq _ _ _ (by rw [case2MRows_7_len]; omega)]; exact case2Row_ok_c7 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MRows_7_len]; omega), case2MRows_7_len, Nat.sub_sub]
    simpa [show 400 + (460 - 400) = 460 by omega] using case2Row_ok_c8 i (by omega) h2

private theorem case2MTree_6_9_nb (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 520) :
    checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD i 0) = true :=
  if h : i < 400 then case2NBound_c6 i h1 h else case2MTree_7_9_nb i (by omega) h2

private theorem case2MTree_6_9_mb (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 520) :
    case2MTree_6_9.getD (i - 350) [] =
      case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case2MTree_6_9
  by_cases h : i < 400
  · rw [getD_append_left_eq _ _ _ (by rw [case2MRows_6_len]; omega)]; exact case2MRow_bind_c6 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MRows_6_len]; omega), case2MRows_6_len, Nat.sub_sub]
    simpa [show 350 + (400 - 350) = 400 by omega] using case2MTree_7_9_mb i (by omega) h2

private theorem case2MTree_6_9_rk (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 520) :
    checkLimbsB 32 4294967296 1009 1050 i 0 (spComb 0 (case2MTree_6_9.getD (i - 350) []) case2NPacked) = true := by
  unfold case2MTree_6_9
  by_cases h : i < 400
  · rw [getD_append_left_eq _ _ _ (by rw [case2MRows_6_len]; omega)]; exact case2Row_ok_c6 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MRows_6_len]; omega), case2MRows_6_len, Nat.sub_sub]
    simpa [show 350 + (400 - 350) = 400 by omega] using case2MTree_7_9_rk i (by omega) h2

private theorem case2MTree_4_9_nb (i : ℕ) (h1 : 240 ≤ i) (h2 : i < 520) :
    checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD i 0) = true :=
  if h : i < 350 then case2MTree_4_6_nb i h1 h else case2MTree_6_9_nb i (by omega) h2

private theorem case2MTree_4_9_mb (i : ℕ) (h1 : 240 ≤ i) (h2 : i < 520) :
    case2MTree_4_9.getD (i - 240) [] =
      case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case2MTree_4_9
  by_cases h : i < 350
  · rw [getD_append_left_eq _ _ _ (by rw [case2MTree_4_6_len]; omega)]; exact case2MTree_4_6_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MTree_4_6_len]; omega), case2MTree_4_6_len, Nat.sub_sub]
    simpa [show 240 + (350 - 240) = 350 by omega] using case2MTree_6_9_mb i (by omega) h2

private theorem case2MTree_4_9_rk (i : ℕ) (h1 : 240 ≤ i) (h2 : i < 520) :
    checkLimbsB 32 4294967296 1009 1050 i 0 (spComb 0 (case2MTree_4_9.getD (i - 240) []) case2NPacked) = true := by
  unfold case2MTree_4_9
  by_cases h : i < 350
  · rw [getD_append_left_eq _ _ _ (by rw [case2MTree_4_6_len]; omega)]; exact case2MTree_4_6_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MTree_4_6_len]; omega), case2MTree_4_6_len, Nat.sub_sub]
    simpa [show 240 + (350 - 240) = 350 by omega] using case2MTree_6_9_rk i (by omega) h2

private theorem case2MTree_0_9_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 520) :
    checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD i 0) = true :=
  if h : i < 240 then case2MTree_0_4_nb i h1 h else case2MTree_4_9_nb i (by omega) h2

private theorem case2MTree_0_9_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 520) :
    case2MTree_0_9.getD (i - 0) [] =
      case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case2MTree_0_9
  by_cases h : i < 240
  · rw [getD_append_left_eq _ _ _ (by rw [case2MTree_0_4_len]; omega)]; exact case2MTree_0_4_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MTree_0_4_len]; omega), case2MTree_0_4_len, Nat.sub_sub]
    simpa [show 0 + (240 - 0) = 240 by omega] using case2MTree_4_9_mb i (by omega) h2

private theorem case2MTree_0_9_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 520) :
    checkLimbsB 32 4294967296 1009 1050 i 0 (spComb 0 (case2MTree_0_9.getD (i - 0) []) case2NPacked) = true := by
  unfold case2MTree_0_9
  by_cases h : i < 240
  · rw [getD_append_left_eq _ _ _ (by rw [case2MTree_0_4_len]; omega)]; exact case2MTree_0_4_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MTree_0_4_len]; omega), case2MTree_0_4_len, Nat.sub_sub]
    simpa [show 0 + (240 - 0) = 240 by omega] using case2MTree_4_9_rk i (by omega) h2

private theorem case2MTree_9_11_nb (i : ℕ) (h1 : 520 ≤ i) (h2 : i < 640) :
    checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD i 0) = true :=
  if h : i < 580 then case2NBound_c9 i h1 h else case2NBound_c10 i (by omega) h2

private theorem case2MTree_9_11_mb (i : ℕ) (h1 : 520 ≤ i) (h2 : i < 640) :
    case2MTree_9_11.getD (i - 520) [] =
      case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case2MTree_9_11
  by_cases h : i < 580
  · rw [getD_append_left_eq _ _ _ (by rw [case2MRows_9_len]; omega)]; exact case2MRow_bind_c9 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MRows_9_len]; omega), case2MRows_9_len, Nat.sub_sub]
    simpa [show 520 + (580 - 520) = 580 by omega] using case2MRow_bind_c10 i (by omega) h2

private theorem case2MTree_9_11_rk (i : ℕ) (h1 : 520 ≤ i) (h2 : i < 640) :
    checkLimbsB 32 4294967296 1009 1050 i 0 (spComb 0 (case2MTree_9_11.getD (i - 520) []) case2NPacked) = true := by
  unfold case2MTree_9_11
  by_cases h : i < 580
  · rw [getD_append_left_eq _ _ _ (by rw [case2MRows_9_len]; omega)]; exact case2Row_ok_c9 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MRows_9_len]; omega), case2MRows_9_len, Nat.sub_sub]
    simpa [show 520 + (580 - 520) = 580 by omega] using case2Row_ok_c10 i (by omega) h2

private theorem case2MTree_11_13_nb (i : ℕ) (h1 : 640 ≤ i) (h2 : i < 760) :
    checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD i 0) = true :=
  if h : i < 700 then case2NBound_c11 i h1 h else case2NBound_c12 i (by omega) h2

private theorem case2MTree_11_13_mb (i : ℕ) (h1 : 640 ≤ i) (h2 : i < 760) :
    case2MTree_11_13.getD (i - 640) [] =
      case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case2MTree_11_13
  by_cases h : i < 700
  · rw [getD_append_left_eq _ _ _ (by rw [case2MRows_11_len]; omega)]; exact case2MRow_bind_c11 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MRows_11_len]; omega), case2MRows_11_len, Nat.sub_sub]
    simpa [show 640 + (700 - 640) = 700 by omega] using case2MRow_bind_c12 i (by omega) h2

private theorem case2MTree_11_13_rk (i : ℕ) (h1 : 640 ≤ i) (h2 : i < 760) :
    checkLimbsB 32 4294967296 1009 1050 i 0 (spComb 0 (case2MTree_11_13.getD (i - 640) []) case2NPacked) = true := by
  unfold case2MTree_11_13
  by_cases h : i < 700
  · rw [getD_append_left_eq _ _ _ (by rw [case2MRows_11_len]; omega)]; exact case2Row_ok_c11 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MRows_11_len]; omega), case2MRows_11_len, Nat.sub_sub]
    simpa [show 640 + (700 - 640) = 700 by omega] using case2Row_ok_c12 i (by omega) h2

private theorem case2MTree_9_13_nb (i : ℕ) (h1 : 520 ≤ i) (h2 : i < 760) :
    checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD i 0) = true :=
  if h : i < 640 then case2MTree_9_11_nb i h1 h else case2MTree_11_13_nb i (by omega) h2

private theorem case2MTree_9_13_mb (i : ℕ) (h1 : 520 ≤ i) (h2 : i < 760) :
    case2MTree_9_13.getD (i - 520) [] =
      case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case2MTree_9_13
  by_cases h : i < 640
  · rw [getD_append_left_eq _ _ _ (by rw [case2MTree_9_11_len]; omega)]; exact case2MTree_9_11_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MTree_9_11_len]; omega), case2MTree_9_11_len, Nat.sub_sub]
    simpa [show 520 + (640 - 520) = 640 by omega] using case2MTree_11_13_mb i (by omega) h2

private theorem case2MTree_9_13_rk (i : ℕ) (h1 : 520 ≤ i) (h2 : i < 760) :
    checkLimbsB 32 4294967296 1009 1050 i 0 (spComb 0 (case2MTree_9_13.getD (i - 520) []) case2NPacked) = true := by
  unfold case2MTree_9_13
  by_cases h : i < 640
  · rw [getD_append_left_eq _ _ _ (by rw [case2MTree_9_11_len]; omega)]; exact case2MTree_9_11_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MTree_9_11_len]; omega), case2MTree_9_11_len, Nat.sub_sub]
    simpa [show 520 + (640 - 520) = 640 by omega] using case2MTree_11_13_rk i (by omega) h2

private theorem case2MTree_13_15_nb (i : ℕ) (h1 : 760 ≤ i) (h2 : i < 880) :
    checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD i 0) = true :=
  if h : i < 820 then case2NBound_c13 i h1 h else case2NBound_c14 i (by omega) h2

private theorem case2MTree_13_15_mb (i : ℕ) (h1 : 760 ≤ i) (h2 : i < 880) :
    case2MTree_13_15.getD (i - 760) [] =
      case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case2MTree_13_15
  by_cases h : i < 820
  · rw [getD_append_left_eq _ _ _ (by rw [case2MRows_13_len]; omega)]; exact case2MRow_bind_c13 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MRows_13_len]; omega), case2MRows_13_len, Nat.sub_sub]
    simpa [show 760 + (820 - 760) = 820 by omega] using case2MRow_bind_c14 i (by omega) h2

private theorem case2MTree_13_15_rk (i : ℕ) (h1 : 760 ≤ i) (h2 : i < 880) :
    checkLimbsB 32 4294967296 1009 1050 i 0 (spComb 0 (case2MTree_13_15.getD (i - 760) []) case2NPacked) = true := by
  unfold case2MTree_13_15
  by_cases h : i < 820
  · rw [getD_append_left_eq _ _ _ (by rw [case2MRows_13_len]; omega)]; exact case2Row_ok_c13 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MRows_13_len]; omega), case2MRows_13_len, Nat.sub_sub]
    simpa [show 760 + (820 - 760) = 820 by omega] using case2Row_ok_c14 i (by omega) h2

private theorem case2MTree_16_18_nb (i : ℕ) (h1 : 940 ≤ i) (h2 : i < 1050) :
    checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD i 0) = true :=
  if h : i < 1000 then case2NBound_c16 i h1 h else case2NBound_c17 i (by omega) h2

private theorem case2MTree_16_18_mb (i : ℕ) (h1 : 940 ≤ i) (h2 : i < 1050) :
    case2MTree_16_18.getD (i - 940) [] =
      case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case2MTree_16_18
  by_cases h : i < 1000
  · rw [getD_append_left_eq _ _ _ (by rw [case2MRows_16_len]; omega)]; exact case2MRow_bind_c16 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MRows_16_len]; omega), case2MRows_16_len, Nat.sub_sub]
    simpa [show 940 + (1000 - 940) = 1000 by omega] using case2MRow_bind_c17 i (by omega) h2

private theorem case2MTree_16_18_rk (i : ℕ) (h1 : 940 ≤ i) (h2 : i < 1050) :
    checkLimbsB 32 4294967296 1009 1050 i 0 (spComb 0 (case2MTree_16_18.getD (i - 940) []) case2NPacked) = true := by
  unfold case2MTree_16_18
  by_cases h : i < 1000
  · rw [getD_append_left_eq _ _ _ (by rw [case2MRows_16_len]; omega)]; exact case2Row_ok_c16 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MRows_16_len]; omega), case2MRows_16_len, Nat.sub_sub]
    simpa [show 940 + (1000 - 940) = 1000 by omega] using case2Row_ok_c17 i (by omega) h2

private theorem case2MTree_15_18_nb (i : ℕ) (h1 : 880 ≤ i) (h2 : i < 1050) :
    checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD i 0) = true :=
  if h : i < 940 then case2NBound_c15 i h1 h else case2MTree_16_18_nb i (by omega) h2

private theorem case2MTree_15_18_mb (i : ℕ) (h1 : 880 ≤ i) (h2 : i < 1050) :
    case2MTree_15_18.getD (i - 880) [] =
      case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case2MTree_15_18
  by_cases h : i < 940
  · rw [getD_append_left_eq _ _ _ (by rw [case2MRows_15_len]; omega)]; exact case2MRow_bind_c15 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MRows_15_len]; omega), case2MRows_15_len, Nat.sub_sub]
    simpa [show 880 + (940 - 880) = 940 by omega] using case2MTree_16_18_mb i (by omega) h2

private theorem case2MTree_15_18_rk (i : ℕ) (h1 : 880 ≤ i) (h2 : i < 1050) :
    checkLimbsB 32 4294967296 1009 1050 i 0 (spComb 0 (case2MTree_15_18.getD (i - 880) []) case2NPacked) = true := by
  unfold case2MTree_15_18
  by_cases h : i < 940
  · rw [getD_append_left_eq _ _ _ (by rw [case2MRows_15_len]; omega)]; exact case2Row_ok_c15 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MRows_15_len]; omega), case2MRows_15_len, Nat.sub_sub]
    simpa [show 880 + (940 - 880) = 940 by omega] using case2MTree_16_18_rk i (by omega) h2

private theorem case2MTree_13_18_nb (i : ℕ) (h1 : 760 ≤ i) (h2 : i < 1050) :
    checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD i 0) = true :=
  if h : i < 880 then case2MTree_13_15_nb i h1 h else case2MTree_15_18_nb i (by omega) h2

private theorem case2MTree_13_18_mb (i : ℕ) (h1 : 760 ≤ i) (h2 : i < 1050) :
    case2MTree_13_18.getD (i - 760) [] =
      case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case2MTree_13_18
  by_cases h : i < 880
  · rw [getD_append_left_eq _ _ _ (by rw [case2MTree_13_15_len]; omega)]; exact case2MTree_13_15_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MTree_13_15_len]; omega), case2MTree_13_15_len, Nat.sub_sub]
    simpa [show 760 + (880 - 760) = 880 by omega] using case2MTree_15_18_mb i (by omega) h2

private theorem case2MTree_13_18_rk (i : ℕ) (h1 : 760 ≤ i) (h2 : i < 1050) :
    checkLimbsB 32 4294967296 1009 1050 i 0 (spComb 0 (case2MTree_13_18.getD (i - 760) []) case2NPacked) = true := by
  unfold case2MTree_13_18
  by_cases h : i < 880
  · rw [getD_append_left_eq _ _ _ (by rw [case2MTree_13_15_len]; omega)]; exact case2MTree_13_15_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MTree_13_15_len]; omega), case2MTree_13_15_len, Nat.sub_sub]
    simpa [show 760 + (880 - 760) = 880 by omega] using case2MTree_15_18_rk i (by omega) h2

private theorem case2MTree_9_18_nb (i : ℕ) (h1 : 520 ≤ i) (h2 : i < 1050) :
    checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD i 0) = true :=
  if h : i < 760 then case2MTree_9_13_nb i h1 h else case2MTree_13_18_nb i (by omega) h2

private theorem case2MTree_9_18_mb (i : ℕ) (h1 : 520 ≤ i) (h2 : i < 1050) :
    case2MTree_9_18.getD (i - 520) [] =
      case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case2MTree_9_18
  by_cases h : i < 760
  · rw [getD_append_left_eq _ _ _ (by rw [case2MTree_9_13_len]; omega)]; exact case2MTree_9_13_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MTree_9_13_len]; omega), case2MTree_9_13_len, Nat.sub_sub]
    simpa [show 520 + (760 - 520) = 760 by omega] using case2MTree_13_18_mb i (by omega) h2

private theorem case2MTree_9_18_rk (i : ℕ) (h1 : 520 ≤ i) (h2 : i < 1050) :
    checkLimbsB 32 4294967296 1009 1050 i 0 (spComb 0 (case2MTree_9_18.getD (i - 520) []) case2NPacked) = true := by
  unfold case2MTree_9_18
  by_cases h : i < 760
  · rw [getD_append_left_eq _ _ _ (by rw [case2MTree_9_13_len]; omega)]; exact case2MTree_9_13_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MTree_9_13_len]; omega), case2MTree_9_13_len, Nat.sub_sub]
    simpa [show 520 + (760 - 520) = 760 by omega] using case2MTree_13_18_rk i (by omega) h2

private theorem case2MTree_0_18_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1050) :
    checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD i 0) = true :=
  if h : i < 520 then case2MTree_0_9_nb i h1 h else case2MTree_9_18_nb i (by omega) h2

private theorem case2MTree_0_18_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1050) :
    case2MTree_0_18.getD (i - 0) [] =
      case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case2MTree_0_18
  by_cases h : i < 520
  · rw [getD_append_left_eq _ _ _ (by rw [case2MTree_0_9_len]; omega)]; exact case2MTree_0_9_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MTree_0_9_len]; omega), case2MTree_0_9_len, Nat.sub_sub]
    simpa [show 0 + (520 - 0) = 520 by omega] using case2MTree_9_18_mb i (by omega) h2

private theorem case2MTree_0_18_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1050) :
    checkLimbsB 32 4294967296 1009 1050 i 0 (spComb 0 (case2MTree_0_18.getD (i - 0) []) case2NPacked) = true := by
  unfold case2MTree_0_18
  by_cases h : i < 520
  · rw [getD_append_left_eq _ _ _ (by rw [case2MTree_0_9_len]; omega)]; exact case2MTree_0_9_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case2MTree_0_9_len]; omega), case2MTree_0_9_len, Nat.sub_sub]
    simpa [show 0 + (520 - 0) = 520 by omega] using case2MTree_9_18_rk i (by omega) h2

private theorem case2NPacked_all_ok : ∀ x ∈ case2NPacked, checkLimbBoundB 32 4294967296 1009 1050 x = true := by
  intro x hx
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
  have hi' : i < 1050 := by simpa [case2NPacked_length] using hi
  have hx_eq : x = case2NPacked.getD i 0 := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hx_eq]; exact case2MTree_0_18_nb i (Nat.zero_le _) hi'

private theorem case2N_bound : ∀ r ∈ case2N, ∀ b ∈ r, b < 1009 := by
  intro r hr b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
  exact (checkLimbBoundB_sound 32 4294967296 1009 (by norm_num) (by omega) (by omega) 1050 x (case2NPacked_all_ok x hx)).1 j

private theorem case2NPacked_eq_map_gen (w : ℕ) (l : List ℕ)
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

private theorem case2NPacked_eq_map : case2NPacked = case2N.map (packLimbs 32) :=
  case2NPacked_eq_map_gen 1050 case2NPacked case2NPacked_all_ok

private theorem case2MRow_getD_bind (i : ℕ) (hi : i < 1050) :
    case2MRows.getD i [] =
      case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  simpa using case2MTree_0_18_mb i (Nat.zero_le _) hi

private theorem case2_row_checks : ∀ i : ℕ, i < 1050 →
    checkLimbsB 32 4294967296 1009 1050 i 0 (spComb 0 (case2MRows.getD i []) case2NPacked) = true := fun i hi => by
  simpa using case2MTree_0_18_rk i (Nat.zero_le _) hi

private theorem case2MRows_len : ∀ r ∈ case2MRows, r.length ≤ 1050 := by
  intro r hr
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 1050 := by simpa [case2MRows_length] using hi
  have hr_eq : r = case2MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case2MRow_getD_bind i hi', List.length_map, case2PivLow_length]

private theorem case2MRows_bound : ∀ r ∈ case2MRows, ∀ a ∈ r, a < 1009 := by
  intro r hr a ha
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 1050 := by simpa [case2MRows_length] using hi
  have hr_eq : r = case2MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case2MRow_getD_bind i hi'] at ha
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp ha
  unfold entryMod53
  have hlt := Int.emod_lt_of_pos (entryInt53 19 9 (case2Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (0 : ℤ) < 1009)
  have hnn := Int.emod_nonneg (entryInt53 19 9 (case2Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (1009 : ℤ) ≠ 0)
  exact (Int.toNat_lt hnn).mpr hlt

private theorem case2M_bind (i j : Fin 1050) :
    (case2MRows.getD i.val []).getD j.val 0 =
      entryMod53 1009 case2.n case2.V (case2Rows.getD i.val ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)
        (case2Low.getD (case2Cols j).val ⟨0, 0, 0⟩) := by
  rw [case2MRow_getD_bind i.val i.isLt]
  have hj : j.val < case2PivLow.length := by rw [case2PivLow_length]; exact j.isLt
  simp only [case2]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
    ← List.getD_eq_getElem case2PivLow ⟨0, 0, 0⟩ hj, case2PivLow_getD j]

theorem fiveThreeWitness_case2 {K : Type*} [Field K] [CharZero K] [DecidableEq K] :
    FiveThreeWitness K case2 :=
  fiveThreeWitness_of_row_checks_B case2_valid (R := 1050) (N := 1052) (p := 1009) (B := 32) (base := 4294967296)
    (by omega) (by norm_num) case2Cols case2Cols_inj
    case2Low case2Low_length case2Low_nodup case2Low_all_lower
    case2Rows case2Rows_length (expectedAllRows53_cover case2_valid case2Rows_eq_expected)
    case2MRows case2N case2MRows_length case2N_length case2MRows_len
    case2MRows_bound case2N_bound (by norm_num)
    case2M_bind case2NPacked case2NPacked_eq_map case2_row_checks

/-- Unconditional exclusion of slope cell `(3/2, 3/2)` for 5+3. -/
theorem fiveThree_case2_excludes {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    (F G : InfinityPoleMap K)
    (hPoles : F.poles = G.poles)
    (hE : (((F.marks (labelsFive K) \ G.marks (labelsThree K)).card +
      (G.marks (labelsThree K) \ F.marks (labelsFive K)).card : ℕ) : ℤ) ≤ 2 - (F.b : ℤ))
    (hz_fin : ∀ q ∈ F.poles,
      InSlopeCell case2.left case2.right
        ((rootMultiplicity q G.map.denom : ℚ) / (rootMultiplicity q F.map.denom : ℚ)))
    (hz_inf : InSlopeCell case2.left case2.right
      (((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ))) : False :=
  fiveThree_firstOrder_excludes case2_mem fiveThreeWitness_case2 F G hPoles hE hz_fin hz_inf

end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.fiveThreeWitness_case2
#print axioms Conjectures.Erdos.P931.fiveThree_case2_excludes
