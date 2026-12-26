module
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check0
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check1
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check2
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check3
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check4
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check5
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check6
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check7
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check8
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check9
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check10
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check11
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check12
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check13
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check14
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check15
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check16
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check17
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check18
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check19
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check20
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check21
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check22
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check23
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check24
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check25
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check26
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check27
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check28
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check29
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check30
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check31
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check32
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check33
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check34
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check35
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check36
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check37
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check38
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check39
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check40
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check41
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check42
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check43
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check44
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check45
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check46
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check47
public import Erdos931.FiveThree.Case4.FiveThreeCase4Check48

@[expose] public section

/-!
# Verified Case 4 (`(5/3, 5/3)`) of Proposition 5.1 for Erdős #931 (5+3)

Assembles 49 adaptive kernel-checked mod-1009 inverse chunks
(1664×1664, `B=32`-bit limbs) with `FiveThreeGenBridge`,
`FiveThreeFirstOrder`, and `FiveThreeWeights`. Zero `sorry`, zero
`native_decide`, zero extra axioms.
-/

namespace Conjectures.Erdos.P931
open Polynomial

private def case4MTree_1_3 : List (List ℕ) := case4MRows_1 ++ case4MRows_2
private theorem case4MTree_1_3_len : case4MTree_1_3.length = 90 := by simp only [case4MTree_1_3, List.length_append, case4MRows_1_len, case4MRows_2_len]
private def case4MTree_0_3 : List (List ℕ) := case4MRows_0 ++ case4MTree_1_3
private theorem case4MTree_0_3_len : case4MTree_0_3.length = 135 := by simp only [case4MTree_0_3, List.length_append, case4MRows_0_len, case4MTree_1_3_len]
private def case4MTree_4_6 : List (List ℕ) := case4MRows_4 ++ case4MRows_5
private theorem case4MTree_4_6_len : case4MTree_4_6.length = 90 := by simp only [case4MTree_4_6, List.length_append, case4MRows_4_len, case4MRows_5_len]
private def case4MTree_3_6 : List (List ℕ) := case4MRows_3 ++ case4MTree_4_6
private theorem case4MTree_3_6_len : case4MTree_3_6.length = 135 := by simp only [case4MTree_3_6, List.length_append, case4MRows_3_len, case4MTree_4_6_len]
private def case4MTree_0_6 : List (List ℕ) := case4MTree_0_3 ++ case4MTree_3_6
private theorem case4MTree_0_6_len : case4MTree_0_6.length = 270 := by simp only [case4MTree_0_6, List.length_append, case4MTree_0_3_len, case4MTree_3_6_len]
private def case4MTree_7_9 : List (List ℕ) := case4MRows_7 ++ case4MRows_8
private theorem case4MTree_7_9_len : case4MTree_7_9.length = 90 := by simp only [case4MTree_7_9, List.length_append, case4MRows_7_len, case4MRows_8_len]
private def case4MTree_6_9 : List (List ℕ) := case4MRows_6 ++ case4MTree_7_9
private theorem case4MTree_6_9_len : case4MTree_6_9.length = 135 := by simp only [case4MTree_6_9, List.length_append, case4MRows_6_len, case4MTree_7_9_len]
private def case4MTree_10_12 : List (List ℕ) := case4MRows_10 ++ case4MRows_11
private theorem case4MTree_10_12_len : case4MTree_10_12.length = 45 := by simp only [case4MTree_10_12, List.length_append, case4MRows_10_len, case4MRows_11_len]
private def case4MTree_9_12 : List (List ℕ) := case4MRows_9 ++ case4MTree_10_12
private theorem case4MTree_9_12_len : case4MTree_9_12.length = 77 := by simp only [case4MTree_9_12, List.length_append, case4MRows_9_len, case4MTree_10_12_len]
private def case4MTree_6_12 : List (List ℕ) := case4MTree_6_9 ++ case4MTree_9_12
private theorem case4MTree_6_12_len : case4MTree_6_12.length = 212 := by simp only [case4MTree_6_12, List.length_append, case4MTree_6_9_len, case4MTree_9_12_len]
private def case4MTree_0_12 : List (List ℕ) := case4MTree_0_6 ++ case4MTree_6_12
private theorem case4MTree_0_12_len : case4MTree_0_12.length = 482 := by simp only [case4MTree_0_12, List.length_append, case4MTree_0_6_len, case4MTree_6_12_len]
private def case4MTree_13_15 : List (List ℕ) := case4MRows_13 ++ case4MRows_14
private theorem case4MTree_13_15_len : case4MTree_13_15.length = 74 := by simp only [case4MTree_13_15, List.length_append, case4MRows_13_len, case4MRows_14_len]
private def case4MTree_12_15 : List (List ℕ) := case4MRows_12 ++ case4MTree_13_15
private theorem case4MTree_12_15_len : case4MTree_12_15.length = 119 := by simp only [case4MTree_12_15, List.length_append, case4MRows_12_len, case4MTree_13_15_len]
private def case4MTree_16_18 : List (List ℕ) := case4MRows_16 ++ case4MRows_17
private theorem case4MTree_16_18_len : case4MTree_16_18.length = 87 := by simp only [case4MTree_16_18, List.length_append, case4MRows_16_len, case4MRows_17_len]
private def case4MTree_15_18 : List (List ℕ) := case4MRows_15 ++ case4MTree_16_18
private theorem case4MTree_15_18_len : case4MTree_15_18.length = 110 := by simp only [case4MTree_15_18, List.length_append, case4MRows_15_len, case4MTree_16_18_len]
private def case4MTree_12_18 : List (List ℕ) := case4MTree_12_15 ++ case4MTree_15_18
private theorem case4MTree_12_18_len : case4MTree_12_18.length = 229 := by simp only [case4MTree_12_18, List.length_append, case4MTree_12_15_len, case4MTree_15_18_len]
private def case4MTree_19_21 : List (List ℕ) := case4MRows_19 ++ case4MRows_20
private theorem case4MTree_19_21_len : case4MTree_19_21.length = 60 := by simp only [case4MTree_19_21, List.length_append, case4MRows_19_len, case4MRows_20_len]
private def case4MTree_18_21 : List (List ℕ) := case4MRows_18 ++ case4MTree_19_21
private theorem case4MTree_18_21_len : case4MTree_18_21.length = 83 := by simp only [case4MTree_18_21, List.length_append, case4MRows_18_len, case4MTree_19_21_len]
private def case4MTree_22_24 : List (List ℕ) := case4MRows_22 ++ case4MRows_23
private theorem case4MTree_22_24_len : case4MTree_22_24.length = 61 := by simp only [case4MTree_22_24, List.length_append, case4MRows_22_len, case4MRows_23_len]
private def case4MTree_21_24 : List (List ℕ) := case4MRows_21 ++ case4MTree_22_24
private theorem case4MTree_21_24_len : case4MTree_21_24.length = 87 := by simp only [case4MTree_21_24, List.length_append, case4MRows_21_len, case4MTree_22_24_len]
private def case4MTree_18_24 : List (List ℕ) := case4MTree_18_21 ++ case4MTree_21_24
private theorem case4MTree_18_24_len : case4MTree_18_24.length = 170 := by simp only [case4MTree_18_24, List.length_append, case4MTree_18_21_len, case4MTree_21_24_len]
private def case4MTree_12_24 : List (List ℕ) := case4MTree_12_18 ++ case4MTree_18_24
private theorem case4MTree_12_24_len : case4MTree_12_24.length = 399 := by simp only [case4MTree_12_24, List.length_append, case4MTree_12_18_len, case4MTree_18_24_len]
private def case4MTree_0_24 : List (List ℕ) := case4MTree_0_12 ++ case4MTree_12_24
private theorem case4MTree_0_24_len : case4MTree_0_24.length = 881 := by simp only [case4MTree_0_24, List.length_append, case4MTree_0_12_len, case4MTree_12_24_len]
private def case4MTree_25_27 : List (List ℕ) := case4MRows_25 ++ case4MRows_26
private theorem case4MTree_25_27_len : case4MTree_25_27.length = 64 := by simp only [case4MTree_25_27, List.length_append, case4MRows_25_len, case4MRows_26_len]
private def case4MTree_24_27 : List (List ℕ) := case4MRows_24 ++ case4MTree_25_27
private theorem case4MTree_24_27_len : case4MTree_24_27.length = 97 := by simp only [case4MTree_24_27, List.length_append, case4MRows_24_len, case4MTree_25_27_len]
private def case4MTree_28_30 : List (List ℕ) := case4MRows_28 ++ case4MRows_29
private theorem case4MTree_28_30_len : case4MTree_28_30.length = 74 := by simp only [case4MTree_28_30, List.length_append, case4MRows_28_len, case4MRows_29_len]
private def case4MTree_27_30 : List (List ℕ) := case4MRows_27 ++ case4MTree_28_30
private theorem case4MTree_27_30_len : case4MTree_27_30.length = 110 := by simp only [case4MTree_27_30, List.length_append, case4MRows_27_len, case4MTree_28_30_len]
private def case4MTree_24_30 : List (List ℕ) := case4MTree_24_27 ++ case4MTree_27_30
private theorem case4MTree_24_30_len : case4MTree_24_30.length = 207 := by simp only [case4MTree_24_30, List.length_append, case4MTree_24_27_len, case4MTree_27_30_len]
private def case4MTree_31_33 : List (List ℕ) := case4MRows_31 ++ case4MRows_32
private theorem case4MTree_31_33_len : case4MTree_31_33.length = 66 := by simp only [case4MTree_31_33, List.length_append, case4MRows_31_len, case4MRows_32_len]
private def case4MTree_30_33 : List (List ℕ) := case4MRows_30 ++ case4MTree_31_33
private theorem case4MTree_30_33_len : case4MTree_30_33.length = 88 := by simp only [case4MTree_30_33, List.length_append, case4MRows_30_len, case4MTree_31_33_len]
private def case4MTree_34_36 : List (List ℕ) := case4MRows_34 ++ case4MRows_35
private theorem case4MTree_34_36_len : case4MTree_34_36.length = 51 := by simp only [case4MTree_34_36, List.length_append, case4MRows_34_len, case4MRows_35_len]
private def case4MTree_33_36 : List (List ℕ) := case4MRows_33 ++ case4MTree_34_36
private theorem case4MTree_33_36_len : case4MTree_33_36.length = 96 := by simp only [case4MTree_33_36, List.length_append, case4MRows_33_len, case4MTree_34_36_len]
private def case4MTree_30_36 : List (List ℕ) := case4MTree_30_33 ++ case4MTree_33_36
private theorem case4MTree_30_36_len : case4MTree_30_36.length = 184 := by simp only [case4MTree_30_36, List.length_append, case4MTree_30_33_len, case4MTree_33_36_len]
private def case4MTree_24_36 : List (List ℕ) := case4MTree_24_30 ++ case4MTree_30_36
private theorem case4MTree_24_36_len : case4MTree_24_36.length = 391 := by simp only [case4MTree_24_36, List.length_append, case4MTree_24_30_len, case4MTree_30_36_len]
private def case4MTree_37_39 : List (List ℕ) := case4MRows_37 ++ case4MRows_38
private theorem case4MTree_37_39_len : case4MTree_37_39.length = 65 := by simp only [case4MTree_37_39, List.length_append, case4MRows_37_len, case4MRows_38_len]
private def case4MTree_36_39 : List (List ℕ) := case4MRows_36 ++ case4MTree_37_39
private theorem case4MTree_36_39_len : case4MTree_36_39.length = 110 := by simp only [case4MTree_36_39, List.length_append, case4MRows_36_len, case4MTree_37_39_len]
private def case4MTree_40_42 : List (List ℕ) := case4MRows_40 ++ case4MRows_41
private theorem case4MTree_40_42_len : case4MTree_40_42.length = 64 := by simp only [case4MTree_40_42, List.length_append, case4MRows_40_len, case4MRows_41_len]
private def case4MTree_39_42 : List (List ℕ) := case4MRows_39 ++ case4MTree_40_42
private theorem case4MTree_39_42_len : case4MTree_39_42.length = 86 := by simp only [case4MTree_39_42, List.length_append, case4MRows_39_len, case4MTree_40_42_len]
private def case4MTree_36_42 : List (List ℕ) := case4MTree_36_39 ++ case4MTree_39_42
private theorem case4MTree_36_42_len : case4MTree_36_42.length = 196 := by simp only [case4MTree_36_42, List.length_append, case4MTree_36_39_len, case4MTree_39_42_len]
private def case4MTree_43_45 : List (List ℕ) := case4MRows_43 ++ case4MRows_44
private theorem case4MTree_43_45_len : case4MTree_43_45.length = 59 := by simp only [case4MTree_43_45, List.length_append, case4MRows_43_len, case4MRows_44_len]
private def case4MTree_42_45 : List (List ℕ) := case4MRows_42 ++ case4MTree_43_45
private theorem case4MTree_42_45_len : case4MTree_42_45.length = 94 := by simp only [case4MTree_42_45, List.length_append, case4MRows_42_len, case4MTree_43_45_len]
private def case4MTree_45_47 : List (List ℕ) := case4MRows_45 ++ case4MRows_46
private theorem case4MTree_45_47_len : case4MTree_45_47.length = 64 := by simp only [case4MTree_45_47, List.length_append, case4MRows_45_len, case4MRows_46_len]
private def case4MTree_47_49 : List (List ℕ) := case4MRows_47 ++ case4MRows_48
private theorem case4MTree_47_49_len : case4MTree_47_49.length = 38 := by simp only [case4MTree_47_49, List.length_append, case4MRows_47_len, case4MRows_48_len]
private def case4MTree_45_49 : List (List ℕ) := case4MTree_45_47 ++ case4MTree_47_49
private theorem case4MTree_45_49_len : case4MTree_45_49.length = 102 := by simp only [case4MTree_45_49, List.length_append, case4MTree_45_47_len, case4MTree_47_49_len]
private def case4MTree_42_49 : List (List ℕ) := case4MTree_42_45 ++ case4MTree_45_49
private theorem case4MTree_42_49_len : case4MTree_42_49.length = 196 := by simp only [case4MTree_42_49, List.length_append, case4MTree_42_45_len, case4MTree_45_49_len]
private def case4MTree_36_49 : List (List ℕ) := case4MTree_36_42 ++ case4MTree_42_49
private theorem case4MTree_36_49_len : case4MTree_36_49.length = 392 := by simp only [case4MTree_36_49, List.length_append, case4MTree_36_42_len, case4MTree_42_49_len]
private def case4MTree_24_49 : List (List ℕ) := case4MTree_24_36 ++ case4MTree_36_49
private theorem case4MTree_24_49_len : case4MTree_24_49.length = 783 := by simp only [case4MTree_24_49, List.length_append, case4MTree_24_36_len, case4MTree_36_49_len]
private def case4MTree_0_49 : List (List ℕ) := case4MTree_0_24 ++ case4MTree_24_49
private theorem case4MTree_0_49_len : case4MTree_0_49.length = 1664 := by simp only [case4MTree_0_49, List.length_append, case4MTree_0_24_len, case4MTree_24_49_len]

private abbrev case4MRows : List (List ℕ) := case4MTree_0_49
private theorem case4MRows_length : case4MRows.length = 1664 := case4MTree_0_49_len

private theorem case4MTree_1_3_nb (i : ℕ) (h1 : 45 ≤ i) (h2 : i < 135) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 90 then case4NBound_c1 i h1 h else case4NBound_c2 i (by omega) h2

private theorem case4MTree_1_3_mb (i : ℕ) (h1 : 45 ≤ i) (h2 : i < 135) :
    case4MTree_1_3.getD (i - 45) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_1_3
  by_cases h : i < 90
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_1_len]; omega)]; exact case4MRow_bind_c1 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_1_len]; omega), case4MRows_1_len, Nat.sub_sub]
    simpa [show 45 + (90 - 45) = 90 by omega] using case4MRow_bind_c2 i (by omega) h2

private theorem case4MTree_1_3_rk (i : ℕ) (h1 : 45 ≤ i) (h2 : i < 135) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_1_3.getD (i - 45) []) case4NPacked) = true := by
  unfold case4MTree_1_3
  by_cases h : i < 90
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_1_len]; omega)]; exact case4Row_ok_c1 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_1_len]; omega), case4MRows_1_len, Nat.sub_sub]
    simpa [show 45 + (90 - 45) = 90 by omega] using case4Row_ok_c2 i (by omega) h2

private theorem case4MTree_0_3_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 135) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 45 then case4NBound_c0 i h1 h else case4MTree_1_3_nb i (by omega) h2

private theorem case4MTree_0_3_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 135) :
    case4MTree_0_3.getD (i - 0) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_0_3
  by_cases h : i < 45
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_0_len]; omega)]; exact case4MRow_bind_c0 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_0_len]; omega), case4MRows_0_len, Nat.sub_sub]
    simpa [show 0 + (45 - 0) = 45 by omega] using case4MTree_1_3_mb i (by omega) h2

private theorem case4MTree_0_3_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 135) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_0_3.getD (i - 0) []) case4NPacked) = true := by
  unfold case4MTree_0_3
  by_cases h : i < 45
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_0_len]; omega)]; exact case4Row_ok_c0 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_0_len]; omega), case4MRows_0_len, Nat.sub_sub]
    simpa [show 0 + (45 - 0) = 45 by omega] using case4MTree_1_3_rk i (by omega) h2

private theorem case4MTree_4_6_nb (i : ℕ) (h1 : 180 ≤ i) (h2 : i < 270) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 225 then case4NBound_c4 i h1 h else case4NBound_c5 i (by omega) h2

private theorem case4MTree_4_6_mb (i : ℕ) (h1 : 180 ≤ i) (h2 : i < 270) :
    case4MTree_4_6.getD (i - 180) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_4_6
  by_cases h : i < 225
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_4_len]; omega)]; exact case4MRow_bind_c4 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_4_len]; omega), case4MRows_4_len, Nat.sub_sub]
    simpa [show 180 + (225 - 180) = 225 by omega] using case4MRow_bind_c5 i (by omega) h2

private theorem case4MTree_4_6_rk (i : ℕ) (h1 : 180 ≤ i) (h2 : i < 270) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_4_6.getD (i - 180) []) case4NPacked) = true := by
  unfold case4MTree_4_6
  by_cases h : i < 225
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_4_len]; omega)]; exact case4Row_ok_c4 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_4_len]; omega), case4MRows_4_len, Nat.sub_sub]
    simpa [show 180 + (225 - 180) = 225 by omega] using case4Row_ok_c5 i (by omega) h2

private theorem case4MTree_3_6_nb (i : ℕ) (h1 : 135 ≤ i) (h2 : i < 270) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 180 then case4NBound_c3 i h1 h else case4MTree_4_6_nb i (by omega) h2

private theorem case4MTree_3_6_mb (i : ℕ) (h1 : 135 ≤ i) (h2 : i < 270) :
    case4MTree_3_6.getD (i - 135) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_3_6
  by_cases h : i < 180
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_3_len]; omega)]; exact case4MRow_bind_c3 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_3_len]; omega), case4MRows_3_len, Nat.sub_sub]
    simpa [show 135 + (180 - 135) = 180 by omega] using case4MTree_4_6_mb i (by omega) h2

private theorem case4MTree_3_6_rk (i : ℕ) (h1 : 135 ≤ i) (h2 : i < 270) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_3_6.getD (i - 135) []) case4NPacked) = true := by
  unfold case4MTree_3_6
  by_cases h : i < 180
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_3_len]; omega)]; exact case4Row_ok_c3 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_3_len]; omega), case4MRows_3_len, Nat.sub_sub]
    simpa [show 135 + (180 - 135) = 180 by omega] using case4MTree_4_6_rk i (by omega) h2

private theorem case4MTree_0_6_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 270) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 135 then case4MTree_0_3_nb i h1 h else case4MTree_3_6_nb i (by omega) h2

private theorem case4MTree_0_6_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 270) :
    case4MTree_0_6.getD (i - 0) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_0_6
  by_cases h : i < 135
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_0_3_len]; omega)]; exact case4MTree_0_3_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_0_3_len]; omega), case4MTree_0_3_len, Nat.sub_sub]
    simpa [show 0 + (135 - 0) = 135 by omega] using case4MTree_3_6_mb i (by omega) h2

private theorem case4MTree_0_6_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 270) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_0_6.getD (i - 0) []) case4NPacked) = true := by
  unfold case4MTree_0_6
  by_cases h : i < 135
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_0_3_len]; omega)]; exact case4MTree_0_3_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_0_3_len]; omega), case4MTree_0_3_len, Nat.sub_sub]
    simpa [show 0 + (135 - 0) = 135 by omega] using case4MTree_3_6_rk i (by omega) h2

private theorem case4MTree_7_9_nb (i : ℕ) (h1 : 315 ≤ i) (h2 : i < 405) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 360 then case4NBound_c7 i h1 h else case4NBound_c8 i (by omega) h2

private theorem case4MTree_7_9_mb (i : ℕ) (h1 : 315 ≤ i) (h2 : i < 405) :
    case4MTree_7_9.getD (i - 315) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_7_9
  by_cases h : i < 360
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_7_len]; omega)]; exact case4MRow_bind_c7 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_7_len]; omega), case4MRows_7_len, Nat.sub_sub]
    simpa [show 315 + (360 - 315) = 360 by omega] using case4MRow_bind_c8 i (by omega) h2

private theorem case4MTree_7_9_rk (i : ℕ) (h1 : 315 ≤ i) (h2 : i < 405) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_7_9.getD (i - 315) []) case4NPacked) = true := by
  unfold case4MTree_7_9
  by_cases h : i < 360
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_7_len]; omega)]; exact case4Row_ok_c7 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_7_len]; omega), case4MRows_7_len, Nat.sub_sub]
    simpa [show 315 + (360 - 315) = 360 by omega] using case4Row_ok_c8 i (by omega) h2

private theorem case4MTree_6_9_nb (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 405) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 315 then case4NBound_c6 i h1 h else case4MTree_7_9_nb i (by omega) h2

private theorem case4MTree_6_9_mb (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 405) :
    case4MTree_6_9.getD (i - 270) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_6_9
  by_cases h : i < 315
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_6_len]; omega)]; exact case4MRow_bind_c6 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_6_len]; omega), case4MRows_6_len, Nat.sub_sub]
    simpa [show 270 + (315 - 270) = 315 by omega] using case4MTree_7_9_mb i (by omega) h2

private theorem case4MTree_6_9_rk (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 405) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_6_9.getD (i - 270) []) case4NPacked) = true := by
  unfold case4MTree_6_9
  by_cases h : i < 315
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_6_len]; omega)]; exact case4Row_ok_c6 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_6_len]; omega), case4MRows_6_len, Nat.sub_sub]
    simpa [show 270 + (315 - 270) = 315 by omega] using case4MTree_7_9_rk i (by omega) h2

private theorem case4MTree_10_12_nb (i : ℕ) (h1 : 437 ≤ i) (h2 : i < 482) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 460 then case4NBound_c10 i h1 h else case4NBound_c11 i (by omega) h2

private theorem case4MTree_10_12_mb (i : ℕ) (h1 : 437 ≤ i) (h2 : i < 482) :
    case4MTree_10_12.getD (i - 437) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_10_12
  by_cases h : i < 460
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_10_len]; omega)]; exact case4MRow_bind_c10 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_10_len]; omega), case4MRows_10_len, Nat.sub_sub]
    simpa [show 437 + (460 - 437) = 460 by omega] using case4MRow_bind_c11 i (by omega) h2

private theorem case4MTree_10_12_rk (i : ℕ) (h1 : 437 ≤ i) (h2 : i < 482) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_10_12.getD (i - 437) []) case4NPacked) = true := by
  unfold case4MTree_10_12
  by_cases h : i < 460
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_10_len]; omega)]; exact case4Row_ok_c10 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_10_len]; omega), case4MRows_10_len, Nat.sub_sub]
    simpa [show 437 + (460 - 437) = 460 by omega] using case4Row_ok_c11 i (by omega) h2

private theorem case4MTree_9_12_nb (i : ℕ) (h1 : 405 ≤ i) (h2 : i < 482) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 437 then case4NBound_c9 i h1 h else case4MTree_10_12_nb i (by omega) h2

private theorem case4MTree_9_12_mb (i : ℕ) (h1 : 405 ≤ i) (h2 : i < 482) :
    case4MTree_9_12.getD (i - 405) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_9_12
  by_cases h : i < 437
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_9_len]; omega)]; exact case4MRow_bind_c9 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_9_len]; omega), case4MRows_9_len, Nat.sub_sub]
    simpa [show 405 + (437 - 405) = 437 by omega] using case4MTree_10_12_mb i (by omega) h2

private theorem case4MTree_9_12_rk (i : ℕ) (h1 : 405 ≤ i) (h2 : i < 482) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_9_12.getD (i - 405) []) case4NPacked) = true := by
  unfold case4MTree_9_12
  by_cases h : i < 437
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_9_len]; omega)]; exact case4Row_ok_c9 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_9_len]; omega), case4MRows_9_len, Nat.sub_sub]
    simpa [show 405 + (437 - 405) = 437 by omega] using case4MTree_10_12_rk i (by omega) h2

private theorem case4MTree_6_12_nb (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 482) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 405 then case4MTree_6_9_nb i h1 h else case4MTree_9_12_nb i (by omega) h2

private theorem case4MTree_6_12_mb (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 482) :
    case4MTree_6_12.getD (i - 270) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_6_12
  by_cases h : i < 405
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_6_9_len]; omega)]; exact case4MTree_6_9_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_6_9_len]; omega), case4MTree_6_9_len, Nat.sub_sub]
    simpa [show 270 + (405 - 270) = 405 by omega] using case4MTree_9_12_mb i (by omega) h2

private theorem case4MTree_6_12_rk (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 482) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_6_12.getD (i - 270) []) case4NPacked) = true := by
  unfold case4MTree_6_12
  by_cases h : i < 405
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_6_9_len]; omega)]; exact case4MTree_6_9_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_6_9_len]; omega), case4MTree_6_9_len, Nat.sub_sub]
    simpa [show 270 + (405 - 270) = 405 by omega] using case4MTree_9_12_rk i (by omega) h2

private theorem case4MTree_0_12_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 482) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 270 then case4MTree_0_6_nb i h1 h else case4MTree_6_12_nb i (by omega) h2

private theorem case4MTree_0_12_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 482) :
    case4MTree_0_12.getD (i - 0) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_0_12
  by_cases h : i < 270
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_0_6_len]; omega)]; exact case4MTree_0_6_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_0_6_len]; omega), case4MTree_0_6_len, Nat.sub_sub]
    simpa [show 0 + (270 - 0) = 270 by omega] using case4MTree_6_12_mb i (by omega) h2

private theorem case4MTree_0_12_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 482) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_0_12.getD (i - 0) []) case4NPacked) = true := by
  unfold case4MTree_0_12
  by_cases h : i < 270
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_0_6_len]; omega)]; exact case4MTree_0_6_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_0_6_len]; omega), case4MTree_0_6_len, Nat.sub_sub]
    simpa [show 0 + (270 - 0) = 270 by omega] using case4MTree_6_12_rk i (by omega) h2

private theorem case4MTree_13_15_nb (i : ℕ) (h1 : 527 ≤ i) (h2 : i < 601) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 572 then case4NBound_c13 i h1 h else case4NBound_c14 i (by omega) h2

private theorem case4MTree_13_15_mb (i : ℕ) (h1 : 527 ≤ i) (h2 : i < 601) :
    case4MTree_13_15.getD (i - 527) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_13_15
  by_cases h : i < 572
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_13_len]; omega)]; exact case4MRow_bind_c13 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_13_len]; omega), case4MRows_13_len, Nat.sub_sub]
    simpa [show 527 + (572 - 527) = 572 by omega] using case4MRow_bind_c14 i (by omega) h2

private theorem case4MTree_13_15_rk (i : ℕ) (h1 : 527 ≤ i) (h2 : i < 601) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_13_15.getD (i - 527) []) case4NPacked) = true := by
  unfold case4MTree_13_15
  by_cases h : i < 572
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_13_len]; omega)]; exact case4Row_ok_c13 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_13_len]; omega), case4MRows_13_len, Nat.sub_sub]
    simpa [show 527 + (572 - 527) = 572 by omega] using case4Row_ok_c14 i (by omega) h2

private theorem case4MTree_12_15_nb (i : ℕ) (h1 : 482 ≤ i) (h2 : i < 601) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 527 then case4NBound_c12 i h1 h else case4MTree_13_15_nb i (by omega) h2

private theorem case4MTree_12_15_mb (i : ℕ) (h1 : 482 ≤ i) (h2 : i < 601) :
    case4MTree_12_15.getD (i - 482) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_12_15
  by_cases h : i < 527
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_12_len]; omega)]; exact case4MRow_bind_c12 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_12_len]; omega), case4MRows_12_len, Nat.sub_sub]
    simpa [show 482 + (527 - 482) = 527 by omega] using case4MTree_13_15_mb i (by omega) h2

private theorem case4MTree_12_15_rk (i : ℕ) (h1 : 482 ≤ i) (h2 : i < 601) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_12_15.getD (i - 482) []) case4NPacked) = true := by
  unfold case4MTree_12_15
  by_cases h : i < 527
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_12_len]; omega)]; exact case4Row_ok_c12 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_12_len]; omega), case4MRows_12_len, Nat.sub_sub]
    simpa [show 482 + (527 - 482) = 527 by omega] using case4MTree_13_15_rk i (by omega) h2

private theorem case4MTree_16_18_nb (i : ℕ) (h1 : 624 ≤ i) (h2 : i < 711) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 669 then case4NBound_c16 i h1 h else case4NBound_c17 i (by omega) h2

private theorem case4MTree_16_18_mb (i : ℕ) (h1 : 624 ≤ i) (h2 : i < 711) :
    case4MTree_16_18.getD (i - 624) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_16_18
  by_cases h : i < 669
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_16_len]; omega)]; exact case4MRow_bind_c16 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_16_len]; omega), case4MRows_16_len, Nat.sub_sub]
    simpa [show 624 + (669 - 624) = 669 by omega] using case4MRow_bind_c17 i (by omega) h2

private theorem case4MTree_16_18_rk (i : ℕ) (h1 : 624 ≤ i) (h2 : i < 711) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_16_18.getD (i - 624) []) case4NPacked) = true := by
  unfold case4MTree_16_18
  by_cases h : i < 669
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_16_len]; omega)]; exact case4Row_ok_c16 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_16_len]; omega), case4MRows_16_len, Nat.sub_sub]
    simpa [show 624 + (669 - 624) = 669 by omega] using case4Row_ok_c17 i (by omega) h2

private theorem case4MTree_15_18_nb (i : ℕ) (h1 : 601 ≤ i) (h2 : i < 711) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 624 then case4NBound_c15 i h1 h else case4MTree_16_18_nb i (by omega) h2

private theorem case4MTree_15_18_mb (i : ℕ) (h1 : 601 ≤ i) (h2 : i < 711) :
    case4MTree_15_18.getD (i - 601) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_15_18
  by_cases h : i < 624
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_15_len]; omega)]; exact case4MRow_bind_c15 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_15_len]; omega), case4MRows_15_len, Nat.sub_sub]
    simpa [show 601 + (624 - 601) = 624 by omega] using case4MTree_16_18_mb i (by omega) h2

private theorem case4MTree_15_18_rk (i : ℕ) (h1 : 601 ≤ i) (h2 : i < 711) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_15_18.getD (i - 601) []) case4NPacked) = true := by
  unfold case4MTree_15_18
  by_cases h : i < 624
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_15_len]; omega)]; exact case4Row_ok_c15 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_15_len]; omega), case4MRows_15_len, Nat.sub_sub]
    simpa [show 601 + (624 - 601) = 624 by omega] using case4MTree_16_18_rk i (by omega) h2

private theorem case4MTree_12_18_nb (i : ℕ) (h1 : 482 ≤ i) (h2 : i < 711) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 601 then case4MTree_12_15_nb i h1 h else case4MTree_15_18_nb i (by omega) h2

private theorem case4MTree_12_18_mb (i : ℕ) (h1 : 482 ≤ i) (h2 : i < 711) :
    case4MTree_12_18.getD (i - 482) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_12_18
  by_cases h : i < 601
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_12_15_len]; omega)]; exact case4MTree_12_15_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_12_15_len]; omega), case4MTree_12_15_len, Nat.sub_sub]
    simpa [show 482 + (601 - 482) = 601 by omega] using case4MTree_15_18_mb i (by omega) h2

private theorem case4MTree_12_18_rk (i : ℕ) (h1 : 482 ≤ i) (h2 : i < 711) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_12_18.getD (i - 482) []) case4NPacked) = true := by
  unfold case4MTree_12_18
  by_cases h : i < 601
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_12_15_len]; omega)]; exact case4MTree_12_15_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_12_15_len]; omega), case4MTree_12_15_len, Nat.sub_sub]
    simpa [show 482 + (601 - 482) = 601 by omega] using case4MTree_15_18_rk i (by omega) h2

private theorem case4MTree_19_21_nb (i : ℕ) (h1 : 734 ≤ i) (h2 : i < 794) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 756 then case4NBound_c19 i h1 h else case4NBound_c20 i (by omega) h2

private theorem case4MTree_19_21_mb (i : ℕ) (h1 : 734 ≤ i) (h2 : i < 794) :
    case4MTree_19_21.getD (i - 734) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_19_21
  by_cases h : i < 756
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_19_len]; omega)]; exact case4MRow_bind_c19 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_19_len]; omega), case4MRows_19_len, Nat.sub_sub]
    simpa [show 734 + (756 - 734) = 756 by omega] using case4MRow_bind_c20 i (by omega) h2

private theorem case4MTree_19_21_rk (i : ℕ) (h1 : 734 ≤ i) (h2 : i < 794) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_19_21.getD (i - 734) []) case4NPacked) = true := by
  unfold case4MTree_19_21
  by_cases h : i < 756
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_19_len]; omega)]; exact case4Row_ok_c19 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_19_len]; omega), case4MRows_19_len, Nat.sub_sub]
    simpa [show 734 + (756 - 734) = 756 by omega] using case4Row_ok_c20 i (by omega) h2

private theorem case4MTree_18_21_nb (i : ℕ) (h1 : 711 ≤ i) (h2 : i < 794) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 734 then case4NBound_c18 i h1 h else case4MTree_19_21_nb i (by omega) h2

private theorem case4MTree_18_21_mb (i : ℕ) (h1 : 711 ≤ i) (h2 : i < 794) :
    case4MTree_18_21.getD (i - 711) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_18_21
  by_cases h : i < 734
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_18_len]; omega)]; exact case4MRow_bind_c18 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_18_len]; omega), case4MRows_18_len, Nat.sub_sub]
    simpa [show 711 + (734 - 711) = 734 by omega] using case4MTree_19_21_mb i (by omega) h2

private theorem case4MTree_18_21_rk (i : ℕ) (h1 : 711 ≤ i) (h2 : i < 794) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_18_21.getD (i - 711) []) case4NPacked) = true := by
  unfold case4MTree_18_21
  by_cases h : i < 734
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_18_len]; omega)]; exact case4Row_ok_c18 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_18_len]; omega), case4MRows_18_len, Nat.sub_sub]
    simpa [show 711 + (734 - 711) = 734 by omega] using case4MTree_19_21_rk i (by omega) h2

private theorem case4MTree_22_24_nb (i : ℕ) (h1 : 820 ≤ i) (h2 : i < 881) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 855 then case4NBound_c22 i h1 h else case4NBound_c23 i (by omega) h2

private theorem case4MTree_22_24_mb (i : ℕ) (h1 : 820 ≤ i) (h2 : i < 881) :
    case4MTree_22_24.getD (i - 820) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_22_24
  by_cases h : i < 855
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_22_len]; omega)]; exact case4MRow_bind_c22 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_22_len]; omega), case4MRows_22_len, Nat.sub_sub]
    simpa [show 820 + (855 - 820) = 855 by omega] using case4MRow_bind_c23 i (by omega) h2

private theorem case4MTree_22_24_rk (i : ℕ) (h1 : 820 ≤ i) (h2 : i < 881) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_22_24.getD (i - 820) []) case4NPacked) = true := by
  unfold case4MTree_22_24
  by_cases h : i < 855
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_22_len]; omega)]; exact case4Row_ok_c22 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_22_len]; omega), case4MRows_22_len, Nat.sub_sub]
    simpa [show 820 + (855 - 820) = 855 by omega] using case4Row_ok_c23 i (by omega) h2

private theorem case4MTree_21_24_nb (i : ℕ) (h1 : 794 ≤ i) (h2 : i < 881) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 820 then case4NBound_c21 i h1 h else case4MTree_22_24_nb i (by omega) h2

private theorem case4MTree_21_24_mb (i : ℕ) (h1 : 794 ≤ i) (h2 : i < 881) :
    case4MTree_21_24.getD (i - 794) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_21_24
  by_cases h : i < 820
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_21_len]; omega)]; exact case4MRow_bind_c21 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_21_len]; omega), case4MRows_21_len, Nat.sub_sub]
    simpa [show 794 + (820 - 794) = 820 by omega] using case4MTree_22_24_mb i (by omega) h2

private theorem case4MTree_21_24_rk (i : ℕ) (h1 : 794 ≤ i) (h2 : i < 881) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_21_24.getD (i - 794) []) case4NPacked) = true := by
  unfold case4MTree_21_24
  by_cases h : i < 820
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_21_len]; omega)]; exact case4Row_ok_c21 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_21_len]; omega), case4MRows_21_len, Nat.sub_sub]
    simpa [show 794 + (820 - 794) = 820 by omega] using case4MTree_22_24_rk i (by omega) h2

private theorem case4MTree_18_24_nb (i : ℕ) (h1 : 711 ≤ i) (h2 : i < 881) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 794 then case4MTree_18_21_nb i h1 h else case4MTree_21_24_nb i (by omega) h2

private theorem case4MTree_18_24_mb (i : ℕ) (h1 : 711 ≤ i) (h2 : i < 881) :
    case4MTree_18_24.getD (i - 711) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_18_24
  by_cases h : i < 794
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_18_21_len]; omega)]; exact case4MTree_18_21_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_18_21_len]; omega), case4MTree_18_21_len, Nat.sub_sub]
    simpa [show 711 + (794 - 711) = 794 by omega] using case4MTree_21_24_mb i (by omega) h2

private theorem case4MTree_18_24_rk (i : ℕ) (h1 : 711 ≤ i) (h2 : i < 881) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_18_24.getD (i - 711) []) case4NPacked) = true := by
  unfold case4MTree_18_24
  by_cases h : i < 794
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_18_21_len]; omega)]; exact case4MTree_18_21_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_18_21_len]; omega), case4MTree_18_21_len, Nat.sub_sub]
    simpa [show 711 + (794 - 711) = 794 by omega] using case4MTree_21_24_rk i (by omega) h2

private theorem case4MTree_12_24_nb (i : ℕ) (h1 : 482 ≤ i) (h2 : i < 881) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 711 then case4MTree_12_18_nb i h1 h else case4MTree_18_24_nb i (by omega) h2

private theorem case4MTree_12_24_mb (i : ℕ) (h1 : 482 ≤ i) (h2 : i < 881) :
    case4MTree_12_24.getD (i - 482) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_12_24
  by_cases h : i < 711
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_12_18_len]; omega)]; exact case4MTree_12_18_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_12_18_len]; omega), case4MTree_12_18_len, Nat.sub_sub]
    simpa [show 482 + (711 - 482) = 711 by omega] using case4MTree_18_24_mb i (by omega) h2

private theorem case4MTree_12_24_rk (i : ℕ) (h1 : 482 ≤ i) (h2 : i < 881) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_12_24.getD (i - 482) []) case4NPacked) = true := by
  unfold case4MTree_12_24
  by_cases h : i < 711
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_12_18_len]; omega)]; exact case4MTree_12_18_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_12_18_len]; omega), case4MTree_12_18_len, Nat.sub_sub]
    simpa [show 482 + (711 - 482) = 711 by omega] using case4MTree_18_24_rk i (by omega) h2

private theorem case4MTree_0_24_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 881) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 482 then case4MTree_0_12_nb i h1 h else case4MTree_12_24_nb i (by omega) h2

private theorem case4MTree_0_24_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 881) :
    case4MTree_0_24.getD (i - 0) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_0_24
  by_cases h : i < 482
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_0_12_len]; omega)]; exact case4MTree_0_12_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_0_12_len]; omega), case4MTree_0_12_len, Nat.sub_sub]
    simpa [show 0 + (482 - 0) = 482 by omega] using case4MTree_12_24_mb i (by omega) h2

private theorem case4MTree_0_24_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 881) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_0_24.getD (i - 0) []) case4NPacked) = true := by
  unfold case4MTree_0_24
  by_cases h : i < 482
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_0_12_len]; omega)]; exact case4MTree_0_12_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_0_12_len]; omega), case4MTree_0_12_len, Nat.sub_sub]
    simpa [show 0 + (482 - 0) = 482 by omega] using case4MTree_12_24_rk i (by omega) h2

private theorem case4MTree_25_27_nb (i : ℕ) (h1 : 914 ≤ i) (h2 : i < 978) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 947 then case4NBound_c25 i h1 h else case4NBound_c26 i (by omega) h2

private theorem case4MTree_25_27_mb (i : ℕ) (h1 : 914 ≤ i) (h2 : i < 978) :
    case4MTree_25_27.getD (i - 914) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_25_27
  by_cases h : i < 947
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_25_len]; omega)]; exact case4MRow_bind_c25 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_25_len]; omega), case4MRows_25_len, Nat.sub_sub]
    simpa [show 914 + (947 - 914) = 947 by omega] using case4MRow_bind_c26 i (by omega) h2

private theorem case4MTree_25_27_rk (i : ℕ) (h1 : 914 ≤ i) (h2 : i < 978) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_25_27.getD (i - 914) []) case4NPacked) = true := by
  unfold case4MTree_25_27
  by_cases h : i < 947
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_25_len]; omega)]; exact case4Row_ok_c25 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_25_len]; omega), case4MRows_25_len, Nat.sub_sub]
    simpa [show 914 + (947 - 914) = 947 by omega] using case4Row_ok_c26 i (by omega) h2

private theorem case4MTree_24_27_nb (i : ℕ) (h1 : 881 ≤ i) (h2 : i < 978) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 914 then case4NBound_c24 i h1 h else case4MTree_25_27_nb i (by omega) h2

private theorem case4MTree_24_27_mb (i : ℕ) (h1 : 881 ≤ i) (h2 : i < 978) :
    case4MTree_24_27.getD (i - 881) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_24_27
  by_cases h : i < 914
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_24_len]; omega)]; exact case4MRow_bind_c24 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_24_len]; omega), case4MRows_24_len, Nat.sub_sub]
    simpa [show 881 + (914 - 881) = 914 by omega] using case4MTree_25_27_mb i (by omega) h2

private theorem case4MTree_24_27_rk (i : ℕ) (h1 : 881 ≤ i) (h2 : i < 978) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_24_27.getD (i - 881) []) case4NPacked) = true := by
  unfold case4MTree_24_27
  by_cases h : i < 914
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_24_len]; omega)]; exact case4Row_ok_c24 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_24_len]; omega), case4MRows_24_len, Nat.sub_sub]
    simpa [show 881 + (914 - 881) = 914 by omega] using case4MTree_25_27_rk i (by omega) h2

private theorem case4MTree_28_30_nb (i : ℕ) (h1 : 1014 ≤ i) (h2 : i < 1088) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 1059 then case4NBound_c28 i h1 h else case4NBound_c29 i (by omega) h2

private theorem case4MTree_28_30_mb (i : ℕ) (h1 : 1014 ≤ i) (h2 : i < 1088) :
    case4MTree_28_30.getD (i - 1014) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_28_30
  by_cases h : i < 1059
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_28_len]; omega)]; exact case4MRow_bind_c28 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_28_len]; omega), case4MRows_28_len, Nat.sub_sub]
    simpa [show 1014 + (1059 - 1014) = 1059 by omega] using case4MRow_bind_c29 i (by omega) h2

private theorem case4MTree_28_30_rk (i : ℕ) (h1 : 1014 ≤ i) (h2 : i < 1088) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_28_30.getD (i - 1014) []) case4NPacked) = true := by
  unfold case4MTree_28_30
  by_cases h : i < 1059
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_28_len]; omega)]; exact case4Row_ok_c28 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_28_len]; omega), case4MRows_28_len, Nat.sub_sub]
    simpa [show 1014 + (1059 - 1014) = 1059 by omega] using case4Row_ok_c29 i (by omega) h2

private theorem case4MTree_27_30_nb (i : ℕ) (h1 : 978 ≤ i) (h2 : i < 1088) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 1014 then case4NBound_c27 i h1 h else case4MTree_28_30_nb i (by omega) h2

private theorem case4MTree_27_30_mb (i : ℕ) (h1 : 978 ≤ i) (h2 : i < 1088) :
    case4MTree_27_30.getD (i - 978) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_27_30
  by_cases h : i < 1014
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_27_len]; omega)]; exact case4MRow_bind_c27 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_27_len]; omega), case4MRows_27_len, Nat.sub_sub]
    simpa [show 978 + (1014 - 978) = 1014 by omega] using case4MTree_28_30_mb i (by omega) h2

private theorem case4MTree_27_30_rk (i : ℕ) (h1 : 978 ≤ i) (h2 : i < 1088) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_27_30.getD (i - 978) []) case4NPacked) = true := by
  unfold case4MTree_27_30
  by_cases h : i < 1014
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_27_len]; omega)]; exact case4Row_ok_c27 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_27_len]; omega), case4MRows_27_len, Nat.sub_sub]
    simpa [show 978 + (1014 - 978) = 1014 by omega] using case4MTree_28_30_rk i (by omega) h2

private theorem case4MTree_24_30_nb (i : ℕ) (h1 : 881 ≤ i) (h2 : i < 1088) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 978 then case4MTree_24_27_nb i h1 h else case4MTree_27_30_nb i (by omega) h2

private theorem case4MTree_24_30_mb (i : ℕ) (h1 : 881 ≤ i) (h2 : i < 1088) :
    case4MTree_24_30.getD (i - 881) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_24_30
  by_cases h : i < 978
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_24_27_len]; omega)]; exact case4MTree_24_27_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_24_27_len]; omega), case4MTree_24_27_len, Nat.sub_sub]
    simpa [show 881 + (978 - 881) = 978 by omega] using case4MTree_27_30_mb i (by omega) h2

private theorem case4MTree_24_30_rk (i : ℕ) (h1 : 881 ≤ i) (h2 : i < 1088) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_24_30.getD (i - 881) []) case4NPacked) = true := by
  unfold case4MTree_24_30
  by_cases h : i < 978
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_24_27_len]; omega)]; exact case4MTree_24_27_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_24_27_len]; omega), case4MTree_24_27_len, Nat.sub_sub]
    simpa [show 881 + (978 - 881) = 978 by omega] using case4MTree_27_30_rk i (by omega) h2

private theorem case4MTree_31_33_nb (i : ℕ) (h1 : 1110 ≤ i) (h2 : i < 1176) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 1131 then case4NBound_c31 i h1 h else case4NBound_c32 i (by omega) h2

private theorem case4MTree_31_33_mb (i : ℕ) (h1 : 1110 ≤ i) (h2 : i < 1176) :
    case4MTree_31_33.getD (i - 1110) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_31_33
  by_cases h : i < 1131
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_31_len]; omega)]; exact case4MRow_bind_c31 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_31_len]; omega), case4MRows_31_len, Nat.sub_sub]
    simpa [show 1110 + (1131 - 1110) = 1131 by omega] using case4MRow_bind_c32 i (by omega) h2

private theorem case4MTree_31_33_rk (i : ℕ) (h1 : 1110 ≤ i) (h2 : i < 1176) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_31_33.getD (i - 1110) []) case4NPacked) = true := by
  unfold case4MTree_31_33
  by_cases h : i < 1131
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_31_len]; omega)]; exact case4Row_ok_c31 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_31_len]; omega), case4MRows_31_len, Nat.sub_sub]
    simpa [show 1110 + (1131 - 1110) = 1131 by omega] using case4Row_ok_c32 i (by omega) h2

private theorem case4MTree_30_33_nb (i : ℕ) (h1 : 1088 ≤ i) (h2 : i < 1176) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 1110 then case4NBound_c30 i h1 h else case4MTree_31_33_nb i (by omega) h2

private theorem case4MTree_30_33_mb (i : ℕ) (h1 : 1088 ≤ i) (h2 : i < 1176) :
    case4MTree_30_33.getD (i - 1088) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_30_33
  by_cases h : i < 1110
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_30_len]; omega)]; exact case4MRow_bind_c30 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_30_len]; omega), case4MRows_30_len, Nat.sub_sub]
    simpa [show 1088 + (1110 - 1088) = 1110 by omega] using case4MTree_31_33_mb i (by omega) h2

private theorem case4MTree_30_33_rk (i : ℕ) (h1 : 1088 ≤ i) (h2 : i < 1176) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_30_33.getD (i - 1088) []) case4NPacked) = true := by
  unfold case4MTree_30_33
  by_cases h : i < 1110
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_30_len]; omega)]; exact case4Row_ok_c30 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_30_len]; omega), case4MRows_30_len, Nat.sub_sub]
    simpa [show 1088 + (1110 - 1088) = 1110 by omega] using case4MTree_31_33_rk i (by omega) h2

private theorem case4MTree_34_36_nb (i : ℕ) (h1 : 1221 ≤ i) (h2 : i < 1272) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 1249 then case4NBound_c34 i h1 h else case4NBound_c35 i (by omega) h2

private theorem case4MTree_34_36_mb (i : ℕ) (h1 : 1221 ≤ i) (h2 : i < 1272) :
    case4MTree_34_36.getD (i - 1221) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_34_36
  by_cases h : i < 1249
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_34_len]; omega)]; exact case4MRow_bind_c34 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_34_len]; omega), case4MRows_34_len, Nat.sub_sub]
    simpa [show 1221 + (1249 - 1221) = 1249 by omega] using case4MRow_bind_c35 i (by omega) h2

private theorem case4MTree_34_36_rk (i : ℕ) (h1 : 1221 ≤ i) (h2 : i < 1272) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_34_36.getD (i - 1221) []) case4NPacked) = true := by
  unfold case4MTree_34_36
  by_cases h : i < 1249
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_34_len]; omega)]; exact case4Row_ok_c34 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_34_len]; omega), case4MRows_34_len, Nat.sub_sub]
    simpa [show 1221 + (1249 - 1221) = 1249 by omega] using case4Row_ok_c35 i (by omega) h2

private theorem case4MTree_33_36_nb (i : ℕ) (h1 : 1176 ≤ i) (h2 : i < 1272) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 1221 then case4NBound_c33 i h1 h else case4MTree_34_36_nb i (by omega) h2

private theorem case4MTree_33_36_mb (i : ℕ) (h1 : 1176 ≤ i) (h2 : i < 1272) :
    case4MTree_33_36.getD (i - 1176) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_33_36
  by_cases h : i < 1221
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_33_len]; omega)]; exact case4MRow_bind_c33 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_33_len]; omega), case4MRows_33_len, Nat.sub_sub]
    simpa [show 1176 + (1221 - 1176) = 1221 by omega] using case4MTree_34_36_mb i (by omega) h2

private theorem case4MTree_33_36_rk (i : ℕ) (h1 : 1176 ≤ i) (h2 : i < 1272) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_33_36.getD (i - 1176) []) case4NPacked) = true := by
  unfold case4MTree_33_36
  by_cases h : i < 1221
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_33_len]; omega)]; exact case4Row_ok_c33 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_33_len]; omega), case4MRows_33_len, Nat.sub_sub]
    simpa [show 1176 + (1221 - 1176) = 1221 by omega] using case4MTree_34_36_rk i (by omega) h2

private theorem case4MTree_30_36_nb (i : ℕ) (h1 : 1088 ≤ i) (h2 : i < 1272) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 1176 then case4MTree_30_33_nb i h1 h else case4MTree_33_36_nb i (by omega) h2

private theorem case4MTree_30_36_mb (i : ℕ) (h1 : 1088 ≤ i) (h2 : i < 1272) :
    case4MTree_30_36.getD (i - 1088) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_30_36
  by_cases h : i < 1176
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_30_33_len]; omega)]; exact case4MTree_30_33_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_30_33_len]; omega), case4MTree_30_33_len, Nat.sub_sub]
    simpa [show 1088 + (1176 - 1088) = 1176 by omega] using case4MTree_33_36_mb i (by omega) h2

private theorem case4MTree_30_36_rk (i : ℕ) (h1 : 1088 ≤ i) (h2 : i < 1272) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_30_36.getD (i - 1088) []) case4NPacked) = true := by
  unfold case4MTree_30_36
  by_cases h : i < 1176
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_30_33_len]; omega)]; exact case4MTree_30_33_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_30_33_len]; omega), case4MTree_30_33_len, Nat.sub_sub]
    simpa [show 1088 + (1176 - 1088) = 1176 by omega] using case4MTree_33_36_rk i (by omega) h2

private theorem case4MTree_24_36_nb (i : ℕ) (h1 : 881 ≤ i) (h2 : i < 1272) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 1088 then case4MTree_24_30_nb i h1 h else case4MTree_30_36_nb i (by omega) h2

private theorem case4MTree_24_36_mb (i : ℕ) (h1 : 881 ≤ i) (h2 : i < 1272) :
    case4MTree_24_36.getD (i - 881) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_24_36
  by_cases h : i < 1088
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_24_30_len]; omega)]; exact case4MTree_24_30_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_24_30_len]; omega), case4MTree_24_30_len, Nat.sub_sub]
    simpa [show 881 + (1088 - 881) = 1088 by omega] using case4MTree_30_36_mb i (by omega) h2

private theorem case4MTree_24_36_rk (i : ℕ) (h1 : 881 ≤ i) (h2 : i < 1272) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_24_36.getD (i - 881) []) case4NPacked) = true := by
  unfold case4MTree_24_36
  by_cases h : i < 1088
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_24_30_len]; omega)]; exact case4MTree_24_30_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_24_30_len]; omega), case4MTree_24_30_len, Nat.sub_sub]
    simpa [show 881 + (1088 - 881) = 1088 by omega] using case4MTree_30_36_rk i (by omega) h2

private theorem case4MTree_37_39_nb (i : ℕ) (h1 : 1317 ≤ i) (h2 : i < 1382) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 1359 then case4NBound_c37 i h1 h else case4NBound_c38 i (by omega) h2

private theorem case4MTree_37_39_mb (i : ℕ) (h1 : 1317 ≤ i) (h2 : i < 1382) :
    case4MTree_37_39.getD (i - 1317) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_37_39
  by_cases h : i < 1359
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_37_len]; omega)]; exact case4MRow_bind_c37 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_37_len]; omega), case4MRows_37_len, Nat.sub_sub]
    simpa [show 1317 + (1359 - 1317) = 1359 by omega] using case4MRow_bind_c38 i (by omega) h2

private theorem case4MTree_37_39_rk (i : ℕ) (h1 : 1317 ≤ i) (h2 : i < 1382) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_37_39.getD (i - 1317) []) case4NPacked) = true := by
  unfold case4MTree_37_39
  by_cases h : i < 1359
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_37_len]; omega)]; exact case4Row_ok_c37 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_37_len]; omega), case4MRows_37_len, Nat.sub_sub]
    simpa [show 1317 + (1359 - 1317) = 1359 by omega] using case4Row_ok_c38 i (by omega) h2

private theorem case4MTree_36_39_nb (i : ℕ) (h1 : 1272 ≤ i) (h2 : i < 1382) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 1317 then case4NBound_c36 i h1 h else case4MTree_37_39_nb i (by omega) h2

private theorem case4MTree_36_39_mb (i : ℕ) (h1 : 1272 ≤ i) (h2 : i < 1382) :
    case4MTree_36_39.getD (i - 1272) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_36_39
  by_cases h : i < 1317
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_36_len]; omega)]; exact case4MRow_bind_c36 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_36_len]; omega), case4MRows_36_len, Nat.sub_sub]
    simpa [show 1272 + (1317 - 1272) = 1317 by omega] using case4MTree_37_39_mb i (by omega) h2

private theorem case4MTree_36_39_rk (i : ℕ) (h1 : 1272 ≤ i) (h2 : i < 1382) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_36_39.getD (i - 1272) []) case4NPacked) = true := by
  unfold case4MTree_36_39
  by_cases h : i < 1317
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_36_len]; omega)]; exact case4Row_ok_c36 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_36_len]; omega), case4MRows_36_len, Nat.sub_sub]
    simpa [show 1272 + (1317 - 1272) = 1317 by omega] using case4MTree_37_39_rk i (by omega) h2

private theorem case4MTree_40_42_nb (i : ℕ) (h1 : 1404 ≤ i) (h2 : i < 1468) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 1442 then case4NBound_c40 i h1 h else case4NBound_c41 i (by omega) h2

private theorem case4MTree_40_42_mb (i : ℕ) (h1 : 1404 ≤ i) (h2 : i < 1468) :
    case4MTree_40_42.getD (i - 1404) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_40_42
  by_cases h : i < 1442
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_40_len]; omega)]; exact case4MRow_bind_c40 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_40_len]; omega), case4MRows_40_len, Nat.sub_sub]
    simpa [show 1404 + (1442 - 1404) = 1442 by omega] using case4MRow_bind_c41 i (by omega) h2

private theorem case4MTree_40_42_rk (i : ℕ) (h1 : 1404 ≤ i) (h2 : i < 1468) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_40_42.getD (i - 1404) []) case4NPacked) = true := by
  unfold case4MTree_40_42
  by_cases h : i < 1442
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_40_len]; omega)]; exact case4Row_ok_c40 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_40_len]; omega), case4MRows_40_len, Nat.sub_sub]
    simpa [show 1404 + (1442 - 1404) = 1442 by omega] using case4Row_ok_c41 i (by omega) h2

private theorem case4MTree_39_42_nb (i : ℕ) (h1 : 1382 ≤ i) (h2 : i < 1468) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 1404 then case4NBound_c39 i h1 h else case4MTree_40_42_nb i (by omega) h2

private theorem case4MTree_39_42_mb (i : ℕ) (h1 : 1382 ≤ i) (h2 : i < 1468) :
    case4MTree_39_42.getD (i - 1382) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_39_42
  by_cases h : i < 1404
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_39_len]; omega)]; exact case4MRow_bind_c39 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_39_len]; omega), case4MRows_39_len, Nat.sub_sub]
    simpa [show 1382 + (1404 - 1382) = 1404 by omega] using case4MTree_40_42_mb i (by omega) h2

private theorem case4MTree_39_42_rk (i : ℕ) (h1 : 1382 ≤ i) (h2 : i < 1468) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_39_42.getD (i - 1382) []) case4NPacked) = true := by
  unfold case4MTree_39_42
  by_cases h : i < 1404
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_39_len]; omega)]; exact case4Row_ok_c39 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_39_len]; omega), case4MRows_39_len, Nat.sub_sub]
    simpa [show 1382 + (1404 - 1382) = 1404 by omega] using case4MTree_40_42_rk i (by omega) h2

private theorem case4MTree_36_42_nb (i : ℕ) (h1 : 1272 ≤ i) (h2 : i < 1468) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 1382 then case4MTree_36_39_nb i h1 h else case4MTree_39_42_nb i (by omega) h2

private theorem case4MTree_36_42_mb (i : ℕ) (h1 : 1272 ≤ i) (h2 : i < 1468) :
    case4MTree_36_42.getD (i - 1272) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_36_42
  by_cases h : i < 1382
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_36_39_len]; omega)]; exact case4MTree_36_39_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_36_39_len]; omega), case4MTree_36_39_len, Nat.sub_sub]
    simpa [show 1272 + (1382 - 1272) = 1382 by omega] using case4MTree_39_42_mb i (by omega) h2

private theorem case4MTree_36_42_rk (i : ℕ) (h1 : 1272 ≤ i) (h2 : i < 1468) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_36_42.getD (i - 1272) []) case4NPacked) = true := by
  unfold case4MTree_36_42
  by_cases h : i < 1382
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_36_39_len]; omega)]; exact case4MTree_36_39_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_36_39_len]; omega), case4MTree_36_39_len, Nat.sub_sub]
    simpa [show 1272 + (1382 - 1272) = 1382 by omega] using case4MTree_39_42_rk i (by omega) h2

private theorem case4MTree_43_45_nb (i : ℕ) (h1 : 1503 ≤ i) (h2 : i < 1562) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 1529 then case4NBound_c43 i h1 h else case4NBound_c44 i (by omega) h2

private theorem case4MTree_43_45_mb (i : ℕ) (h1 : 1503 ≤ i) (h2 : i < 1562) :
    case4MTree_43_45.getD (i - 1503) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_43_45
  by_cases h : i < 1529
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_43_len]; omega)]; exact case4MRow_bind_c43 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_43_len]; omega), case4MRows_43_len, Nat.sub_sub]
    simpa [show 1503 + (1529 - 1503) = 1529 by omega] using case4MRow_bind_c44 i (by omega) h2

private theorem case4MTree_43_45_rk (i : ℕ) (h1 : 1503 ≤ i) (h2 : i < 1562) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_43_45.getD (i - 1503) []) case4NPacked) = true := by
  unfold case4MTree_43_45
  by_cases h : i < 1529
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_43_len]; omega)]; exact case4Row_ok_c43 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_43_len]; omega), case4MRows_43_len, Nat.sub_sub]
    simpa [show 1503 + (1529 - 1503) = 1529 by omega] using case4Row_ok_c44 i (by omega) h2

private theorem case4MTree_42_45_nb (i : ℕ) (h1 : 1468 ≤ i) (h2 : i < 1562) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 1503 then case4NBound_c42 i h1 h else case4MTree_43_45_nb i (by omega) h2

private theorem case4MTree_42_45_mb (i : ℕ) (h1 : 1468 ≤ i) (h2 : i < 1562) :
    case4MTree_42_45.getD (i - 1468) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_42_45
  by_cases h : i < 1503
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_42_len]; omega)]; exact case4MRow_bind_c42 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_42_len]; omega), case4MRows_42_len, Nat.sub_sub]
    simpa [show 1468 + (1503 - 1468) = 1503 by omega] using case4MTree_43_45_mb i (by omega) h2

private theorem case4MTree_42_45_rk (i : ℕ) (h1 : 1468 ≤ i) (h2 : i < 1562) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_42_45.getD (i - 1468) []) case4NPacked) = true := by
  unfold case4MTree_42_45
  by_cases h : i < 1503
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_42_len]; omega)]; exact case4Row_ok_c42 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_42_len]; omega), case4MRows_42_len, Nat.sub_sub]
    simpa [show 1468 + (1503 - 1468) = 1503 by omega] using case4MTree_43_45_rk i (by omega) h2

private theorem case4MTree_45_47_nb (i : ℕ) (h1 : 1562 ≤ i) (h2 : i < 1626) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 1595 then case4NBound_c45 i h1 h else case4NBound_c46 i (by omega) h2

private theorem case4MTree_45_47_mb (i : ℕ) (h1 : 1562 ≤ i) (h2 : i < 1626) :
    case4MTree_45_47.getD (i - 1562) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_45_47
  by_cases h : i < 1595
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_45_len]; omega)]; exact case4MRow_bind_c45 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_45_len]; omega), case4MRows_45_len, Nat.sub_sub]
    simpa [show 1562 + (1595 - 1562) = 1595 by omega] using case4MRow_bind_c46 i (by omega) h2

private theorem case4MTree_45_47_rk (i : ℕ) (h1 : 1562 ≤ i) (h2 : i < 1626) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_45_47.getD (i - 1562) []) case4NPacked) = true := by
  unfold case4MTree_45_47
  by_cases h : i < 1595
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_45_len]; omega)]; exact case4Row_ok_c45 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_45_len]; omega), case4MRows_45_len, Nat.sub_sub]
    simpa [show 1562 + (1595 - 1562) = 1595 by omega] using case4Row_ok_c46 i (by omega) h2

private theorem case4MTree_47_49_nb (i : ℕ) (h1 : 1626 ≤ i) (h2 : i < 1664) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 1662 then case4NBound_c47 i h1 h else case4NBound_c48 i (by omega) h2

private theorem case4MTree_47_49_mb (i : ℕ) (h1 : 1626 ≤ i) (h2 : i < 1664) :
    case4MTree_47_49.getD (i - 1626) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_47_49
  by_cases h : i < 1662
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_47_len]; omega)]; exact case4MRow_bind_c47 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_47_len]; omega), case4MRows_47_len, Nat.sub_sub]
    simpa [show 1626 + (1662 - 1626) = 1662 by omega] using case4MRow_bind_c48 i (by omega) h2

private theorem case4MTree_47_49_rk (i : ℕ) (h1 : 1626 ≤ i) (h2 : i < 1664) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_47_49.getD (i - 1626) []) case4NPacked) = true := by
  unfold case4MTree_47_49
  by_cases h : i < 1662
  · rw [getD_append_left_eq _ _ _ (by rw [case4MRows_47_len]; omega)]; exact case4Row_ok_c47 i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MRows_47_len]; omega), case4MRows_47_len, Nat.sub_sub]
    simpa [show 1626 + (1662 - 1626) = 1662 by omega] using case4Row_ok_c48 i (by omega) h2

private theorem case4MTree_45_49_nb (i : ℕ) (h1 : 1562 ≤ i) (h2 : i < 1664) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 1626 then case4MTree_45_47_nb i h1 h else case4MTree_47_49_nb i (by omega) h2

private theorem case4MTree_45_49_mb (i : ℕ) (h1 : 1562 ≤ i) (h2 : i < 1664) :
    case4MTree_45_49.getD (i - 1562) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_45_49
  by_cases h : i < 1626
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_45_47_len]; omega)]; exact case4MTree_45_47_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_45_47_len]; omega), case4MTree_45_47_len, Nat.sub_sub]
    simpa [show 1562 + (1626 - 1562) = 1626 by omega] using case4MTree_47_49_mb i (by omega) h2

private theorem case4MTree_45_49_rk (i : ℕ) (h1 : 1562 ≤ i) (h2 : i < 1664) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_45_49.getD (i - 1562) []) case4NPacked) = true := by
  unfold case4MTree_45_49
  by_cases h : i < 1626
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_45_47_len]; omega)]; exact case4MTree_45_47_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_45_47_len]; omega), case4MTree_45_47_len, Nat.sub_sub]
    simpa [show 1562 + (1626 - 1562) = 1626 by omega] using case4MTree_47_49_rk i (by omega) h2

private theorem case4MTree_42_49_nb (i : ℕ) (h1 : 1468 ≤ i) (h2 : i < 1664) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 1562 then case4MTree_42_45_nb i h1 h else case4MTree_45_49_nb i (by omega) h2

private theorem case4MTree_42_49_mb (i : ℕ) (h1 : 1468 ≤ i) (h2 : i < 1664) :
    case4MTree_42_49.getD (i - 1468) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_42_49
  by_cases h : i < 1562
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_42_45_len]; omega)]; exact case4MTree_42_45_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_42_45_len]; omega), case4MTree_42_45_len, Nat.sub_sub]
    simpa [show 1468 + (1562 - 1468) = 1562 by omega] using case4MTree_45_49_mb i (by omega) h2

private theorem case4MTree_42_49_rk (i : ℕ) (h1 : 1468 ≤ i) (h2 : i < 1664) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_42_49.getD (i - 1468) []) case4NPacked) = true := by
  unfold case4MTree_42_49
  by_cases h : i < 1562
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_42_45_len]; omega)]; exact case4MTree_42_45_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_42_45_len]; omega), case4MTree_42_45_len, Nat.sub_sub]
    simpa [show 1468 + (1562 - 1468) = 1562 by omega] using case4MTree_45_49_rk i (by omega) h2

private theorem case4MTree_36_49_nb (i : ℕ) (h1 : 1272 ≤ i) (h2 : i < 1664) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 1468 then case4MTree_36_42_nb i h1 h else case4MTree_42_49_nb i (by omega) h2

private theorem case4MTree_36_49_mb (i : ℕ) (h1 : 1272 ≤ i) (h2 : i < 1664) :
    case4MTree_36_49.getD (i - 1272) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_36_49
  by_cases h : i < 1468
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_36_42_len]; omega)]; exact case4MTree_36_42_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_36_42_len]; omega), case4MTree_36_42_len, Nat.sub_sub]
    simpa [show 1272 + (1468 - 1272) = 1468 by omega] using case4MTree_42_49_mb i (by omega) h2

private theorem case4MTree_36_49_rk (i : ℕ) (h1 : 1272 ≤ i) (h2 : i < 1664) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_36_49.getD (i - 1272) []) case4NPacked) = true := by
  unfold case4MTree_36_49
  by_cases h : i < 1468
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_36_42_len]; omega)]; exact case4MTree_36_42_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_36_42_len]; omega), case4MTree_36_42_len, Nat.sub_sub]
    simpa [show 1272 + (1468 - 1272) = 1468 by omega] using case4MTree_42_49_rk i (by omega) h2

private theorem case4MTree_24_49_nb (i : ℕ) (h1 : 881 ≤ i) (h2 : i < 1664) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 1272 then case4MTree_24_36_nb i h1 h else case4MTree_36_49_nb i (by omega) h2

private theorem case4MTree_24_49_mb (i : ℕ) (h1 : 881 ≤ i) (h2 : i < 1664) :
    case4MTree_24_49.getD (i - 881) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_24_49
  by_cases h : i < 1272
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_24_36_len]; omega)]; exact case4MTree_24_36_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_24_36_len]; omega), case4MTree_24_36_len, Nat.sub_sub]
    simpa [show 881 + (1272 - 881) = 1272 by omega] using case4MTree_36_49_mb i (by omega) h2

private theorem case4MTree_24_49_rk (i : ℕ) (h1 : 881 ≤ i) (h2 : i < 1664) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_24_49.getD (i - 881) []) case4NPacked) = true := by
  unfold case4MTree_24_49
  by_cases h : i < 1272
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_24_36_len]; omega)]; exact case4MTree_24_36_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_24_36_len]; omega), case4MTree_24_36_len, Nat.sub_sub]
    simpa [show 881 + (1272 - 881) = 1272 by omega] using case4MTree_36_49_rk i (by omega) h2

private theorem case4MTree_0_49_nb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1664) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true :=
  if h : i < 881 then case4MTree_0_24_nb i h1 h else case4MTree_24_49_nb i (by omega) h2

private theorem case4MTree_0_49_mb (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1664) :
    case4MTree_0_49.getD (i - 0) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  unfold case4MTree_0_49
  by_cases h : i < 881
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_0_24_len]; omega)]; exact case4MTree_0_24_mb i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_0_24_len]; omega), case4MTree_0_24_len, Nat.sub_sub]
    simpa [show 0 + (881 - 0) = 881 by omega] using case4MTree_24_49_mb i (by omega) h2

private theorem case4MTree_0_49_rk (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 1664) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MTree_0_49.getD (i - 0) []) case4NPacked) = true := by
  unfold case4MTree_0_49
  by_cases h : i < 881
  · rw [getD_append_left_eq _ _ _ (by rw [case4MTree_0_24_len]; omega)]; exact case4MTree_0_24_rk i h1 h
  · rw [getD_append_right_eq _ _ _ (by rw [case4MTree_0_24_len]; omega), case4MTree_0_24_len, Nat.sub_sub]
    simpa [show 0 + (881 - 0) = 881 by omega] using case4MTree_24_49_rk i (by omega) h2

private theorem case4NPacked_all_ok : ∀ x ∈ case4NPacked, checkLimbBoundB 32 4294967296 1009 1664 x = true := by
  intro x hx
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
  have hi' : i < 1664 := by simpa [case4NPacked_length] using hi
  have hx_eq : x = case4NPacked.getD i 0 := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hx_eq]; exact case4MTree_0_49_nb i (Nat.zero_le _) hi'

private theorem case4N_bound : ∀ r ∈ case4N, ∀ b ∈ r, b < 1009 := by
  intro r hr b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
  exact (checkLimbBoundB_sound 32 4294967296 1009 (by norm_num) (by omega) (by omega) 1664 x (case4NPacked_all_ok x hx)).1 j

private theorem case4NPacked_eq_map_gen (w : ℕ) (l : List ℕ)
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

private theorem case4NPacked_eq_map : case4NPacked = case4N.map (packLimbs 32) :=
  case4NPacked_eq_map_gen 1664 case4NPacked case4NPacked_all_ok

private theorem case4MRow_getD_bind (i : ℕ) (hi : i < 1664) :
    case4MRows.getD i [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  simpa using case4MTree_0_49_mb i (Nat.zero_le _) hi

private theorem case4_row_checks : ∀ i : ℕ, i < 1664 →
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows.getD i []) case4NPacked) = true := fun i hi => by
  simpa using case4MTree_0_49_rk i (Nat.zero_le _) hi

private theorem case4MRows_len : ∀ r ∈ case4MRows, r.length ≤ 1664 := by
  intro r hr
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 1664 := by simpa [case4MRows_length] using hi
  have hr_eq : r = case4MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case4MRow_getD_bind i hi', List.length_map, case4PivLow_length]

private theorem case4MRows_bound : ∀ r ∈ case4MRows, ∀ a ∈ r, a < 1009 := by
  intro r hr a ha
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
  have hi' : i < 1664 := by simpa [case4MRows_length] using hi
  have hr_eq : r = case4MRows.getD i [] := by rw [List.getD_eq_getElem _ _ hi, hget]
  rw [hr_eq, case4MRow_getD_bind i hi'] at ha
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp ha
  unfold entryMod53
  have hlt := Int.emod_lt_of_pos (entryInt53 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (0 : ℤ) < 1009)
  have hnn := Int.emod_nonneg (entryInt53 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩) m) (by omega : (1009 : ℤ) ≠ 0)
  exact (Int.toNat_lt hnn).mpr hlt

private theorem case4M_bind (i j : Fin 1664) :
    (case4MRows.getD i.val []).getD j.val 0 =
      entryMod53 1009 case4.n case4.V (case4Rows.getD i.val ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)
        (case4Low.getD (case4Cols j).val ⟨0, 0, 0⟩) := by
  rw [case4MRow_getD_bind i.val i.isLt]
  have hj : j.val < case4PivLow.length := by rw [case4PivLow_length]; exact j.isLt
  simp only [case4]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
    ← List.getD_eq_getElem case4PivLow ⟨0, 0, 0⟩ hj, case4PivLow_getD j]

theorem fiveThreeWitness_case4 {K : Type*} [Field K] [CharZero K] [DecidableEq K] :
    FiveThreeWitness K case4 :=
  fiveThreeWitness_of_row_checks_B case4_valid (R := 1664) (N := 1666) (p := 1009) (B := 32) (base := 4294967296)
    (by omega) (by norm_num) case4Cols case4Cols_inj
    case4Low case4Low_length case4Low_nodup case4Low_all_lower
    case4Rows case4Rows_length (expectedAllRows53_cover case4_valid case4Rows_eq_expected)
    case4MRows case4N case4MRows_length case4N_length case4MRows_len
    case4MRows_bound case4N_bound (by norm_num)
    case4M_bind case4NPacked case4NPacked_eq_map case4_row_checks

/-- Unconditional exclusion of slope cell `(5/3, 5/3)` for 5+3. -/
theorem fiveThree_case4_excludes {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    (F G : InfinityPoleMap K)
    (hPoles : F.poles = G.poles)
    (hE : (((F.marks (labelsFive K) \ G.marks (labelsThree K)).card +
      (G.marks (labelsThree K) \ F.marks (labelsFive K)).card : ℕ) : ℤ) ≤ 2 - (F.b : ℤ))
    (hz_fin : ∀ q ∈ F.poles,
      InSlopeCell case4.left case4.right
        ((rootMultiplicity q G.map.denom : ℚ) / (rootMultiplicity q F.map.denom : ℚ)))
    (hz_inf : InSlopeCell case4.left case4.right
      (((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ))) : False :=
  fiveThree_firstOrder_excludes case4_mem fiveThreeWitness_case4 F G hPoles hE hz_fin hz_inf

end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.fiveThreeWitness_case4
#print axioms Conjectures.Erdos.P931.fiveThree_case4_excludes
