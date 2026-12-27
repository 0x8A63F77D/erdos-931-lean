module
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2LU0
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2LU1
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2LU2
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2LU3
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2LU4
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2LU5
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2LU6
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2LU7
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2LU8
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2LU9
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2LU10
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2LU11
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2LU12
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2LU13
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2LU14
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2LU15
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2LU16
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2LU17
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2LU18
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2LU19
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2LU20
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2LU21
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2Ker

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerBernsteinK5L3D2
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks IntegerBernsteinChecks
open scoped BigOperators
noncomputable section

local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

private theorem getD_app_left {α : Type*} (a b : List α) (d : α) (i : ℕ) (hi : i < a.length) :
    (a ++ b).getD i d = a.getD i d := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getElem_append_left hi, List.getD_eq_getElem _ _ hi]
private theorem getD_app_right {α : Type*} (a b : List α) (d : α) (i : ℕ) (hi : a.length ≤ i) :
    (a ++ b).getD i d = b.getD (i - a.length) d := by
  by_cases h : i - a.length < b.length
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getElem_append_right hi, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by rw [List.length_append]; omega), List.getD_eq_default _ _ (by omega)]

def lG0 : List (List (ℕ × ℕ)) := lRows_0 ++ lRows_1 ++ lRows_2 ++ lRows_3 ++ lRows_4 ++ lRows_5
def lG1 : List (List (ℕ × ℕ)) := lRows_6 ++ lRows_7 ++ lRows_8 ++ lRows_9 ++ lRows_10 ++ lRows_11
def lG2 : List (List (ℕ × ℕ)) := lRows_12 ++ lRows_13 ++ lRows_14 ++ lRows_15 ++ lRows_16 ++ lRows_17
def lG3 : List (List (ℕ × ℕ)) := lRows_18 ++ lRows_19 ++ lRows_20 ++ lRows_21
def lRows : List (List (ℕ × ℕ)) := lG0 ++ lG1 ++ lG2 ++ lG3

theorem lRows_len_all : lRows_0.length = 220 ∧ lRows_1.length = 220 ∧ lRows_2.length = 149 ∧ lRows_3.length = 40 ∧ lRows_4.length = 28 ∧ lRows_5.length = 16 ∧ lRows_6.length = 11 ∧ lRows_7.length = 11 ∧ lRows_8.length = 6 ∧ lRows_9.length = 6 ∧ lRows_10.length = 5 ∧ lRows_11.length = 5 ∧ lRows_12.length = 7 ∧ lRows_13.length = 7 ∧ lRows_14.length = 6 ∧ lRows_15.length = 5 ∧ lRows_16.length = 6 ∧ lRows_17.length = 6 ∧ lRows_18.length = 5 ∧ lRows_19.length = 4 ∧ lRows_20.length = 5 ∧ lRows_21.length = 2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem lG0_len : lG0.length = 673 := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  simp [lG0, hl0, hl1, hl2, hl3, hl4, hl5]
private theorem lG1_len : lG1.length = 44 := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  simp [lG1, hl6, hl7, hl8, hl9, hl10, hl11]
private theorem lG2_len : lG2.length = 37 := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  simp [lG2, hl12, hl13, hl14, hl15, hl16, hl17]
private theorem lG3_len : lG3.length = 16 := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  simp [lG3, hl18, hl19, hl20, hl21]

private theorem lRows_getD_0 (i : ℕ) (hlo : 0 ≤ i) (hhi : i < 220) : lRows.getD i [] = lRows_0.getD (i - 0) [] := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  have houter : lRows.getD i [] = lG0.getD (i - 0) [] := by
    unfold lRows
    rw [getD_app_left _ lG3 [] _ (by simp only [List.length_append, lG0_len, lG1_len, lG2_len]; omega), getD_app_left _ lG2 [] _ (by simp only [List.length_append, lG0_len, lG1_len]; omega), getD_app_left _ lG1 [] _ (by simp only [lG0_len]; omega)]
    simp only [Nat.sub_zero]
  rw [houter]; unfold lG0
  rw [getD_app_left _ lRows_5 [] _ (by simp only [List.length_append, hl0, hl1, hl2, hl3, hl4]; omega), getD_app_left _ lRows_4 [] _ (by simp only [List.length_append, hl0, hl1, hl2, hl3]; omega), getD_app_left _ lRows_3 [] _ (by simp only [List.length_append, hl0, hl1, hl2]; omega), getD_app_left _ lRows_2 [] _ (by simp only [List.length_append, hl0, hl1]; omega), getD_app_left _ lRows_1 [] _ (by simp only [hl0]; omega)]
private theorem lRows_getD_1 (i : ℕ) (hlo : 220 ≤ i) (hhi : i < 440) : lRows.getD i [] = lRows_1.getD (i - 220) [] := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  have houter : lRows.getD i [] = lG0.getD (i - 0) [] := by
    unfold lRows
    rw [getD_app_left _ lG3 [] _ (by simp only [List.length_append, lG0_len, lG1_len, lG2_len]; omega), getD_app_left _ lG2 [] _ (by simp only [List.length_append, lG0_len, lG1_len]; omega), getD_app_left _ lG1 [] _ (by simp only [lG0_len]; omega)]
    simp only [Nat.sub_zero]
  rw [houter]; unfold lG0
  rw [getD_app_left _ lRows_5 [] _ (by simp only [List.length_append, hl0, hl1, hl2, hl3, hl4]; omega), getD_app_left _ lRows_4 [] _ (by simp only [List.length_append, hl0, hl1, hl2, hl3]; omega), getD_app_left _ lRows_3 [] _ (by simp only [List.length_append, hl0, hl1, hl2]; omega), getD_app_left _ lRows_2 [] _ (by simp only [List.length_append, hl0, hl1]; omega), getD_app_right _ lRows_1 [] _ (by simp only [hl0]; omega)]
  rw [show i - 0 - (lRows_0).length = i - 220 by simp only [hl0]; omega]
private theorem lRows_getD_2 (i : ℕ) (hlo : 440 ≤ i) (hhi : i < 589) : lRows.getD i [] = lRows_2.getD (i - 440) [] := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  have houter : lRows.getD i [] = lG0.getD (i - 0) [] := by
    unfold lRows
    rw [getD_app_left _ lG3 [] _ (by simp only [List.length_append, lG0_len, lG1_len, lG2_len]; omega), getD_app_left _ lG2 [] _ (by simp only [List.length_append, lG0_len, lG1_len]; omega), getD_app_left _ lG1 [] _ (by simp only [lG0_len]; omega)]
    simp only [Nat.sub_zero]
  rw [houter]; unfold lG0
  rw [getD_app_left _ lRows_5 [] _ (by simp only [List.length_append, hl0, hl1, hl2, hl3, hl4]; omega), getD_app_left _ lRows_4 [] _ (by simp only [List.length_append, hl0, hl1, hl2, hl3]; omega), getD_app_left _ lRows_3 [] _ (by simp only [List.length_append, hl0, hl1, hl2]; omega), getD_app_right _ lRows_2 [] _ (by simp only [List.length_append, hl0, hl1]; omega)]
  rw [show i - 0 - (lRows_0 ++ lRows_1).length = i - 440 by simp only [List.length_append, hl0, hl1]; omega]
private theorem lRows_getD_3 (i : ℕ) (hlo : 589 ≤ i) (hhi : i < 629) : lRows.getD i [] = lRows_3.getD (i - 589) [] := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  have houter : lRows.getD i [] = lG0.getD (i - 0) [] := by
    unfold lRows
    rw [getD_app_left _ lG3 [] _ (by simp only [List.length_append, lG0_len, lG1_len, lG2_len]; omega), getD_app_left _ lG2 [] _ (by simp only [List.length_append, lG0_len, lG1_len]; omega), getD_app_left _ lG1 [] _ (by simp only [lG0_len]; omega)]
    simp only [Nat.sub_zero]
  rw [houter]; unfold lG0
  rw [getD_app_left _ lRows_5 [] _ (by simp only [List.length_append, hl0, hl1, hl2, hl3, hl4]; omega), getD_app_left _ lRows_4 [] _ (by simp only [List.length_append, hl0, hl1, hl2, hl3]; omega), getD_app_right _ lRows_3 [] _ (by simp only [List.length_append, hl0, hl1, hl2]; omega)]
  rw [show i - 0 - (lRows_0 ++ lRows_1 ++ lRows_2).length = i - 589 by simp only [List.length_append, hl0, hl1, hl2]; omega]
private theorem lRows_getD_4 (i : ℕ) (hlo : 629 ≤ i) (hhi : i < 657) : lRows.getD i [] = lRows_4.getD (i - 629) [] := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  have houter : lRows.getD i [] = lG0.getD (i - 0) [] := by
    unfold lRows
    rw [getD_app_left _ lG3 [] _ (by simp only [List.length_append, lG0_len, lG1_len, lG2_len]; omega), getD_app_left _ lG2 [] _ (by simp only [List.length_append, lG0_len, lG1_len]; omega), getD_app_left _ lG1 [] _ (by simp only [lG0_len]; omega)]
    simp only [Nat.sub_zero]
  rw [houter]; unfold lG0
  rw [getD_app_left _ lRows_5 [] _ (by simp only [List.length_append, hl0, hl1, hl2, hl3, hl4]; omega), getD_app_right _ lRows_4 [] _ (by simp only [List.length_append, hl0, hl1, hl2, hl3]; omega)]
  rw [show i - 0 - (lRows_0 ++ lRows_1 ++ lRows_2 ++ lRows_3).length = i - 629 by simp only [List.length_append, hl0, hl1, hl2, hl3]; omega]
private theorem lRows_getD_5 (i : ℕ) (hlo : 657 ≤ i) (hhi : i < 673) : lRows.getD i [] = lRows_5.getD (i - 657) [] := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  have houter : lRows.getD i [] = lG0.getD (i - 0) [] := by
    unfold lRows
    rw [getD_app_left _ lG3 [] _ (by simp only [List.length_append, lG0_len, lG1_len, lG2_len]; omega), getD_app_left _ lG2 [] _ (by simp only [List.length_append, lG0_len, lG1_len]; omega), getD_app_left _ lG1 [] _ (by simp only [lG0_len]; omega)]
    simp only [Nat.sub_zero]
  rw [houter]; unfold lG0
  rw [getD_app_right _ lRows_5 [] _ (by simp only [List.length_append, hl0, hl1, hl2, hl3, hl4]; omega)]
  rw [show i - 0 - (lRows_0 ++ lRows_1 ++ lRows_2 ++ lRows_3 ++ lRows_4).length = i - 657 by simp only [List.length_append, hl0, hl1, hl2, hl3, hl4]; omega]
private theorem lRows_getD_6 (i : ℕ) (hlo : 673 ≤ i) (hhi : i < 684) : lRows.getD i [] = lRows_6.getD (i - 673) [] := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  have houter : lRows.getD i [] = lG1.getD (i - 673) [] := by
    unfold lRows
    rw [getD_app_left _ lG3 [] _ (by simp only [List.length_append, lG0_len, lG1_len, lG2_len]; omega), getD_app_left _ lG2 [] _ (by simp only [List.length_append, lG0_len, lG1_len]; omega), getD_app_right _ lG1 [] _ (by simp only [lG0_len]; omega)]
    rw [show i - (lG0).length = i - 673 by simp only [lG0_len]]
  rw [houter]; unfold lG1
  rw [getD_app_left _ lRows_11 [] _ (by simp only [List.length_append, hl6, hl7, hl8, hl9, hl10]; omega), getD_app_left _ lRows_10 [] _ (by simp only [List.length_append, hl6, hl7, hl8, hl9]; omega), getD_app_left _ lRows_9 [] _ (by simp only [List.length_append, hl6, hl7, hl8]; omega), getD_app_left _ lRows_8 [] _ (by simp only [List.length_append, hl6, hl7]; omega), getD_app_left _ lRows_7 [] _ (by simp only [hl6]; omega)]
private theorem lRows_getD_7 (i : ℕ) (hlo : 684 ≤ i) (hhi : i < 695) : lRows.getD i [] = lRows_7.getD (i - 684) [] := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  have houter : lRows.getD i [] = lG1.getD (i - 673) [] := by
    unfold lRows
    rw [getD_app_left _ lG3 [] _ (by simp only [List.length_append, lG0_len, lG1_len, lG2_len]; omega), getD_app_left _ lG2 [] _ (by simp only [List.length_append, lG0_len, lG1_len]; omega), getD_app_right _ lG1 [] _ (by simp only [lG0_len]; omega)]
    rw [show i - (lG0).length = i - 673 by simp only [lG0_len]]
  rw [houter]; unfold lG1
  rw [getD_app_left _ lRows_11 [] _ (by simp only [List.length_append, hl6, hl7, hl8, hl9, hl10]; omega), getD_app_left _ lRows_10 [] _ (by simp only [List.length_append, hl6, hl7, hl8, hl9]; omega), getD_app_left _ lRows_9 [] _ (by simp only [List.length_append, hl6, hl7, hl8]; omega), getD_app_left _ lRows_8 [] _ (by simp only [List.length_append, hl6, hl7]; omega), getD_app_right _ lRows_7 [] _ (by simp only [hl6]; omega)]
  rw [show i - 673 - (lRows_6).length = i - 684 by simp only [hl6]; omega]
private theorem lRows_getD_8 (i : ℕ) (hlo : 695 ≤ i) (hhi : i < 701) : lRows.getD i [] = lRows_8.getD (i - 695) [] := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  have houter : lRows.getD i [] = lG1.getD (i - 673) [] := by
    unfold lRows
    rw [getD_app_left _ lG3 [] _ (by simp only [List.length_append, lG0_len, lG1_len, lG2_len]; omega), getD_app_left _ lG2 [] _ (by simp only [List.length_append, lG0_len, lG1_len]; omega), getD_app_right _ lG1 [] _ (by simp only [lG0_len]; omega)]
    rw [show i - (lG0).length = i - 673 by simp only [lG0_len]]
  rw [houter]; unfold lG1
  rw [getD_app_left _ lRows_11 [] _ (by simp only [List.length_append, hl6, hl7, hl8, hl9, hl10]; omega), getD_app_left _ lRows_10 [] _ (by simp only [List.length_append, hl6, hl7, hl8, hl9]; omega), getD_app_left _ lRows_9 [] _ (by simp only [List.length_append, hl6, hl7, hl8]; omega), getD_app_right _ lRows_8 [] _ (by simp only [List.length_append, hl6, hl7]; omega)]
  rw [show i - 673 - (lRows_6 ++ lRows_7).length = i - 695 by simp only [List.length_append, hl6, hl7]; omega]
private theorem lRows_getD_9 (i : ℕ) (hlo : 701 ≤ i) (hhi : i < 707) : lRows.getD i [] = lRows_9.getD (i - 701) [] := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  have houter : lRows.getD i [] = lG1.getD (i - 673) [] := by
    unfold lRows
    rw [getD_app_left _ lG3 [] _ (by simp only [List.length_append, lG0_len, lG1_len, lG2_len]; omega), getD_app_left _ lG2 [] _ (by simp only [List.length_append, lG0_len, lG1_len]; omega), getD_app_right _ lG1 [] _ (by simp only [lG0_len]; omega)]
    rw [show i - (lG0).length = i - 673 by simp only [lG0_len]]
  rw [houter]; unfold lG1
  rw [getD_app_left _ lRows_11 [] _ (by simp only [List.length_append, hl6, hl7, hl8, hl9, hl10]; omega), getD_app_left _ lRows_10 [] _ (by simp only [List.length_append, hl6, hl7, hl8, hl9]; omega), getD_app_right _ lRows_9 [] _ (by simp only [List.length_append, hl6, hl7, hl8]; omega)]
  rw [show i - 673 - (lRows_6 ++ lRows_7 ++ lRows_8).length = i - 701 by simp only [List.length_append, hl6, hl7, hl8]; omega]
private theorem lRows_getD_10 (i : ℕ) (hlo : 707 ≤ i) (hhi : i < 712) : lRows.getD i [] = lRows_10.getD (i - 707) [] := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  have houter : lRows.getD i [] = lG1.getD (i - 673) [] := by
    unfold lRows
    rw [getD_app_left _ lG3 [] _ (by simp only [List.length_append, lG0_len, lG1_len, lG2_len]; omega), getD_app_left _ lG2 [] _ (by simp only [List.length_append, lG0_len, lG1_len]; omega), getD_app_right _ lG1 [] _ (by simp only [lG0_len]; omega)]
    rw [show i - (lG0).length = i - 673 by simp only [lG0_len]]
  rw [houter]; unfold lG1
  rw [getD_app_left _ lRows_11 [] _ (by simp only [List.length_append, hl6, hl7, hl8, hl9, hl10]; omega), getD_app_right _ lRows_10 [] _ (by simp only [List.length_append, hl6, hl7, hl8, hl9]; omega)]
  rw [show i - 673 - (lRows_6 ++ lRows_7 ++ lRows_8 ++ lRows_9).length = i - 707 by simp only [List.length_append, hl6, hl7, hl8, hl9]; omega]
private theorem lRows_getD_11 (i : ℕ) (hlo : 712 ≤ i) (hhi : i < 717) : lRows.getD i [] = lRows_11.getD (i - 712) [] := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  have houter : lRows.getD i [] = lG1.getD (i - 673) [] := by
    unfold lRows
    rw [getD_app_left _ lG3 [] _ (by simp only [List.length_append, lG0_len, lG1_len, lG2_len]; omega), getD_app_left _ lG2 [] _ (by simp only [List.length_append, lG0_len, lG1_len]; omega), getD_app_right _ lG1 [] _ (by simp only [lG0_len]; omega)]
    rw [show i - (lG0).length = i - 673 by simp only [lG0_len]]
  rw [houter]; unfold lG1
  rw [getD_app_right _ lRows_11 [] _ (by simp only [List.length_append, hl6, hl7, hl8, hl9, hl10]; omega)]
  rw [show i - 673 - (lRows_6 ++ lRows_7 ++ lRows_8 ++ lRows_9 ++ lRows_10).length = i - 712 by simp only [List.length_append, hl6, hl7, hl8, hl9, hl10]; omega]
private theorem lRows_getD_12 (i : ℕ) (hlo : 717 ≤ i) (hhi : i < 724) : lRows.getD i [] = lRows_12.getD (i - 717) [] := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  have houter : lRows.getD i [] = lG2.getD (i - 717) [] := by
    unfold lRows
    rw [getD_app_left _ lG3 [] _ (by simp only [List.length_append, lG0_len, lG1_len, lG2_len]; omega), getD_app_right _ lG2 [] _ (by simp only [List.length_append, lG0_len, lG1_len]; omega)]
    rw [show i - (lG0 ++ lG1).length = i - 717 by simp only [List.length_append, lG0_len, lG1_len]]
  rw [houter]; unfold lG2
  rw [getD_app_left _ lRows_17 [] _ (by simp only [List.length_append, hl12, hl13, hl14, hl15, hl16]; omega), getD_app_left _ lRows_16 [] _ (by simp only [List.length_append, hl12, hl13, hl14, hl15]; omega), getD_app_left _ lRows_15 [] _ (by simp only [List.length_append, hl12, hl13, hl14]; omega), getD_app_left _ lRows_14 [] _ (by simp only [List.length_append, hl12, hl13]; omega), getD_app_left _ lRows_13 [] _ (by simp only [hl12]; omega)]
private theorem lRows_getD_13 (i : ℕ) (hlo : 724 ≤ i) (hhi : i < 731) : lRows.getD i [] = lRows_13.getD (i - 724) [] := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  have houter : lRows.getD i [] = lG2.getD (i - 717) [] := by
    unfold lRows
    rw [getD_app_left _ lG3 [] _ (by simp only [List.length_append, lG0_len, lG1_len, lG2_len]; omega), getD_app_right _ lG2 [] _ (by simp only [List.length_append, lG0_len, lG1_len]; omega)]
    rw [show i - (lG0 ++ lG1).length = i - 717 by simp only [List.length_append, lG0_len, lG1_len]]
  rw [houter]; unfold lG2
  rw [getD_app_left _ lRows_17 [] _ (by simp only [List.length_append, hl12, hl13, hl14, hl15, hl16]; omega), getD_app_left _ lRows_16 [] _ (by simp only [List.length_append, hl12, hl13, hl14, hl15]; omega), getD_app_left _ lRows_15 [] _ (by simp only [List.length_append, hl12, hl13, hl14]; omega), getD_app_left _ lRows_14 [] _ (by simp only [List.length_append, hl12, hl13]; omega), getD_app_right _ lRows_13 [] _ (by simp only [hl12]; omega)]
  rw [show i - 717 - (lRows_12).length = i - 724 by simp only [hl12]; omega]
private theorem lRows_getD_14 (i : ℕ) (hlo : 731 ≤ i) (hhi : i < 737) : lRows.getD i [] = lRows_14.getD (i - 731) [] := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  have houter : lRows.getD i [] = lG2.getD (i - 717) [] := by
    unfold lRows
    rw [getD_app_left _ lG3 [] _ (by simp only [List.length_append, lG0_len, lG1_len, lG2_len]; omega), getD_app_right _ lG2 [] _ (by simp only [List.length_append, lG0_len, lG1_len]; omega)]
    rw [show i - (lG0 ++ lG1).length = i - 717 by simp only [List.length_append, lG0_len, lG1_len]]
  rw [houter]; unfold lG2
  rw [getD_app_left _ lRows_17 [] _ (by simp only [List.length_append, hl12, hl13, hl14, hl15, hl16]; omega), getD_app_left _ lRows_16 [] _ (by simp only [List.length_append, hl12, hl13, hl14, hl15]; omega), getD_app_left _ lRows_15 [] _ (by simp only [List.length_append, hl12, hl13, hl14]; omega), getD_app_right _ lRows_14 [] _ (by simp only [List.length_append, hl12, hl13]; omega)]
  rw [show i - 717 - (lRows_12 ++ lRows_13).length = i - 731 by simp only [List.length_append, hl12, hl13]; omega]
private theorem lRows_getD_15 (i : ℕ) (hlo : 737 ≤ i) (hhi : i < 742) : lRows.getD i [] = lRows_15.getD (i - 737) [] := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  have houter : lRows.getD i [] = lG2.getD (i - 717) [] := by
    unfold lRows
    rw [getD_app_left _ lG3 [] _ (by simp only [List.length_append, lG0_len, lG1_len, lG2_len]; omega), getD_app_right _ lG2 [] _ (by simp only [List.length_append, lG0_len, lG1_len]; omega)]
    rw [show i - (lG0 ++ lG1).length = i - 717 by simp only [List.length_append, lG0_len, lG1_len]]
  rw [houter]; unfold lG2
  rw [getD_app_left _ lRows_17 [] _ (by simp only [List.length_append, hl12, hl13, hl14, hl15, hl16]; omega), getD_app_left _ lRows_16 [] _ (by simp only [List.length_append, hl12, hl13, hl14, hl15]; omega), getD_app_right _ lRows_15 [] _ (by simp only [List.length_append, hl12, hl13, hl14]; omega)]
  rw [show i - 717 - (lRows_12 ++ lRows_13 ++ lRows_14).length = i - 737 by simp only [List.length_append, hl12, hl13, hl14]; omega]
private theorem lRows_getD_16 (i : ℕ) (hlo : 742 ≤ i) (hhi : i < 748) : lRows.getD i [] = lRows_16.getD (i - 742) [] := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  have houter : lRows.getD i [] = lG2.getD (i - 717) [] := by
    unfold lRows
    rw [getD_app_left _ lG3 [] _ (by simp only [List.length_append, lG0_len, lG1_len, lG2_len]; omega), getD_app_right _ lG2 [] _ (by simp only [List.length_append, lG0_len, lG1_len]; omega)]
    rw [show i - (lG0 ++ lG1).length = i - 717 by simp only [List.length_append, lG0_len, lG1_len]]
  rw [houter]; unfold lG2
  rw [getD_app_left _ lRows_17 [] _ (by simp only [List.length_append, hl12, hl13, hl14, hl15, hl16]; omega), getD_app_right _ lRows_16 [] _ (by simp only [List.length_append, hl12, hl13, hl14, hl15]; omega)]
  rw [show i - 717 - (lRows_12 ++ lRows_13 ++ lRows_14 ++ lRows_15).length = i - 742 by simp only [List.length_append, hl12, hl13, hl14, hl15]; omega]
private theorem lRows_getD_17 (i : ℕ) (hlo : 748 ≤ i) (hhi : i < 754) : lRows.getD i [] = lRows_17.getD (i - 748) [] := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  have houter : lRows.getD i [] = lG2.getD (i - 717) [] := by
    unfold lRows
    rw [getD_app_left _ lG3 [] _ (by simp only [List.length_append, lG0_len, lG1_len, lG2_len]; omega), getD_app_right _ lG2 [] _ (by simp only [List.length_append, lG0_len, lG1_len]; omega)]
    rw [show i - (lG0 ++ lG1).length = i - 717 by simp only [List.length_append, lG0_len, lG1_len]]
  rw [houter]; unfold lG2
  rw [getD_app_right _ lRows_17 [] _ (by simp only [List.length_append, hl12, hl13, hl14, hl15, hl16]; omega)]
  rw [show i - 717 - (lRows_12 ++ lRows_13 ++ lRows_14 ++ lRows_15 ++ lRows_16).length = i - 748 by simp only [List.length_append, hl12, hl13, hl14, hl15, hl16]; omega]
private theorem lRows_getD_18 (i : ℕ) (hlo : 754 ≤ i) (hhi : i < 759) : lRows.getD i [] = lRows_18.getD (i - 754) [] := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  have houter : lRows.getD i [] = lG3.getD (i - 754) [] := by
    unfold lRows
    rw [getD_app_right _ lG3 [] _ (by simp only [List.length_append, lG0_len, lG1_len, lG2_len]; omega)]
    rw [show i - (lG0 ++ lG1 ++ lG2).length = i - 754 by simp only [List.length_append, lG0_len, lG1_len, lG2_len]]
  rw [houter]; unfold lG3
  rw [getD_app_left _ lRows_21 [] _ (by simp only [List.length_append, hl18, hl19, hl20]; omega), getD_app_left _ lRows_20 [] _ (by simp only [List.length_append, hl18, hl19]; omega), getD_app_left _ lRows_19 [] _ (by simp only [hl18]; omega)]
private theorem lRows_getD_19 (i : ℕ) (hlo : 759 ≤ i) (hhi : i < 763) : lRows.getD i [] = lRows_19.getD (i - 759) [] := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  have houter : lRows.getD i [] = lG3.getD (i - 754) [] := by
    unfold lRows
    rw [getD_app_right _ lG3 [] _ (by simp only [List.length_append, lG0_len, lG1_len, lG2_len]; omega)]
    rw [show i - (lG0 ++ lG1 ++ lG2).length = i - 754 by simp only [List.length_append, lG0_len, lG1_len, lG2_len]]
  rw [houter]; unfold lG3
  rw [getD_app_left _ lRows_21 [] _ (by simp only [List.length_append, hl18, hl19, hl20]; omega), getD_app_left _ lRows_20 [] _ (by simp only [List.length_append, hl18, hl19]; omega), getD_app_right _ lRows_19 [] _ (by simp only [hl18]; omega)]
  rw [show i - 754 - (lRows_18).length = i - 759 by simp only [hl18]; omega]
private theorem lRows_getD_20 (i : ℕ) (hlo : 763 ≤ i) (hhi : i < 768) : lRows.getD i [] = lRows_20.getD (i - 763) [] := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  have houter : lRows.getD i [] = lG3.getD (i - 754) [] := by
    unfold lRows
    rw [getD_app_right _ lG3 [] _ (by simp only [List.length_append, lG0_len, lG1_len, lG2_len]; omega)]
    rw [show i - (lG0 ++ lG1 ++ lG2).length = i - 754 by simp only [List.length_append, lG0_len, lG1_len, lG2_len]]
  rw [houter]; unfold lG3
  rw [getD_app_left _ lRows_21 [] _ (by simp only [List.length_append, hl18, hl19, hl20]; omega), getD_app_right _ lRows_20 [] _ (by simp only [List.length_append, hl18, hl19]; omega)]
  rw [show i - 754 - (lRows_18 ++ lRows_19).length = i - 763 by simp only [List.length_append, hl18, hl19]; omega]
private theorem lRows_getD_21 (i : ℕ) (hlo : 768 ≤ i) (hhi : i < 770) : lRows.getD i [] = lRows_21.getD (i - 768) [] := by
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ := lRows_len_all
  have houter : lRows.getD i [] = lG3.getD (i - 754) [] := by
    unfold lRows
    rw [getD_app_right _ lG3 [] _ (by simp only [List.length_append, lG0_len, lG1_len, lG2_len]; omega)]
    rw [show i - (lG0 ++ lG1 ++ lG2).length = i - 754 by simp only [List.length_append, lG0_len, lG1_len, lG2_len]]
  rw [houter]; unfold lG3
  rw [getD_app_right _ lRows_21 [] _ (by simp only [List.length_append, hl18, hl19, hl20]; omega)]
  rw [show i - 754 - (lRows_18 ++ lRows_19 ++ lRows_20).length = i - 768 by simp only [List.length_append, hl18, hl19, hl20]; omega]

theorem lOk (i : Fin 770) : checkLRow770 i.val (lRows.getD i.val []) = true := by
  by_cases h_0_22 : i.val < 712
  ·
    by_cases h_0_11 : i.val < 657
    ·
      by_cases h_0_5 : i.val < 440
      ·
        by_cases h_0_2 : i.val < 220
        ·
          rw [lRows_getD_0 i.val (by omega) (by omega)]; exact lOk_0 i (by omega) (by omega)
        ·
          rw [lRows_getD_1 i.val (by omega) (by omega)]; exact lOk_1 i (by omega) (by omega)
      ·
        by_cases h_2_5 : i.val < 589
        ·
          rw [lRows_getD_2 i.val (by omega) (by omega)]; exact lOk_2 i (by omega) (by omega)
        ·
          by_cases h_3_5 : i.val < 629
          ·
            rw [lRows_getD_3 i.val (by omega) (by omega)]; exact lOk_3 i (by omega) (by omega)
          ·
            rw [lRows_getD_4 i.val (by omega) (by omega)]; exact lOk_4 i (by omega) (by omega)
    ·
      by_cases h_5_11 : i.val < 695
      ·
        by_cases h_5_8 : i.val < 673
        ·
          rw [lRows_getD_5 i.val (by omega) (by omega)]; exact lOk_5 i (by omega) (by omega)
        ·
          by_cases h_6_8 : i.val < 684
          ·
            rw [lRows_getD_6 i.val (by omega) (by omega)]; exact lOk_6 i (by omega) (by omega)
          ·
            rw [lRows_getD_7 i.val (by omega) (by omega)]; exact lOk_7 i (by omega) (by omega)
      ·
        by_cases h_8_11 : i.val < 701
        ·
          rw [lRows_getD_8 i.val (by omega) (by omega)]; exact lOk_8 i (by omega) (by omega)
        ·
          by_cases h_9_11 : i.val < 707
          ·
            rw [lRows_getD_9 i.val (by omega) (by omega)]; exact lOk_9 i (by omega) (by omega)
          ·
            rw [lRows_getD_10 i.val (by omega) (by omega)]; exact lOk_10 i (by omega) (by omega)
  ·
    by_cases h_11_22 : i.val < 742
    ·
      by_cases h_11_16 : i.val < 724
      ·
        by_cases h_11_13 : i.val < 717
        ·
          rw [lRows_getD_11 i.val (by omega) (by omega)]; exact lOk_11 i (by omega) (by omega)
        ·
          rw [lRows_getD_12 i.val (by omega) (by omega)]; exact lOk_12 i (by omega) (by omega)
      ·
        by_cases h_13_16 : i.val < 731
        ·
          rw [lRows_getD_13 i.val (by omega) (by omega)]; exact lOk_13 i (by omega) (by omega)
        ·
          by_cases h_14_16 : i.val < 737
          ·
            rw [lRows_getD_14 i.val (by omega) (by omega)]; exact lOk_14 i (by omega) (by omega)
          ·
            rw [lRows_getD_15 i.val (by omega) (by omega)]; exact lOk_15 i (by omega) (by omega)
    ·
      by_cases h_16_22 : i.val < 759
      ·
        by_cases h_16_19 : i.val < 748
        ·
          rw [lRows_getD_16 i.val (by omega) (by omega)]; exact lOk_16 i (by omega) (by omega)
        ·
          by_cases h_17_19 : i.val < 754
          ·
            rw [lRows_getD_17 i.val (by omega) (by omega)]; exact lOk_17 i (by omega) (by omega)
          ·
            rw [lRows_getD_18 i.val (by omega) (by omega)]; exact lOk_18 i (by omega) (by omega)
      ·
        by_cases h_19_22 : i.val < 763
        ·
          rw [lRows_getD_19 i.val (by omega) (by omega)]; exact lOk_19 i (by omega) (by omega)
        ·
          by_cases h_20_22 : i.val < 768
          ·
            rw [lRows_getD_20 i.val (by omega) (by omega)]; exact lOk_20 i (by omega) (by omega)
          ·
            rw [lRows_getD_21 i.val (by omega) (by omega)]; exact lOk_21 i (by omega) (by omega)

theorem luOk (i c : Fin 770) : ((lRows.getD i.val []).map fun p => (p.2 : ZMod 1009) * (evalSparseList (uRows.getD p.1 []) c.val : ZMod 1009)).sum = matM (rperm i) (cperm c) := by
  by_cases h_0_22 : i.val < 712
  ·
    by_cases h_0_11 : i.val < 657
    ·
      by_cases h_0_5 : i.val < 440
      ·
        by_cases h_0_2 : i.val < 220
        ·
          rw [lRows_getD_0 i.val (by omega) (by omega)]; exact luOk_0 i (by omega) (by omega) c
        ·
          rw [lRows_getD_1 i.val (by omega) (by omega)]; exact luOk_1 i (by omega) (by omega) c
      ·
        by_cases h_2_5 : i.val < 589
        ·
          rw [lRows_getD_2 i.val (by omega) (by omega)]; exact luOk_2 i (by omega) (by omega) c
        ·
          by_cases h_3_5 : i.val < 629
          ·
            rw [lRows_getD_3 i.val (by omega) (by omega)]; exact luOk_3 i (by omega) (by omega) c
          ·
            rw [lRows_getD_4 i.val (by omega) (by omega)]; exact luOk_4 i (by omega) (by omega) c
    ·
      by_cases h_5_11 : i.val < 695
      ·
        by_cases h_5_8 : i.val < 673
        ·
          rw [lRows_getD_5 i.val (by omega) (by omega)]; exact luOk_5 i (by omega) (by omega) c
        ·
          by_cases h_6_8 : i.val < 684
          ·
            rw [lRows_getD_6 i.val (by omega) (by omega)]; exact luOk_6 i (by omega) (by omega) c
          ·
            rw [lRows_getD_7 i.val (by omega) (by omega)]; exact luOk_7 i (by omega) (by omega) c
      ·
        by_cases h_8_11 : i.val < 701
        ·
          rw [lRows_getD_8 i.val (by omega) (by omega)]; exact luOk_8 i (by omega) (by omega) c
        ·
          by_cases h_9_11 : i.val < 707
          ·
            rw [lRows_getD_9 i.val (by omega) (by omega)]; exact luOk_9 i (by omega) (by omega) c
          ·
            rw [lRows_getD_10 i.val (by omega) (by omega)]; exact luOk_10 i (by omega) (by omega) c
  ·
    by_cases h_11_22 : i.val < 742
    ·
      by_cases h_11_16 : i.val < 724
      ·
        by_cases h_11_13 : i.val < 717
        ·
          rw [lRows_getD_11 i.val (by omega) (by omega)]; exact luOk_11 i (by omega) (by omega) c
        ·
          rw [lRows_getD_12 i.val (by omega) (by omega)]; exact luOk_12 i (by omega) (by omega) c
      ·
        by_cases h_13_16 : i.val < 731
        ·
          rw [lRows_getD_13 i.val (by omega) (by omega)]; exact luOk_13 i (by omega) (by omega) c
        ·
          by_cases h_14_16 : i.val < 737
          ·
            rw [lRows_getD_14 i.val (by omega) (by omega)]; exact luOk_14 i (by omega) (by omega) c
          ·
            rw [lRows_getD_15 i.val (by omega) (by omega)]; exact luOk_15 i (by omega) (by omega) c
    ·
      by_cases h_16_22 : i.val < 759
      ·
        by_cases h_16_19 : i.val < 748
        ·
          rw [lRows_getD_16 i.val (by omega) (by omega)]; exact luOk_16 i (by omega) (by omega) c
        ·
          by_cases h_17_19 : i.val < 754
          ·
            rw [lRows_getD_17 i.val (by omega) (by omega)]; exact luOk_17 i (by omega) (by omega) c
          ·
            rw [lRows_getD_18 i.val (by omega) (by omega)]; exact luOk_18 i (by omega) (by omega) c
      ·
        by_cases h_19_22 : i.val < 763
        ·
          rw [lRows_getD_19 i.val (by omega) (by omega)]; exact luOk_19 i (by omega) (by omega) c
        ·
          by_cases h_20_22 : i.val < 768
          ·
            rw [lRows_getD_20 i.val (by omega) (by omega)]; exact luOk_20 i (by omega) (by omega) c
          ·
            rw [lRows_getD_21 i.val (by omega) (by omega)]; exact luOk_21 i (by omega) (by omega) c

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  rw [reduceMat_det]
  by_contra hdet
  obtain ⟨y, hy_ne, hy_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x : Fin 490 → ZMod 1009 := fun j => match pivot.symm j with | Sum.inl r => y r | Sum.inr _ => 0
  have hx_zero : reduceMat 1009 rowMatrix *ᵥ x = 0 := by
    ext r; have hr := congrFun hy_zero r
    change (∑ j : Fin 490, (rowMatrix r j : ZMod 1009) * x j) = 0
    have hre := Equiv.sum_comp pivot (fun j : Fin 490 => (rowMatrix r j : ZMod 1009) * x j)
    rw [← hre, Fintype.sum_sum_type]
    simp [x, Equiv.symm_apply_apply]
    exact hr
  have hfree : ∀ f : Fin 22, x (pivot (Sum.inr f)) = 0 := by intro f; simp [x, Equiv.symm_apply_apply]
  have hc_zero := zero_of_lu_770 matM rperm cperm lRows uRows lOk uOk luOk (bernLift cols x) (matM_mulVec_bernLift_zero x hx_zero hfree)
  apply hy_ne; ext r
  let j0 := pivot (Sum.inl r)
  have hcol := b5Inv_bernLift cols cols_par x (cols j0).s ((cols j0).v / 2) ((cols j0).u / 2) (by have := (cols j0).bound; omega) (by have := (cols_par j0).2.2; omega) (by have := cols_ub j0; omega)
  simp only [hc_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hcol
  have hterm : ∀ j : Fin 490, (if (cols j).s = (cols j0).s ∧ (cols j).v = 2 * ((cols j0).v / 2) ∧ (cols j).u = 2 * ((cols j0).u / 2) then x j else 0) = if j = j0 then x j0 else 0 := by
    intro j; have hve : 2 * ((cols j0).v / 2) = (cols j0).v := by have := (cols_par j0).2.1; omega
    have hue : 2 * ((cols j0).u / 2) = (cols j0).u := by have := (cols_par j0).1; omega
    by_cases hj : j = j0
    · subst hj; simp [hve, hue]
    · rw [ite_eq_right hj, ite_eq_right]; intro ⟨hs, hv, hu⟩
      exact hj (cols_eq_of_uvs j j0 (by omega) (by omega) hs)
  simp_rw [hterm] at hcol; rw [Finset.sum_ite_eq' Finset.univ j0, ite_eq_left (Finset.mem_univ _)] at hcol
  simpa [x, j0, Equiv.symm_apply_apply] using hcol.symm

def system : MonomialSystem 5 3 2 1009 where
  n := 13
  N := 490
  R := 468
  free := 22
  A := 4
  B := 2
  hn := by decide
  hA := by decide
  hB := by decide
  cols := cols
  U := rowMatrix
  comb := exactCover_ok.choose
  cover := exactCover_ok.choose_spec
  pivot := pivot
  pivot_nonzero := pivot_nonzero_ok
  W := 20
  hw := checkWeightLeN_sound 5 3 2 20 colsList colsList_len weightLe_ok
  budget := by decide
  lo := -26
  hi := 8
  exponent_bounds := checkExpBoundsN_sound 3 (-26) (8) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok', List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)

theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 34 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt (by ext x; have := congrArg (x ∈ ·) top_ok'; simp only [topColumns, MonomialSystem.top, system, topIndices] at this ⊢; exact Iff.of_eq this) (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b
theorem value1_formula (a b : ZMod 1009) : system.value kernel1 a b = evalHomogFrom poly1 0 34 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt (by ext x; have := congrArg (x ∈ ·) top_ok'; simp only [topColumns, MonomialSystem.top, system, topIndices] at this ⊢; exact Iff.of_eq this) (fun _ => ⟨rfl, rfl⟩) kernel1List poly1 poly1_acc a b

theorem infinity_nonzero : system.value kernel0 1 0 ≠ 0 := by
  rw [value0_formula, evalHomogFrom_one_zero poly0 0 34 (by decide) (by decide)]; decide

theorem projective_covered : ∀ a b : ZMod 1009, a ≠ 0 ∨ b ≠ 0 →
    ∃ (sys : MonomialSystem 5 3 2 1009) (z : Fin sys.N → ZMod 1009), reduceMat 1009 sys.U *ᵥ z = 0 ∧ sys.value z a b ≠ 0 := by
  apply coverage_from_representatives
  · intro t; obtain ⟨p, hp, hne⟩ := affine_nonzero t
    simp only [coverPolysRev, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [← poly0_rev] at hne; refine ⟨system, kernel0, kernel0_ok, ?_⟩; rw [value0_formula, show 34 = poly0.length - 1 by decide]; rwa [← evalHornerRev_sound poly0 t]
    · rw [← poly1_rev] at hne; refine ⟨system, kernel1, kernel1_ok, ?_⟩; rw [value1_formula, show 34 = poly1.length - 1 by decide]; rwa [← evalHornerRev_sound poly1 t]
  · exact ⟨system, kernel0, kernel0_ok, infinity_nonzero⟩

theorem no_centered {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles = ∅) (hGP : G.poles = ∅)
    (hj : (exceptional (centeredLabels 5) (centeredLabels 3) F G).card ≤ 1)
    (hD : G.M = 2 * F.M) : False :=
  no_centered_of_projective_exclusion 5 3 2 1009 F G hFP hGP hj (by decide) hD (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerBernsteinK5L3D2

#print axioms Conjectures.Erdos.P931.IntegerBernsteinK5L3D2.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerBernsteinK5L3D2.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerBernsteinK5L3D2.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerBernsteinK5L3D2.kernel1_ok
#print axioms Conjectures.Erdos.P931.IntegerBernsteinK5L3D2.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerBernsteinK5L3D2.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerBernsteinK5L3D2.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerBernsteinK5L3D2.no_centered
