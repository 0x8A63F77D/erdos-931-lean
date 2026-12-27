module
public import Erdos931.FiveThree.Case1.FiveThreeCase1Data

@[expose] public section

/-! Kernel check of Case 1 matrix binding, inverse bounds, and `M * N = I mod 1009` for rows `0..61`. -/

namespace Conjectures.Erdos.P931
open Packed53.Width30

theorem case1NBound_0_ok : checkLimbBound 1009 367 (case1NPacked.getD 0 0) = true := case1Bound (by decide)
def case1MRow_0 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 0 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_0_bind : case1MRow_0 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 0 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_0_ok : checkLimbs 1009 367 0 0 (spComb 0 case1MRow_0 case1NPacked) = true := case1Product (cached tabU0 tabV4 tabS21 (by decide +kernel))

theorem case1NBound_1_ok : checkLimbBound 1009 367 (case1NPacked.getD 1 0) = true := case1Bound (by decide)
def case1MRow_1 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 1 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_1_bind : case1MRow_1 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 1 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_1_ok : checkLimbs 1009 367 1 0 (spComb 0 case1MRow_1 case1NPacked) = true := case1Product (cached tabU0 tabV4 tabS22 (by decide +kernel))

theorem case1NBound_2_ok : checkLimbBound 1009 367 (case1NPacked.getD 2 0) = true := case1Bound (by decide)
def case1MRow_2 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 2 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_2_bind : case1MRow_2 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 2 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_2_ok : checkLimbs 1009 367 2 0 (spComb 0 case1MRow_2 case1NPacked) = true := case1Product (cached tabU0 tabV4 tabS23 (by decide +kernel))

theorem case1NBound_3_ok : checkLimbBound 1009 367 (case1NPacked.getD 3 0) = true := case1Bound (by decide)
def case1MRow_3 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 3 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_3_bind : case1MRow_3 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 3 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_3_ok : checkLimbs 1009 367 3 0 (spComb 0 case1MRow_3 case1NPacked) = true := case1Product (cached tabU0 tabV4 tabS24 (by decide +kernel))

theorem case1NBound_4_ok : checkLimbBound 1009 367 (case1NPacked.getD 4 0) = true := case1Bound (by decide)
def case1MRow_4 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 4 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_4_bind : case1MRow_4 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 4 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_4_ok : checkLimbs 1009 367 4 0 (spComb 0 case1MRow_4 case1NPacked) = true := case1Product (cached tabU0 tabV4 tabS25 (by decide +kernel))

theorem case1NBound_5_ok : checkLimbBound 1009 367 (case1NPacked.getD 5 0) = true := case1Bound (by decide)
def case1MRow_5 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 5 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_5_bind : case1MRow_5 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 5 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_5_ok : checkLimbs 1009 367 5 0 (spComb 0 case1MRow_5 case1NPacked) = true := case1Product (cached tabU0 tabV4 tabS26 (by decide +kernel))

theorem case1NBound_6_ok : checkLimbBound 1009 367 (case1NPacked.getD 6 0) = true := case1Bound (by decide)
def case1MRow_6 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 6 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_6_bind : case1MRow_6 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 6 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_6_ok : checkLimbs 1009 367 6 0 (spComb 0 case1MRow_6 case1NPacked) = true := case1Product (cached tabU0 tabV4 tabS34 (by decide +kernel))

theorem case1NBound_7_ok : checkLimbBound 1009 367 (case1NPacked.getD 7 0) = true := case1Bound (by decide)
def case1MRow_7 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 7 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_7_bind : case1MRow_7 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 7 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_7_ok : checkLimbs 1009 367 7 0 (spComb 0 case1MRow_7 case1NPacked) = true := case1Product (cached tabU0 tabV4 tabS35 (by decide +kernel))

theorem case1NBound_8_ok : checkLimbBound 1009 367 (case1NPacked.getD 8 0) = true := case1Bound (by decide)
def case1MRow_8 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 8 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_8_bind : case1MRow_8 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 8 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_8_ok : checkLimbs 1009 367 8 0 (spComb 0 case1MRow_8 case1NPacked) = true := case1Product (cached tabU0 tabV4 tabS36 (by decide +kernel))

theorem case1NBound_9_ok : checkLimbBound 1009 367 (case1NPacked.getD 9 0) = true := case1Bound (by decide)
def case1MRow_9 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 9 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_9_bind : case1MRow_9 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 9 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_9_ok : checkLimbs 1009 367 9 0 (spComb 0 case1MRow_9 case1NPacked) = true := case1Product (cached tabU0 tabV5 tabS21 (by decide +kernel))

theorem case1NBound_10_ok : checkLimbBound 1009 367 (case1NPacked.getD 10 0) = true := case1Bound (by decide)
def case1MRow_10 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 10 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_10_bind : case1MRow_10 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 10 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_10_ok : checkLimbs 1009 367 10 0 (spComb 0 case1MRow_10 case1NPacked) = true := case1Product (cached tabU0 tabV5 tabS22 (by decide +kernel))

theorem case1NBound_11_ok : checkLimbBound 1009 367 (case1NPacked.getD 11 0) = true := case1Bound (by decide)
def case1MRow_11 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 11 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_11_bind : case1MRow_11 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 11 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_11_ok : checkLimbs 1009 367 11 0 (spComb 0 case1MRow_11 case1NPacked) = true := case1Product (cached tabU0 tabV5 tabS23 (by decide +kernel))

theorem case1NBound_12_ok : checkLimbBound 1009 367 (case1NPacked.getD 12 0) = true := case1Bound (by decide)
def case1MRow_12 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 12 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_12_bind : case1MRow_12 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 12 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_12_ok : checkLimbs 1009 367 12 0 (spComb 0 case1MRow_12 case1NPacked) = true := case1Product (cached tabU0 tabV5 tabS24 (by decide +kernel))

theorem case1NBound_13_ok : checkLimbBound 1009 367 (case1NPacked.getD 13 0) = true := case1Bound (by decide)
def case1MRow_13 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 13 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_13_bind : case1MRow_13 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 13 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_13_ok : checkLimbs 1009 367 13 0 (spComb 0 case1MRow_13 case1NPacked) = true := case1Product (cached tabU0 tabV5 tabS34 (by decide +kernel))

theorem case1NBound_14_ok : checkLimbBound 1009 367 (case1NPacked.getD 14 0) = true := case1Bound (by decide)
def case1MRow_14 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 14 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_14_bind : case1MRow_14 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 14 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_14_ok : checkLimbs 1009 367 14 0 (spComb 0 case1MRow_14 case1NPacked) = true := case1Product (cached tabU0 tabV5 tabS62 (by decide +kernel))

theorem case1NBound_15_ok : checkLimbBound 1009 367 (case1NPacked.getD 15 0) = true := case1Bound (by decide)
def case1MRow_15 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 15 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_15_bind : case1MRow_15 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 15 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_15_ok : checkLimbs 1009 367 15 0 (spComb 0 case1MRow_15 case1NPacked) = true := case1Product (cached tabU0 tabV6 tabS21 (by decide +kernel))

theorem case1NBound_16_ok : checkLimbBound 1009 367 (case1NPacked.getD 16 0) = true := case1Bound (by decide)
def case1MRow_16 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 16 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_16_bind : case1MRow_16 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 16 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_16_ok : checkLimbs 1009 367 16 0 (spComb 0 case1MRow_16 case1NPacked) = true := case1Product (cached tabU0 tabV6 tabS22 (by decide +kernel))

theorem case1NBound_17_ok : checkLimbBound 1009 367 (case1NPacked.getD 17 0) = true := case1Bound (by decide)
def case1MRow_17 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 17 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_17_bind : case1MRow_17 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 17 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_17_ok : checkLimbs 1009 367 17 0 (spComb 0 case1MRow_17 case1NPacked) = true := case1Product (cached tabU0 tabV6 tabS62 (by decide +kernel))

theorem case1NBound_18_ok : checkLimbBound 1009 367 (case1NPacked.getD 18 0) = true := case1Bound (by decide)
def case1MRow_18 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 18 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_18_bind : case1MRow_18 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 18 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_18_ok : checkLimbs 1009 367 18 0 (spComb 0 case1MRow_18 case1NPacked) = true := case1Product (cached tabU0 tabV6 tabS63 (by decide +kernel))

theorem case1NBound_19_ok : checkLimbBound 1009 367 (case1NPacked.getD 19 0) = true := case1Bound (by decide)
def case1MRow_19 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 19 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_19_bind : case1MRow_19 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 19 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_19_ok : checkLimbs 1009 367 19 0 (spComb 0 case1MRow_19 case1NPacked) = true := case1Product (cached tabU0 tabV7 tabS62 (by decide +kernel))

theorem case1NBound_20_ok : checkLimbBound 1009 367 (case1NPacked.getD 20 0) = true := case1Bound (by decide)
def case1MRow_20 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 20 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_20_bind : case1MRow_20 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 20 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_20_ok : checkLimbs 1009 367 20 0 (spComb 0 case1MRow_20 case1NPacked) = true := case1Product (cached tabU0 tabV7 tabS63 (by decide +kernel))

theorem case1NBound_21_ok : checkLimbBound 1009 367 (case1NPacked.getD 21 0) = true := case1Bound (by decide)
def case1MRow_21 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 21 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_21_bind : case1MRow_21 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 21 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_21_ok : checkLimbs 1009 367 21 0 (spComb 0 case1MRow_21 case1NPacked) = true := case1Product (cached tabU0 tabV7 tabS64 (by decide +kernel))

theorem case1NBound_22_ok : checkLimbBound 1009 367 (case1NPacked.getD 22 0) = true := case1Bound (by decide)
def case1MRow_22 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 22 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_22_bind : case1MRow_22 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 22 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_22_ok : checkLimbs 1009 367 22 0 (spComb 0 case1MRow_22 case1NPacked) = true := case1Product (cached tabU0 tabV8 tabS62 (by decide +kernel))

theorem case1NBound_23_ok : checkLimbBound 1009 367 (case1NPacked.getD 23 0) = true := case1Bound (by decide)
def case1MRow_23 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 23 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_23_bind : case1MRow_23 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 23 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_23_ok : checkLimbs 1009 367 23 0 (spComb 0 case1MRow_23 case1NPacked) = true := case1Product (cached tabU0 tabV8 tabS63 (by decide +kernel))

theorem case1NBound_24_ok : checkLimbBound 1009 367 (case1NPacked.getD 24 0) = true := case1Bound (by decide)
def case1MRow_24 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 24 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_24_bind : case1MRow_24 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 24 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_24_ok : checkLimbs 1009 367 24 0 (spComb 0 case1MRow_24 case1NPacked) = true := case1Product (cached tabU0 tabV8 tabS64 (by decide +kernel))

theorem case1NBound_25_ok : checkLimbBound 1009 367 (case1NPacked.getD 25 0) = true := case1Bound (by decide)
def case1MRow_25 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 25 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_25_bind : case1MRow_25 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 25 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_25_ok : checkLimbs 1009 367 25 0 (spComb 0 case1MRow_25 case1NPacked) = true := case1Product (cached tabU0 tabV8 tabS65 (by decide +kernel))

theorem case1NBound_26_ok : checkLimbBound 1009 367 (case1NPacked.getD 26 0) = true := case1Bound (by decide)
def case1MRow_26 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 26 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_26_bind : case1MRow_26 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 26 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_26_ok : checkLimbs 1009 367 26 0 (spComb 0 case1MRow_26 case1NPacked) = true := case1Product (cached tabU0 tabV8 tabS58 (by decide +kernel))

theorem case1NBound_27_ok : checkLimbBound 1009 367 (case1NPacked.getD 27 0) = true := case1Bound (by decide)
def case1MRow_27 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 27 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_27_bind : case1MRow_27 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 27 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_27_ok : checkLimbs 1009 367 27 0 (spComb 0 case1MRow_27 case1NPacked) = true := case1Product (cached tabU0 tabV9 tabS62 (by decide +kernel))

theorem case1NBound_28_ok : checkLimbBound 1009 367 (case1NPacked.getD 28 0) = true := case1Bound (by decide)
def case1MRow_28 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 28 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_28_bind : case1MRow_28 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 28 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_28_ok : checkLimbs 1009 367 28 0 (spComb 0 case1MRow_28 case1NPacked) = true := case1Product (cached tabU0 tabV9 tabS63 (by decide +kernel))

theorem case1NBound_29_ok : checkLimbBound 1009 367 (case1NPacked.getD 29 0) = true := case1Bound (by decide)
def case1MRow_29 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 29 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_29_bind : case1MRow_29 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 29 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_29_ok : checkLimbs 1009 367 29 0 (spComb 0 case1MRow_29 case1NPacked) = true := case1Product (cached tabU0 tabV9 tabS64 (by decide +kernel))

theorem case1NBound_30_ok : checkLimbBound 1009 367 (case1NPacked.getD 30 0) = true := case1Bound (by decide)
def case1MRow_30 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 30 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_30_bind : case1MRow_30 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 30 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_30_ok : checkLimbs 1009 367 30 0 (spComb 0 case1MRow_30 case1NPacked) = true := case1Product (cached tabU0 tabV9 tabS65 (by decide +kernel))

theorem case1NBound_31_ok : checkLimbBound 1009 367 (case1NPacked.getD 31 0) = true := case1Bound (by decide)
def case1MRow_31 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 31 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_31_bind : case1MRow_31 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 31 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_31_ok : checkLimbs 1009 367 31 0 (spComb 0 case1MRow_31 case1NPacked) = true := case1Product (cached tabU0 tabV9 tabS66 (by decide +kernel))

theorem case1NBound_32_ok : checkLimbBound 1009 367 (case1NPacked.getD 32 0) = true := case1Bound (by decide)
def case1MRow_32 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 32 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_32_bind : case1MRow_32 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 32 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_32_ok : checkLimbs 1009 367 32 0 (spComb 0 case1MRow_32 case1NPacked) = true := case1Product (cached tabU0 tabV9 tabS58 (by decide +kernel))

theorem case1NBound_33_ok : checkLimbBound 1009 367 (case1NPacked.getD 33 0) = true := case1Bound (by decide)
def case1MRow_33 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 33 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_33_bind : case1MRow_33 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 33 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_33_ok : checkLimbs 1009 367 33 0 (spComb 0 case1MRow_33 case1NPacked) = true := case1Product (cached tabU0 tabV9 tabS59 (by decide +kernel))

theorem case1NBound_34_ok : checkLimbBound 1009 367 (case1NPacked.getD 34 0) = true := case1Bound (by decide)
def case1MRow_34 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 34 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_34_bind : case1MRow_34 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 34 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_34_ok : checkLimbs 1009 367 34 0 (spComb 0 case1MRow_34 case1NPacked) = true := case1Product (cached tabU0 tabV10 tabS62 (by decide +kernel))

theorem case1NBound_35_ok : checkLimbBound 1009 367 (case1NPacked.getD 35 0) = true := case1Bound (by decide)
def case1MRow_35 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 35 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_35_bind : case1MRow_35 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 35 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_35_ok : checkLimbs 1009 367 35 0 (spComb 0 case1MRow_35 case1NPacked) = true := case1Product (cached tabU0 tabV10 tabS63 (by decide +kernel))

theorem case1NBound_36_ok : checkLimbBound 1009 367 (case1NPacked.getD 36 0) = true := case1Bound (by decide)
def case1MRow_36 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 36 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_36_bind : case1MRow_36 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 36 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_36_ok : checkLimbs 1009 367 36 0 (spComb 0 case1MRow_36 case1NPacked) = true := case1Product (cached tabU0 tabV10 tabS64 (by decide +kernel))

theorem case1NBound_37_ok : checkLimbBound 1009 367 (case1NPacked.getD 37 0) = true := case1Bound (by decide)
def case1MRow_37 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 37 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_37_bind : case1MRow_37 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 37 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_37_ok : checkLimbs 1009 367 37 0 (spComb 0 case1MRow_37 case1NPacked) = true := case1Product (cached tabU0 tabV10 tabS65 (by decide +kernel))

theorem case1NBound_38_ok : checkLimbBound 1009 367 (case1NPacked.getD 38 0) = true := case1Bound (by decide)
def case1MRow_38 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 38 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_38_bind : case1MRow_38 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 38 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_38_ok : checkLimbs 1009 367 38 0 (spComb 0 case1MRow_38 case1NPacked) = true := case1Product (cached tabU0 tabV10 tabS66 (by decide +kernel))

theorem case1NBound_39_ok : checkLimbBound 1009 367 (case1NPacked.getD 39 0) = true := case1Bound (by decide)
def case1MRow_39 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 39 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_39_bind : case1MRow_39 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 39 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_39_ok : checkLimbs 1009 367 39 0 (spComb 0 case1MRow_39 case1NPacked) = true := case1Product (cached tabU0 tabV10 tabS67 (by decide +kernel))

theorem case1NBound_40_ok : checkLimbBound 1009 367 (case1NPacked.getD 40 0) = true := case1Bound (by decide)
def case1MRow_40 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 40 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_40_bind : case1MRow_40 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 40 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_40_ok : checkLimbs 1009 367 40 0 (spComb 0 case1MRow_40 case1NPacked) = true := case1Product (cached tabU0 tabV10 tabS58 (by decide +kernel))

theorem case1NBound_41_ok : checkLimbBound 1009 367 (case1NPacked.getD 41 0) = true := case1Bound (by decide)
def case1MRow_41 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 41 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_41_bind : case1MRow_41 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 41 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_41_ok : checkLimbs 1009 367 41 0 (spComb 0 case1MRow_41 case1NPacked) = true := case1Product (cached tabU0 tabV10 tabS59 (by decide +kernel))

theorem case1NBound_42_ok : checkLimbBound 1009 367 (case1NPacked.getD 42 0) = true := case1Bound (by decide)
def case1MRow_42 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 42 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_42_bind : case1MRow_42 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 42 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_42_ok : checkLimbs 1009 367 42 0 (spComb 0 case1MRow_42 case1NPacked) = true := case1Product (cached tabU0 tabV10 tabS60 (by decide +kernel))

theorem case1NBound_43_ok : checkLimbBound 1009 367 (case1NPacked.getD 43 0) = true := case1Bound (by decide)
def case1MRow_43 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 43 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_43_bind : case1MRow_43 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 43 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_43_ok : checkLimbs 1009 367 43 0 (spComb 0 case1MRow_43 case1NPacked) = true := case1Product (cached tabU0 tabV11 tabS62 (by decide +kernel))

theorem case1NBound_44_ok : checkLimbBound 1009 367 (case1NPacked.getD 44 0) = true := case1Bound (by decide)
def case1MRow_44 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 44 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_44_bind : case1MRow_44 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 44 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_44_ok : checkLimbs 1009 367 44 0 (spComb 0 case1MRow_44 case1NPacked) = true := case1Product (cached tabU0 tabV11 tabS63 (by decide +kernel))

theorem case1NBound_45_ok : checkLimbBound 1009 367 (case1NPacked.getD 45 0) = true := case1Bound (by decide)
def case1MRow_45 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 45 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_45_bind : case1MRow_45 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 45 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_45_ok : checkLimbs 1009 367 45 0 (spComb 0 case1MRow_45 case1NPacked) = true := case1Product (cached tabU0 tabV11 tabS64 (by decide +kernel))

theorem case1NBound_46_ok : checkLimbBound 1009 367 (case1NPacked.getD 46 0) = true := case1Bound (by decide)
def case1MRow_46 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 46 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_46_bind : case1MRow_46 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 46 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_46_ok : checkLimbs 1009 367 46 0 (spComb 0 case1MRow_46 case1NPacked) = true := case1Product (cached tabU0 tabV11 tabS65 (by decide +kernel))

theorem case1NBound_47_ok : checkLimbBound 1009 367 (case1NPacked.getD 47 0) = true := case1Bound (by decide)
def case1MRow_47 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 47 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_47_bind : case1MRow_47 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 47 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_47_ok : checkLimbs 1009 367 47 0 (spComb 0 case1MRow_47 case1NPacked) = true := case1Product (cached tabU0 tabV11 tabS66 (by decide +kernel))

theorem case1NBound_48_ok : checkLimbBound 1009 367 (case1NPacked.getD 48 0) = true := case1Bound (by decide)
def case1MRow_48 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 48 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_48_bind : case1MRow_48 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 48 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_48_ok : checkLimbs 1009 367 48 0 (spComb 0 case1MRow_48 case1NPacked) = true := case1Product (cached tabU0 tabV11 tabS67 (by decide +kernel))

theorem case1NBound_49_ok : checkLimbBound 1009 367 (case1NPacked.getD 49 0) = true := case1Bound (by decide)
def case1MRow_49 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 49 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_49_bind : case1MRow_49 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 49 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_49_ok : checkLimbs 1009 367 49 0 (spComb 0 case1MRow_49 case1NPacked) = true := case1Product (cached tabU0 tabV11 tabS68 (by decide +kernel))

theorem case1NBound_50_ok : checkLimbBound 1009 367 (case1NPacked.getD 50 0) = true := case1Bound (by decide)
def case1MRow_50 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 50 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_50_bind : case1MRow_50 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 50 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_50_ok : checkLimbs 1009 367 50 0 (spComb 0 case1MRow_50 case1NPacked) = true := case1Product (cached tabU0 tabV11 tabS73 (by decide +kernel))

theorem case1NBound_51_ok : checkLimbBound 1009 367 (case1NPacked.getD 51 0) = true := case1Bound (by decide)
def case1MRow_51 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 51 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_51_bind : case1MRow_51 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 51 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_51_ok : checkLimbs 1009 367 51 0 (spComb 0 case1MRow_51 case1NPacked) = true := case1Product (cached tabU0 tabV11 tabS74 (by decide +kernel))

theorem case1NBound_52_ok : checkLimbBound 1009 367 (case1NPacked.getD 52 0) = true := case1Bound (by decide)
def case1MRow_52 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 52 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_52_bind : case1MRow_52 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 52 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_52_ok : checkLimbs 1009 367 52 0 (spComb 0 case1MRow_52 case1NPacked) = true := case1Product (cached tabU0 tabV11 tabS58 (by decide +kernel))

theorem case1NBound_53_ok : checkLimbBound 1009 367 (case1NPacked.getD 53 0) = true := case1Bound (by decide)
def case1MRow_53 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 53 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_53_bind : case1MRow_53 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 53 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_53_ok : checkLimbs 1009 367 53 0 (spComb 0 case1MRow_53 case1NPacked) = true := case1Product (cached tabU0 tabV11 tabS59 (by decide +kernel))

theorem case1NBound_54_ok : checkLimbBound 1009 367 (case1NPacked.getD 54 0) = true := case1Bound (by decide)
def case1MRow_54 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 54 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_54_bind : case1MRow_54 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 54 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_54_ok : checkLimbs 1009 367 54 0 (spComb 0 case1MRow_54 case1NPacked) = true := case1Product (cached tabU0 tabV11 tabS60 (by decide +kernel))

theorem case1NBound_55_ok : checkLimbBound 1009 367 (case1NPacked.getD 55 0) = true := case1Bound (by decide)
def case1MRow_55 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 55 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_55_bind : case1MRow_55 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 55 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_55_ok : checkLimbs 1009 367 55 0 (spComb 0 case1MRow_55 case1NPacked) = true := case1Product (cached tabU0 tabV11 tabS61 (by decide +kernel))

theorem case1NBound_56_ok : checkLimbBound 1009 367 (case1NPacked.getD 56 0) = true := case1Bound (by decide)
def case1MRow_56 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 56 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_56_bind : case1MRow_56 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 56 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_56_ok : checkLimbs 1009 367 56 0 (spComb 0 case1MRow_56 case1NPacked) = true := case1Product (cached tabU0 tabV11 tabS69 (by decide +kernel))

theorem case1NBound_57_ok : checkLimbBound 1009 367 (case1NPacked.getD 57 0) = true := case1Bound (by decide)
def case1MRow_57 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 57 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_57_bind : case1MRow_57 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 57 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_57_ok : checkLimbs 1009 367 57 0 (spComb 0 case1MRow_57 case1NPacked) = true := case1Product (cached tabU2 tabV4 tabS21 (by decide +kernel))

theorem case1NBound_58_ok : checkLimbBound 1009 367 (case1NPacked.getD 58 0) = true := case1Bound (by decide)
def case1MRow_58 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 58 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_58_bind : case1MRow_58 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 58 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_58_ok : checkLimbs 1009 367 58 0 (spComb 0 case1MRow_58 case1NPacked) = true := case1Product (cached tabU2 tabV4 tabS22 (by decide +kernel))

theorem case1NBound_59_ok : checkLimbBound 1009 367 (case1NPacked.getD 59 0) = true := case1Bound (by decide)
def case1MRow_59 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 59 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_59_bind : case1MRow_59 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 59 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_59_ok : checkLimbs 1009 367 59 0 (spComb 0 case1MRow_59 case1NPacked) = true := case1Product (cached tabU2 tabV4 tabS23 (by decide +kernel))

theorem case1NBound_60_ok : checkLimbBound 1009 367 (case1NPacked.getD 60 0) = true := case1Bound (by decide)
def case1MRow_60 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 60 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_60_bind : case1MRow_60 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 60 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_60_ok : checkLimbs 1009 367 60 0 (spComb 0 case1MRow_60 case1NPacked) = true := case1Product (cached tabU2 tabV4 tabS24 (by decide +kernel))

theorem case1NBound_61_ok : checkLimbBound 1009 367 (case1NPacked.getD 61 0) = true := case1Bound (by decide)
def case1MRow_61 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 61 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_61_bind : case1MRow_61 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 61 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_61_ok : checkLimbs 1009 367 61 0 (spComb 0 case1MRow_61 case1NPacked) = true := case1Product (cached tabU2 tabV5 tabS21 (by decide +kernel))

end Conjectures.Erdos.P931
