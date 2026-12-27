module
public import Erdos931.FiveThree.Case11.FiveThreeCase11Data

@[expose] public section

namespace Conjectures.Erdos.P931
open Packed53.Width30

def case11MRow_0 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 0 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_0_bind : case11MRow_0 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 0 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_0_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 0 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_0_ok : checkLimbsB 30 1073741824 1009 343 0 0 (spComb 0 case11MRow_0 case11NPacked) = true := case11Product (cached tabU1 tabV0 tabS21 (by decide +kernel))

def case11MRow_1 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 1 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_1_bind : case11MRow_1 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 1 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_1_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 1 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_1_ok : checkLimbsB 30 1073741824 1009 343 1 0 (spComb 0 case11MRow_1 case11NPacked) = true := case11Product (cached tabU1 tabV0 tabS22 (by decide +kernel))

def case11MRow_2 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 2 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_2_bind : case11MRow_2 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 2 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_2_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 2 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_2_ok : checkLimbsB 30 1073741824 1009 343 2 0 (spComb 0 case11MRow_2 case11NPacked) = true := case11Product (cached tabU1 tabV0 tabS23 (by decide +kernel))

def case11MRow_3 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 3 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_3_bind : case11MRow_3 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 3 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_3_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 3 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_3_ok : checkLimbsB 30 1073741824 1009 343 3 0 (spComb 0 case11MRow_3 case11NPacked) = true := case11Product (cached tabU1 tabV0 tabS24 (by decide +kernel))

def case11MRow_4 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 4 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_4_bind : case11MRow_4 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 4 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_4_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 4 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_4_ok : checkLimbsB 30 1073741824 1009 343 4 0 (spComb 0 case11MRow_4 case11NPacked) = true := case11Product (cached tabU1 tabV0 tabS25 (by decide +kernel))

def case11MRow_5 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 5 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_5_bind : case11MRow_5 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 5 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_5_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 5 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_5_ok : checkLimbsB 30 1073741824 1009 343 5 0 (spComb 0 case11MRow_5 case11NPacked) = true := case11Product (cached tabU1 tabV0 tabS14 (by decide +kernel))

def case11MRow_6 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 6 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_6_bind : case11MRow_6 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 6 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_6_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 6 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_6_ok : checkLimbsB 30 1073741824 1009 343 6 0 (spComb 0 case11MRow_6 case11NPacked) = true := case11Product (cached tabU1 tabV0 tabS15 (by decide +kernel))

def case11MRow_7 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 7 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_7_bind : case11MRow_7 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 7 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_7_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 7 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_7_ok : checkLimbsB 30 1073741824 1009 343 7 0 (spComb 0 case11MRow_7 case11NPacked) = true := case11Product (cached tabU1 tabV0 tabS62 (by decide +kernel))

def case11MRow_8 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 8 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_8_bind : case11MRow_8 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 8 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_8_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 8 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_8_ok : checkLimbsB 30 1073741824 1009 343 8 0 (spComb 0 case11MRow_8 case11NPacked) = true := case11Product (cached tabU1 tabV0 tabS63 (by decide +kernel))

def case11MRow_9 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 9 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_9_bind : case11MRow_9 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 9 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_9_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 9 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_9_ok : checkLimbsB 30 1073741824 1009 343 9 0 (spComb 0 case11MRow_9 case11NPacked) = true := case11Product (cached tabU1 tabV0 tabS64 (by decide +kernel))

def case11MRow_10 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 10 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_10_bind : case11MRow_10 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 10 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_10_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 10 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_10_ok : checkLimbsB 30 1073741824 1009 343 10 0 (spComb 0 case11MRow_10 case11NPacked) = true := case11Product (cached tabU1 tabV1 tabS21 (by decide +kernel))

def case11MRow_11 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 11 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_11_bind : case11MRow_11 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 11 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_11_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 11 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_11_ok : checkLimbsB 30 1073741824 1009 343 11 0 (spComb 0 case11MRow_11 case11NPacked) = true := case11Product (cached tabU1 tabV1 tabS22 (by decide +kernel))

def case11MRow_12 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 12 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_12_bind : case11MRow_12 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 12 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_12_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 12 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_12_ok : checkLimbsB 30 1073741824 1009 343 12 0 (spComb 0 case11MRow_12 case11NPacked) = true := case11Product (cached tabU1 tabV1 tabS23 (by decide +kernel))

def case11MRow_13 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 13 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_13_bind : case11MRow_13 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 13 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_13_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 13 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_13_ok : checkLimbsB 30 1073741824 1009 343 13 0 (spComb 0 case11MRow_13 case11NPacked) = true := case11Product (cached tabU1 tabV1 tabS62 (by decide +kernel))

def case11MRow_14 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 14 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_14_bind : case11MRow_14 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 14 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_14_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 14 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_14_ok : checkLimbsB 30 1073741824 1009 343 14 0 (spComb 0 case11MRow_14 case11NPacked) = true := case11Product (cached tabU1 tabV1 tabS63 (by decide +kernel))

def case11MRow_15 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 15 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_15_bind : case11MRow_15 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 15 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_15_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 15 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_15_ok : checkLimbsB 30 1073741824 1009 343 15 0 (spComb 0 case11MRow_15 case11NPacked) = true := case11Product (cached tabU1 tabV1 tabS64 (by decide +kernel))

def case11MRow_16 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 16 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_16_bind : case11MRow_16 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 16 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_16_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 16 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_16_ok : checkLimbsB 30 1073741824 1009 343 16 0 (spComb 0 case11MRow_16 case11NPacked) = true := case11Product (cached tabU1 tabV1 tabS65 (by decide +kernel))

def case11MRow_17 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 17 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_17_bind : case11MRow_17 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 17 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_17_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 17 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_17_ok : checkLimbsB 30 1073741824 1009 343 17 0 (spComb 0 case11MRow_17 case11NPacked) = true := case11Product (cached tabU1 tabV2 tabS21 (by decide +kernel))

def case11MRow_18 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 18 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_18_bind : case11MRow_18 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 18 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_18_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 18 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_18_ok : checkLimbsB 30 1073741824 1009 343 18 0 (spComb 0 case11MRow_18 case11NPacked) = true := case11Product (cached tabU1 tabV2 tabS62 (by decide +kernel))

def case11MRow_19 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 19 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_19_bind : case11MRow_19 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 19 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_19_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 19 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_19_ok : checkLimbsB 30 1073741824 1009 343 19 0 (spComb 0 case11MRow_19 case11NPacked) = true := case11Product (cached tabU1 tabV2 tabS63 (by decide +kernel))

def case11MRow_20 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 20 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_20_bind : case11MRow_20 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 20 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_20_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 20 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_20_ok : checkLimbsB 30 1073741824 1009 343 20 0 (spComb 0 case11MRow_20 case11NPacked) = true := case11Product (cached tabU1 tabV2 tabS64 (by decide +kernel))

def case11MRow_21 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 21 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_21_bind : case11MRow_21 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 21 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_21_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 21 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_21_ok : checkLimbsB 30 1073741824 1009 343 21 0 (spComb 0 case11MRow_21 case11NPacked) = true := case11Product (cached tabU1 tabV2 tabS65 (by decide +kernel))

def case11MRow_22 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 22 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_22_bind : case11MRow_22 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 22 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_22_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 22 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_22_ok : checkLimbsB 30 1073741824 1009 343 22 0 (spComb 0 case11MRow_22 case11NPacked) = true := case11Product (cached tabU1 tabV2 tabS66 (by decide +kernel))

def case11MRow_23 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 23 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_23_bind : case11MRow_23 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 23 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_23_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 23 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_23_ok : checkLimbsB 30 1073741824 1009 343 23 0 (spComb 0 case11MRow_23 case11NPacked) = true := case11Product (cached tabU1 tabV2 tabS73 (by decide +kernel))

def case11MRow_24 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 24 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_24_bind : case11MRow_24 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 24 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_24_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 24 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_24_ok : checkLimbsB 30 1073741824 1009 343 24 0 (spComb 0 case11MRow_24 case11NPacked) = true := case11Product (cached tabU1 tabV2 tabS74 (by decide +kernel))

def case11MRow_25 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 25 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_25_bind : case11MRow_25 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 25 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_25_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 25 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_25_ok : checkLimbsB 30 1073741824 1009 343 25 0 (spComb 0 case11MRow_25 case11NPacked) = true := case11Product (cached tabU1 tabV3 tabS62 (by decide +kernel))

def case11MRow_26 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 26 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_26_bind : case11MRow_26 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 26 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_26_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 26 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_26_ok : checkLimbsB 30 1073741824 1009 343 26 0 (spComb 0 case11MRow_26 case11NPacked) = true := case11Product (cached tabU1 tabV3 tabS63 (by decide +kernel))

def case11MRow_27 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 27 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_27_bind : case11MRow_27 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 27 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_27_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 27 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_27_ok : checkLimbsB 30 1073741824 1009 343 27 0 (spComb 0 case11MRow_27 case11NPacked) = true := case11Product (cached tabU1 tabV3 tabS64 (by decide +kernel))

def case11MRow_28 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 28 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_28_bind : case11MRow_28 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 28 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_28_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 28 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_28_ok : checkLimbsB 30 1073741824 1009 343 28 0 (spComb 0 case11MRow_28 case11NPacked) = true := case11Product (cached tabU1 tabV3 tabS65 (by decide +kernel))

def case11MRow_29 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 29 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_29_bind : case11MRow_29 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 29 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_29_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 29 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_29_ok : checkLimbsB 30 1073741824 1009 343 29 0 (spComb 0 case11MRow_29 case11NPacked) = true := case11Product (cached tabU1 tabV3 tabS66 (by decide +kernel))

def case11MRow_30 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 30 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_30_bind : case11MRow_30 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 30 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_30_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 30 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_30_ok : checkLimbsB 30 1073741824 1009 343 30 0 (spComb 0 case11MRow_30 case11NPacked) = true := case11Product (cached tabU1 tabV3 tabS67 (by decide +kernel))

def case11MRow_31 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 31 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_31_bind : case11MRow_31 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 31 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_31_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 31 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_31_ok : checkLimbsB 30 1073741824 1009 343 31 0 (spComb 0 case11MRow_31 case11NPacked) = true := case11Product (cached tabU1 tabV3 tabS73 (by decide +kernel))

def case11MRow_32 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 32 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_32_bind : case11MRow_32 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 32 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_32_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 32 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_32_ok : checkLimbsB 30 1073741824 1009 343 32 0 (spComb 0 case11MRow_32 case11NPacked) = true := case11Product (cached tabU1 tabV3 tabS74 (by decide +kernel))

def case11MRow_33 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 33 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_33_bind : case11MRow_33 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 33 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_33_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 33 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_33_ok : checkLimbsB 30 1073741824 1009 343 33 0 (spComb 0 case11MRow_33 case11NPacked) = true := case11Product (cached tabU1 tabV3 tabS75 (by decide +kernel))

def case11MRow_34 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 34 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_34_bind : case11MRow_34 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 34 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_34_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 34 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_34_ok : checkLimbsB 30 1073741824 1009 343 34 0 (spComb 0 case11MRow_34 case11NPacked) = true := case11Product (cached tabU1 tabV3 tabS76 (by decide +kernel))

def case11MRow_35 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 35 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_35_bind : case11MRow_35 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 35 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_35_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 35 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_35_ok : checkLimbsB 30 1073741824 1009 343 35 0 (spComb 0 case11MRow_35 case11NPacked) = true := case11Product (cached tabU1 tabV3 tabS77 (by decide +kernel))

def case11MRow_36 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 36 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_36_bind : case11MRow_36 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 36 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_36_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 36 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_36_ok : checkLimbsB 30 1073741824 1009 343 36 0 (spComb 0 case11MRow_36 case11NPacked) = true := case11Product (cached tabU1 tabV3 tabS78 (by decide +kernel))

def case11MRow_37 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 37 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_37_bind : case11MRow_37 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 37 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_37_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 37 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_37_ok : checkLimbsB 30 1073741824 1009 343 37 0 (spComb 0 case11MRow_37 case11NPacked) = true := case11Product (cached tabU3 tabV0 tabS21 (by decide +kernel))

def case11MRow_38 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 38 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_38_bind : case11MRow_38 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 38 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_38_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 38 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_38_ok : checkLimbsB 30 1073741824 1009 343 38 0 (spComb 0 case11MRow_38 case11NPacked) = true := case11Product (cached tabU3 tabV0 tabS22 (by decide +kernel))

def case11MRow_39 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 39 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_39_bind : case11MRow_39 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 39 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_39_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 39 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_39_ok : checkLimbsB 30 1073741824 1009 343 39 0 (spComb 0 case11MRow_39 case11NPacked) = true := case11Product (cached tabU3 tabV0 tabS23 (by decide +kernel))

def case11MRow_40 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 40 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_40_bind : case11MRow_40 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 40 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_40_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 40 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_40_ok : checkLimbsB 30 1073741824 1009 343 40 0 (spComb 0 case11MRow_40 case11NPacked) = true := case11Product (cached tabU3 tabV0 tabS62 (by decide +kernel))

def case11MRow_41 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 41 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_41_bind : case11MRow_41 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 41 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_41_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 41 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_41_ok : checkLimbsB 30 1073741824 1009 343 41 0 (spComb 0 case11MRow_41 case11NPacked) = true := case11Product (cached tabU3 tabV1 tabS21 (by decide +kernel))

def case11MRow_42 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 42 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_42_bind : case11MRow_42 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 42 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_42_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 42 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_42_ok : checkLimbsB 30 1073741824 1009 343 42 0 (spComb 0 case11MRow_42 case11NPacked) = true := case11Product (cached tabU3 tabV1 tabS62 (by decide +kernel))

def case11MRow_43 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 43 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_43_bind : case11MRow_43 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 43 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_43_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 43 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_43_ok : checkLimbsB 30 1073741824 1009 343 43 0 (spComb 0 case11MRow_43 case11NPacked) = true := case11Product (cached tabU3 tabV1 tabS63 (by decide +kernel))

def case11MRow_44 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 44 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_44_bind : case11MRow_44 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 44 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_44_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 44 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_44_ok : checkLimbsB 30 1073741824 1009 343 44 0 (spComb 0 case11MRow_44 case11NPacked) = true := case11Product (cached tabU3 tabV2 tabS62 (by decide +kernel))

def case11MRow_45 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 45 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_45_bind : case11MRow_45 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 45 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_45_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 45 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_45_ok : checkLimbsB 30 1073741824 1009 343 45 0 (spComb 0 case11MRow_45 case11NPacked) = true := case11Product (cached tabU3 tabV2 tabS63 (by decide +kernel))

def case11MRow_46 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 46 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_46_bind : case11MRow_46 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 46 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_46_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 46 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_46_ok : checkLimbsB 30 1073741824 1009 343 46 0 (spComb 0 case11MRow_46 case11NPacked) = true := case11Product (cached tabU3 tabV2 tabS64 (by decide +kernel))

def case11MRow_47 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 47 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_47_bind : case11MRow_47 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 47 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_47_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 47 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_47_ok : checkLimbsB 30 1073741824 1009 343 47 0 (spComb 0 case11MRow_47 case11NPacked) = true := case11Product (cached tabU3 tabV3 tabS62 (by decide +kernel))

def case11MRow_48 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 48 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_48_bind : case11MRow_48 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 48 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_48_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 48 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_48_ok : checkLimbsB 30 1073741824 1009 343 48 0 (spComb 0 case11MRow_48 case11NPacked) = true := case11Product (cached tabU3 tabV3 tabS63 (by decide +kernel))

def case11MRow_49 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 49 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_49_bind : case11MRow_49 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 49 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_49_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 49 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_49_ok : checkLimbsB 30 1073741824 1009 343 49 0 (spComb 0 case11MRow_49 case11NPacked) = true := case11Product (cached tabU3 tabV3 tabS64 (by decide +kernel))

def case11MRow_50 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 50 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_50_bind : case11MRow_50 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 50 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_50_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 50 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_50_ok : checkLimbsB 30 1073741824 1009 343 50 0 (spComb 0 case11MRow_50 case11NPacked) = true := case11Product (cached tabU3 tabV3 tabS65 (by decide +kernel))

def case11MRow_51 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 51 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_51_bind : case11MRow_51 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 51 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_51_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 51 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_51_ok : checkLimbsB 30 1073741824 1009 343 51 0 (spComb 0 case11MRow_51 case11NPacked) = true := case11Product (cached tabU3 tabV3 tabS73 (by decide +kernel))

def case11MRow_52 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 52 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_52_bind : case11MRow_52 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 52 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_52_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 52 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_52_ok : checkLimbsB 30 1073741824 1009 343 52 0 (spComb 0 case11MRow_52 case11NPacked) = true := case11Product (cached tabU3 tabV3 tabS74 (by decide +kernel))

def case11MRow_53 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 53 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_53_bind : case11MRow_53 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 53 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_53_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 53 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_53_ok : checkLimbsB 30 1073741824 1009 343 53 0 (spComb 0 case11MRow_53 case11NPacked) = true := case11Product (cached tabU5 tabV0 tabS21 (by decide +kernel))

def case11MRow_54 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 54 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_54_bind : case11MRow_54 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 54 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_54_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 54 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_54_ok : checkLimbsB 30 1073741824 1009 343 54 0 (spComb 0 case11MRow_54 case11NPacked) = true := case11Product (cached tabU5 tabV2 tabS62 (by decide +kernel))

def case11MRow_55 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 55 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_55_bind : case11MRow_55 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 55 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_55_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 55 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_55_ok : checkLimbsB 30 1073741824 1009 343 55 0 (spComb 0 case11MRow_55 case11NPacked) = true := case11Product (cached tabU5 tabV3 tabS62 (by decide +kernel))

def case11MRow_56 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 56 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_56_bind : case11MRow_56 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 56 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_56_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 56 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_56_ok : checkLimbsB 30 1073741824 1009 343 56 0 (spComb 0 case11MRow_56 case11NPacked) = true := case11Product (cached tabU5 tabV3 tabS63 (by decide +kernel))

def case11MRow_57 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 57 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_57_bind : case11MRow_57 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 57 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_57_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 57 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_57_ok : checkLimbsB 30 1073741824 1009 343 57 0 (spComb 0 case11MRow_57 case11NPacked) = true := case11Product (cached tabU7 tabV0 tabS77 (by decide +kernel))

end Conjectures.Erdos.P931
