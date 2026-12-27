module
public import Erdos931.FiveThree.Case12.FiveThreeCase12Data

@[expose] public section

namespace Conjectures.Erdos.P931
open Packed53.Width30

def case12MRow_0 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 0 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_0_bind : case12MRow_0 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 0 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_0_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 0 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_0_ok : checkLimbsB 30 1073741824 1009 372 0 0 (spComb 0 case12MRow_0 case12NPacked) = true := case12Product (cached tabU0 tabV0 tabS21 (by decide +kernel))

def case12MRow_1 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 1 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_1_bind : case12MRow_1 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 1 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_1_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 1 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_1_ok : checkLimbsB 30 1073741824 1009 372 1 0 (spComb 0 case12MRow_1 case12NPacked) = true := case12Product (cached tabU0 tabV0 tabS22 (by decide +kernel))

def case12MRow_2 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 2 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_2_bind : case12MRow_2 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 2 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_2_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 2 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_2_ok : checkLimbsB 30 1073741824 1009 372 2 0 (spComb 0 case12MRow_2 case12NPacked) = true := case12Product (cached tabU0 tabV0 tabS23 (by decide +kernel))

def case12MRow_3 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 3 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_3_bind : case12MRow_3 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 3 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_3_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 3 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_3_ok : checkLimbsB 30 1073741824 1009 372 3 0 (spComb 0 case12MRow_3 case12NPacked) = true := case12Product (cached tabU0 tabV0 tabS24 (by decide +kernel))

def case12MRow_4 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 4 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_4_bind : case12MRow_4 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 4 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_4_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 4 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_4_ok : checkLimbsB 30 1073741824 1009 372 4 0 (spComb 0 case12MRow_4 case12NPacked) = true := case12Product (cached tabU0 tabV0 tabS25 (by decide +kernel))

def case12MRow_5 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 5 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_5_bind : case12MRow_5 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 5 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_5_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 5 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_5_ok : checkLimbsB 30 1073741824 1009 372 5 0 (spComb 0 case12MRow_5 case12NPacked) = true := case12Product (cached tabU0 tabV0 tabS26 (by decide +kernel))

def case12MRow_6 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 6 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_6_bind : case12MRow_6 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 6 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_6_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 6 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_6_ok : checkLimbsB 30 1073741824 1009 372 6 0 (spComb 0 case12MRow_6 case12NPacked) = true := case12Product (cached tabU0 tabV0 tabS14 (by decide +kernel))

def case12MRow_7 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 7 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_7_bind : case12MRow_7 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 7 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_7_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 7 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_7_ok : checkLimbsB 30 1073741824 1009 372 7 0 (spComb 0 case12MRow_7 case12NPacked) = true := case12Product (cached tabU0 tabV0 tabS15 (by decide +kernel))

def case12MRow_8 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 8 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_8_bind : case12MRow_8 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 8 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_8_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 8 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_8_ok : checkLimbsB 30 1073741824 1009 372 8 0 (spComb 0 case12MRow_8 case12NPacked) = true := case12Product (cached tabU0 tabV0 tabS16 (by decide +kernel))

def case12MRow_9 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 9 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_9_bind : case12MRow_9 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 9 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_9_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 9 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_9_ok : checkLimbsB 30 1073741824 1009 372 9 0 (spComb 0 case12MRow_9 case12NPacked) = true := case12Product (cached tabU0 tabV0 tabS62 (by decide +kernel))

def case12MRow_10 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 10 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_10_bind : case12MRow_10 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 10 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_10_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 10 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_10_ok : checkLimbsB 30 1073741824 1009 372 10 0 (spComb 0 case12MRow_10 case12NPacked) = true := case12Product (cached tabU0 tabV0 tabS63 (by decide +kernel))

def case12MRow_11 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 11 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_11_bind : case12MRow_11 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 11 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_11_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 11 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_11_ok : checkLimbsB 30 1073741824 1009 372 11 0 (spComb 0 case12MRow_11 case12NPacked) = true := case12Product (cached tabU0 tabV0 tabS64 (by decide +kernel))

def case12MRow_12 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 12 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_12_bind : case12MRow_12 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 12 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_12_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 12 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_12_ok : checkLimbsB 30 1073741824 1009 372 12 0 (spComb 0 case12MRow_12 case12NPacked) = true := case12Product (cached tabU0 tabV0 tabS65 (by decide +kernel))

def case12MRow_13 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 13 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_13_bind : case12MRow_13 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 13 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_13_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 13 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_13_ok : checkLimbsB 30 1073741824 1009 372 13 0 (spComb 0 case12MRow_13 case12NPacked) = true := case12Product (cached tabU0 tabV1 tabS21 (by decide +kernel))

def case12MRow_14 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 14 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_14_bind : case12MRow_14 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 14 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_14_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 14 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_14_ok : checkLimbsB 30 1073741824 1009 372 14 0 (spComb 0 case12MRow_14 case12NPacked) = true := case12Product (cached tabU0 tabV1 tabS22 (by decide +kernel))

def case12MRow_15 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 15 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_15_bind : case12MRow_15 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 15 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_15_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 15 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_15_ok : checkLimbsB 30 1073741824 1009 372 15 0 (spComb 0 case12MRow_15 case12NPacked) = true := case12Product (cached tabU0 tabV1 tabS23 (by decide +kernel))

def case12MRow_16 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 16 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_16_bind : case12MRow_16 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 16 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_16_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 16 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_16_ok : checkLimbsB 30 1073741824 1009 372 16 0 (spComb 0 case12MRow_16 case12NPacked) = true := case12Product (cached tabU0 tabV1 tabS24 (by decide +kernel))

def case12MRow_17 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 17 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_17_bind : case12MRow_17 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 17 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_17_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 17 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_17_ok : checkLimbsB 30 1073741824 1009 372 17 0 (spComb 0 case12MRow_17 case12NPacked) = true := case12Product (cached tabU0 tabV1 tabS62 (by decide +kernel))

def case12MRow_18 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 18 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_18_bind : case12MRow_18 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 18 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_18_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 18 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_18_ok : checkLimbsB 30 1073741824 1009 372 18 0 (spComb 0 case12MRow_18 case12NPacked) = true := case12Product (cached tabU0 tabV1 tabS63 (by decide +kernel))

def case12MRow_19 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 19 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_19_bind : case12MRow_19 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 19 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_19_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 19 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_19_ok : checkLimbsB 30 1073741824 1009 372 19 0 (spComb 0 case12MRow_19 case12NPacked) = true := case12Product (cached tabU0 tabV1 tabS64 (by decide +kernel))

def case12MRow_20 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 20 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_20_bind : case12MRow_20 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 20 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_20_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 20 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_20_ok : checkLimbsB 30 1073741824 1009 372 20 0 (spComb 0 case12MRow_20 case12NPacked) = true := case12Product (cached tabU0 tabV1 tabS65 (by decide +kernel))

def case12MRow_21 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 21 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_21_bind : case12MRow_21 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 21 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_21_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 21 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_21_ok : checkLimbsB 30 1073741824 1009 372 21 0 (spComb 0 case12MRow_21 case12NPacked) = true := case12Product (cached tabU0 tabV1 tabS66 (by decide +kernel))

def case12MRow_22 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 22 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_22_bind : case12MRow_22 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 22 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_22_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 22 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_22_ok : checkLimbsB 30 1073741824 1009 372 22 0 (spComb 0 case12MRow_22 case12NPacked) = true := case12Product (cached tabU0 tabV1 tabS73 (by decide +kernel))

def case12MRow_23 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 23 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_23_bind : case12MRow_23 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 23 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_23_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 23 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_23_ok : checkLimbsB 30 1073741824 1009 372 23 0 (spComb 0 case12MRow_23 case12NPacked) = true := case12Product (cached tabU0 tabV2 tabS21 (by decide +kernel))

def case12MRow_24 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 24 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_24_bind : case12MRow_24 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 24 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_24_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 24 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_24_ok : checkLimbsB 30 1073741824 1009 372 24 0 (spComb 0 case12MRow_24 case12NPacked) = true := case12Product (cached tabU0 tabV2 tabS22 (by decide +kernel))

def case12MRow_25 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 25 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_25_bind : case12MRow_25 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 25 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_25_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 25 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_25_ok : checkLimbsB 30 1073741824 1009 372 25 0 (spComb 0 case12MRow_25 case12NPacked) = true := case12Product (cached tabU0 tabV2 tabS62 (by decide +kernel))

def case12MRow_26 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 26 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_26_bind : case12MRow_26 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 26 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_26_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 26 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_26_ok : checkLimbsB 30 1073741824 1009 372 26 0 (spComb 0 case12MRow_26 case12NPacked) = true := case12Product (cached tabU0 tabV2 tabS63 (by decide +kernel))

def case12MRow_27 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 27 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_27_bind : case12MRow_27 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 27 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_27_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 27 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_27_ok : checkLimbsB 30 1073741824 1009 372 27 0 (spComb 0 case12MRow_27 case12NPacked) = true := case12Product (cached tabU0 tabV2 tabS64 (by decide +kernel))

def case12MRow_28 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 28 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_28_bind : case12MRow_28 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 28 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_28_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 28 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_28_ok : checkLimbsB 30 1073741824 1009 372 28 0 (spComb 0 case12MRow_28 case12NPacked) = true := case12Product (cached tabU0 tabV2 tabS65 (by decide +kernel))

def case12MRow_29 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 29 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_29_bind : case12MRow_29 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 29 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_29_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 29 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_29_ok : checkLimbsB 30 1073741824 1009 372 29 0 (spComb 0 case12MRow_29 case12NPacked) = true := case12Product (cached tabU0 tabV2 tabS66 (by decide +kernel))

def case12MRow_30 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 30 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_30_bind : case12MRow_30 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 30 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_30_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 30 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_30_ok : checkLimbsB 30 1073741824 1009 372 30 0 (spComb 0 case12MRow_30 case12NPacked) = true := case12Product (cached tabU0 tabV2 tabS67 (by decide +kernel))

def case12MRow_31 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 31 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_31_bind : case12MRow_31 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 31 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_31_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 31 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_31_ok : checkLimbsB 30 1073741824 1009 372 31 0 (spComb 0 case12MRow_31 case12NPacked) = true := case12Product (cached tabU0 tabV2 tabS73 (by decide +kernel))

def case12MRow_32 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 32 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_32_bind : case12MRow_32 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 32 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_32_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 32 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_32_ok : checkLimbsB 30 1073741824 1009 372 32 0 (spComb 0 case12MRow_32 case12NPacked) = true := case12Product (cached tabU0 tabV2 tabS74 (by decide +kernel))

def case12MRow_33 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 33 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_33_bind : case12MRow_33 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 33 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_33_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 33 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_33_ok : checkLimbsB 30 1073741824 1009 372 33 0 (spComb 0 case12MRow_33 case12NPacked) = true := case12Product (cached tabU0 tabV2 tabS75 (by decide +kernel))

def case12MRow_34 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 34 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_34_bind : case12MRow_34 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 34 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_34_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 34 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_34_ok : checkLimbsB 30 1073741824 1009 372 34 0 (spComb 0 case12MRow_34 case12NPacked) = true := case12Product (cached tabU0 tabV3 tabS42 (by decide +kernel))

def case12MRow_35 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 35 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_35_bind : case12MRow_35 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 35 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_35_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 35 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_35_ok : checkLimbsB 30 1073741824 1009 372 35 0 (spComb 0 case12MRow_35 case12NPacked) = true := case12Product (cached tabU0 tabV3 tabS43 (by decide +kernel))

def case12MRow_36 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 36 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_36_bind : case12MRow_36 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 36 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_36_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 36 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_36_ok : checkLimbsB 30 1073741824 1009 372 36 0 (spComb 0 case12MRow_36 case12NPacked) = true := case12Product (cached tabU0 tabV3 tabS44 (by decide +kernel))

def case12MRow_37 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 37 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_37_bind : case12MRow_37 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 37 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_37_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 37 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_37_ok : checkLimbsB 30 1073741824 1009 372 37 0 (spComb 0 case12MRow_37 case12NPacked) = true := case12Product (cached tabU0 tabV3 tabS45 (by decide +kernel))

def case12MRow_38 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 38 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_38_bind : case12MRow_38 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 38 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_38_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 38 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_38_ok : checkLimbsB 30 1073741824 1009 372 38 0 (spComb 0 case12MRow_38 case12NPacked) = true := case12Product (cached tabU0 tabV3 tabS46 (by decide +kernel))

def case12MRow_39 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 39 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_39_bind : case12MRow_39 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 39 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_39_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 39 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_39_ok : checkLimbsB 30 1073741824 1009 372 39 0 (spComb 0 case12MRow_39 case12NPacked) = true := case12Product (cached tabU0 tabV3 tabS47 (by decide +kernel))

def case12MRow_40 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 40 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_40_bind : case12MRow_40 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 40 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_40_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 40 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_40_ok : checkLimbsB 30 1073741824 1009 372 40 0 (spComb 0 case12MRow_40 case12NPacked) = true := case12Product (cached tabU0 tabV3 tabS48 (by decide +kernel))

def case12MRow_41 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 41 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_41_bind : case12MRow_41 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 41 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_41_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 41 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_41_ok : checkLimbsB 30 1073741824 1009 372 41 0 (spComb 0 case12MRow_41 case12NPacked) = true := case12Product (cached tabU0 tabV3 tabS49 (by decide +kernel))

def case12MRow_42 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 42 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_42_bind : case12MRow_42 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 42 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_42_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 42 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_42_ok : checkLimbsB 30 1073741824 1009 372 42 0 (spComb 0 case12MRow_42 case12NPacked) = true := case12Product (cached tabU0 tabV3 tabS50 (by decide +kernel))

def case12MRow_43 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 43 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_43_bind : case12MRow_43 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 43 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_43_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 43 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_43_ok : checkLimbsB 30 1073741824 1009 372 43 0 (spComb 0 case12MRow_43 case12NPacked) = true := case12Product (cached tabU0 tabV3 tabS51 (by decide +kernel))

def case12MRow_44 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 44 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_44_bind : case12MRow_44 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 44 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_44_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 44 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_44_ok : checkLimbsB 30 1073741824 1009 372 44 0 (spComb 0 case12MRow_44 case12NPacked) = true := case12Product (cached tabU0 tabV3 tabS52 (by decide +kernel))

def case12MRow_45 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 45 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_45_bind : case12MRow_45 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 45 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_45_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 45 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_45_ok : checkLimbsB 30 1073741824 1009 372 45 0 (spComb 0 case12MRow_45 case12NPacked) = true := case12Product (cached tabU0 tabV3 tabS53 (by decide +kernel))

def case12MRow_46 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 46 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_46_bind : case12MRow_46 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 46 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_46_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 46 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_46_ok : checkLimbsB 30 1073741824 1009 372 46 0 (spComb 0 case12MRow_46 case12NPacked) = true := case12Product (cached tabU0 tabV3 tabS54 (by decide +kernel))

def case12MRow_47 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 47 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_47_bind : case12MRow_47 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 47 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_47_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 47 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_47_ok : checkLimbsB 30 1073741824 1009 372 47 0 (spComb 0 case12MRow_47 case12NPacked) = true := case12Product (cached tabU0 tabV3 tabS55 (by decide +kernel))

def case12MRow_48 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 48 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_48_bind : case12MRow_48 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 48 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_48_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 48 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_48_ok : checkLimbsB 30 1073741824 1009 372 48 0 (spComb 0 case12MRow_48 case12NPacked) = true := case12Product (cached tabU0 tabV3 tabS56 (by decide +kernel))

def case12MRow_49 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 49 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_49_bind : case12MRow_49 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 49 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_49_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 49 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_49_ok : checkLimbsB 30 1073741824 1009 372 49 0 (spComb 0 case12MRow_49 case12NPacked) = true := case12Product (cached tabU0 tabV3 tabS57 (by decide +kernel))

def case12MRow_50 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 50 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_50_bind : case12MRow_50 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 50 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_50_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 50 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_50_ok : checkLimbsB 30 1073741824 1009 372 50 0 (spComb 0 case12MRow_50 case12NPacked) = true := case12Product (cached tabU2 tabV0 tabS21 (by decide +kernel))

def case12MRow_51 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 51 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_51_bind : case12MRow_51 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 51 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_51_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 51 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_51_ok : checkLimbsB 30 1073741824 1009 372 51 0 (spComb 0 case12MRow_51 case12NPacked) = true := case12Product (cached tabU2 tabV0 tabS22 (by decide +kernel))

def case12MRow_52 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 52 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_52_bind : case12MRow_52 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 52 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_52_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 52 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_52_ok : checkLimbsB 30 1073741824 1009 372 52 0 (spComb 0 case12MRow_52 case12NPacked) = true := case12Product (cached tabU2 tabV0 tabS23 (by decide +kernel))

def case12MRow_53 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 53 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_53_bind : case12MRow_53 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 53 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_53_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 53 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_53_ok : checkLimbsB 30 1073741824 1009 372 53 0 (spComb 0 case12MRow_53 case12NPacked) = true := case12Product (cached tabU2 tabV0 tabS24 (by decide +kernel))

def case12MRow_54 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 54 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_54_bind : case12MRow_54 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 54 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_54_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 54 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_54_ok : checkLimbsB 30 1073741824 1009 372 54 0 (spComb 0 case12MRow_54 case12NPacked) = true := case12Product (cached tabU2 tabV0 tabS14 (by decide +kernel))

def case12MRow_55 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 55 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_55_bind : case12MRow_55 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 55 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_55_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 55 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_55_ok : checkLimbsB 30 1073741824 1009 372 55 0 (spComb 0 case12MRow_55 case12NPacked) = true := case12Product (cached tabU2 tabV0 tabS62 (by decide +kernel))

def case12MRow_56 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 56 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_56_bind : case12MRow_56 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 56 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_56_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 56 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_56_ok : checkLimbsB 30 1073741824 1009 372 56 0 (spComb 0 case12MRow_56 case12NPacked) = true := case12Product (cached tabU2 tabV0 tabS63 (by decide +kernel))

def case12MRow_57 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 57 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_57_bind : case12MRow_57 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 57 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_57_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 57 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_57_ok : checkLimbsB 30 1073741824 1009 372 57 0 (spComb 0 case12MRow_57 case12NPacked) = true := case12Product (cached tabU2 tabV1 tabS21 (by decide +kernel))

def case12MRow_58 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 58 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_58_bind : case12MRow_58 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 58 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_58_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 58 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_58_ok : checkLimbsB 30 1073741824 1009 372 58 0 (spComb 0 case12MRow_58 case12NPacked) = true := case12Product (cached tabU2 tabV1 tabS22 (by decide +kernel))

def case12MRow_59 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 59 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_59_bind : case12MRow_59 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 59 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_59_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 59 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_59_ok : checkLimbsB 30 1073741824 1009 372 59 0 (spComb 0 case12MRow_59 case12NPacked) = true := case12Product (cached tabU2 tabV1 tabS62 (by decide +kernel))

def case12MRow_60 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 60 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_60_bind : case12MRow_60 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 60 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_60_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 60 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_60_ok : checkLimbsB 30 1073741824 1009 372 60 0 (spComb 0 case12MRow_60 case12NPacked) = true := case12Product (cached tabU2 tabV1 tabS63 (by decide +kernel))

def case12MRow_61 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 61 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_61_bind : case12MRow_61 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 61 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_61_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 61 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_61_ok : checkLimbsB 30 1073741824 1009 372 61 0 (spComb 0 case12MRow_61 case12NPacked) = true := case12Product (cached tabU2 tabV1 tabS64 (by decide +kernel))

end Conjectures.Erdos.P931
