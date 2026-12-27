module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case2.FiveThreeCase2NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case2MRow_0 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 0 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_0_bind : case2MRow_0 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 0 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_0_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 0 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_0_ok : checkLimbsB 32 4294967296 1009 1050 0 0 (spComb 0 case2MRow_0 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_1 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 1 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_1_bind : case2MRow_1 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 1 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_1_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 1 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_1_ok : checkLimbsB 32 4294967296 1009 1050 1 0 (spComb 0 case2MRow_1 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_2 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 2 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_2_bind : case2MRow_2 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 2 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_2_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 2 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_2_ok : checkLimbsB 32 4294967296 1009 1050 2 0 (spComb 0 case2MRow_2 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_3 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 3 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_3_bind : case2MRow_3 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 3 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_3_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 3 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_3_ok : checkLimbsB 32 4294967296 1009 1050 3 0 (spComb 0 case2MRow_3 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_4 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 4 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_4_bind : case2MRow_4 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 4 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_4_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 4 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_4_ok : checkLimbsB 32 4294967296 1009 1050 4 0 (spComb 0 case2MRow_4 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_5 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 5 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_5_bind : case2MRow_5 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 5 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_5_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 5 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_5_ok : checkLimbsB 32 4294967296 1009 1050 5 0 (spComb 0 case2MRow_5 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_6 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 6 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_6_bind : case2MRow_6 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 6 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_6_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 6 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_6_ok : checkLimbsB 32 4294967296 1009 1050 6 0 (spComb 0 case2MRow_6 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_7 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 7 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_7_bind : case2MRow_7 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 7 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_7_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 7 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_7_ok : checkLimbsB 32 4294967296 1009 1050 7 0 (spComb 0 case2MRow_7 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_8 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 8 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_8_bind : case2MRow_8 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 8 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_8_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 8 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_8_ok : checkLimbsB 32 4294967296 1009 1050 8 0 (spComb 0 case2MRow_8 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_9 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 9 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_9_bind : case2MRow_9 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 9 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_9_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 9 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_9_ok : checkLimbsB 32 4294967296 1009 1050 9 0 (spComb 0 case2MRow_9 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_10 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 10 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_10_bind : case2MRow_10 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 10 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_10_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 10 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_10_ok : checkLimbsB 32 4294967296 1009 1050 10 0 (spComb 0 case2MRow_10 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_11 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 11 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_11_bind : case2MRow_11 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 11 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_11_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 11 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_11_ok : checkLimbsB 32 4294967296 1009 1050 11 0 (spComb 0 case2MRow_11 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_12 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 12 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_12_bind : case2MRow_12 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 12 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_12_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 12 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_12_ok : checkLimbsB 32 4294967296 1009 1050 12 0 (spComb 0 case2MRow_12 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_13 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 13 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_13_bind : case2MRow_13 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 13 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_13_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 13 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_13_ok : checkLimbsB 32 4294967296 1009 1050 13 0 (spComb 0 case2MRow_13 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_14 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 14 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_14_bind : case2MRow_14 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 14 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_14_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 14 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_14_ok : checkLimbsB 32 4294967296 1009 1050 14 0 (spComb 0 case2MRow_14 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_15 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 15 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_15_bind : case2MRow_15 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 15 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_15_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 15 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_15_ok : checkLimbsB 32 4294967296 1009 1050 15 0 (spComb 0 case2MRow_15 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_16 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 16 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_16_bind : case2MRow_16 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 16 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_16_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 16 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_16_ok : checkLimbsB 32 4294967296 1009 1050 16 0 (spComb 0 case2MRow_16 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_17 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 17 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_17_bind : case2MRow_17 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 17 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_17_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 17 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_17_ok : checkLimbsB 32 4294967296 1009 1050 17 0 (spComb 0 case2MRow_17 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_18 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 18 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_18_bind : case2MRow_18 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 18 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_18_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 18 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_18_ok : checkLimbsB 32 4294967296 1009 1050 18 0 (spComb 0 case2MRow_18 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_19 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 19 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_19_bind : case2MRow_19 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 19 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_19_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 19 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_19_ok : checkLimbsB 32 4294967296 1009 1050 19 0 (spComb 0 case2MRow_19 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_20 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 20 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_20_bind : case2MRow_20 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 20 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_20_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 20 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_20_ok : checkLimbsB 32 4294967296 1009 1050 20 0 (spComb 0 case2MRow_20 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_21 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 21 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_21_bind : case2MRow_21 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 21 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_21_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 21 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_21_ok : checkLimbsB 32 4294967296 1009 1050 21 0 (spComb 0 case2MRow_21 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_22 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 22 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_22_bind : case2MRow_22 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 22 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_22_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 22 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_22_ok : checkLimbsB 32 4294967296 1009 1050 22 0 (spComb 0 case2MRow_22 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_23 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 23 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_23_bind : case2MRow_23 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 23 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_23_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 23 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_23_ok : checkLimbsB 32 4294967296 1009 1050 23 0 (spComb 0 case2MRow_23 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_24 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 24 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_24_bind : case2MRow_24 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 24 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_24_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 24 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_24_ok : checkLimbsB 32 4294967296 1009 1050 24 0 (spComb 0 case2MRow_24 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_25 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 25 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_25_bind : case2MRow_25 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 25 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_25_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 25 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_25_ok : checkLimbsB 32 4294967296 1009 1050 25 0 (spComb 0 case2MRow_25 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_26 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 26 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_26_bind : case2MRow_26 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 26 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_26_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 26 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_26_ok : checkLimbsB 32 4294967296 1009 1050 26 0 (spComb 0 case2MRow_26 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_27 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 27 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_27_bind : case2MRow_27 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 27 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_27_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 27 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_27_ok : checkLimbsB 32 4294967296 1009 1050 27 0 (spComb 0 case2MRow_27 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_28 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 28 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_28_bind : case2MRow_28 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 28 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_28_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 28 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_28_ok : checkLimbsB 32 4294967296 1009 1050 28 0 (spComb 0 case2MRow_28 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_29 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 29 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_29_bind : case2MRow_29 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 29 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_29_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 29 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_29_ok : checkLimbsB 32 4294967296 1009 1050 29 0 (spComb 0 case2MRow_29 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_30 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 30 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_30_bind : case2MRow_30 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 30 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_30_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 30 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_30_ok : checkLimbsB 32 4294967296 1009 1050 30 0 (spComb 0 case2MRow_30 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_31 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 31 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_31_bind : case2MRow_31 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 31 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_31_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 31 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_31_ok : checkLimbsB 32 4294967296 1009 1050 31 0 (spComb 0 case2MRow_31 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_32 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 32 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_32_bind : case2MRow_32 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 32 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_32_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 32 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_32_ok : checkLimbsB 32 4294967296 1009 1050 32 0 (spComb 0 case2MRow_32 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_33 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 33 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_33_bind : case2MRow_33 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 33 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_33_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 33 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_33_ok : checkLimbsB 32 4294967296 1009 1050 33 0 (spComb 0 case2MRow_33 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_34 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 34 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_34_bind : case2MRow_34 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 34 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_34_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 34 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_34_ok : checkLimbsB 32 4294967296 1009 1050 34 0 (spComb 0 case2MRow_34 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_35 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 35 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_35_bind : case2MRow_35 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 35 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_35_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 35 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_35_ok : checkLimbsB 32 4294967296 1009 1050 35 0 (spComb 0 case2MRow_35 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_36 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 36 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_36_bind : case2MRow_36 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 36 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_36_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 36 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_36_ok : checkLimbsB 32 4294967296 1009 1050 36 0 (spComb 0 case2MRow_36 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_37 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 37 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_37_bind : case2MRow_37 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 37 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_37_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 37 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_37_ok : checkLimbsB 32 4294967296 1009 1050 37 0 (spComb 0 case2MRow_37 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_38 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 38 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_38_bind : case2MRow_38 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 38 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_38_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 38 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_38_ok : checkLimbsB 32 4294967296 1009 1050 38 0 (spComb 0 case2MRow_38 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_39 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 39 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_39_bind : case2MRow_39 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 39 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_39_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 39 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_39_ok : checkLimbsB 32 4294967296 1009 1050 39 0 (spComb 0 case2MRow_39 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_40 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 40 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_40_bind : case2MRow_40 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 40 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_40_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 40 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_40_ok : checkLimbsB 32 4294967296 1009 1050 40 0 (spComb 0 case2MRow_40 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_41 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 41 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_41_bind : case2MRow_41 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 41 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_41_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 41 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_41_ok : checkLimbsB 32 4294967296 1009 1050 41 0 (spComb 0 case2MRow_41 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_42 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 42 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_42_bind : case2MRow_42 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 42 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_42_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 42 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_42_ok : checkLimbsB 32 4294967296 1009 1050 42 0 (spComb 0 case2MRow_42 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_43 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 43 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_43_bind : case2MRow_43 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 43 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_43_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 43 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_43_ok : checkLimbsB 32 4294967296 1009 1050 43 0 (spComb 0 case2MRow_43 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_44 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 44 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_44_bind : case2MRow_44 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 44 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_44_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 44 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_44_ok : checkLimbsB 32 4294967296 1009 1050 44 0 (spComb 0 case2MRow_44 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_45 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 45 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_45_bind : case2MRow_45 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 45 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_45_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 45 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_45_ok : checkLimbsB 32 4294967296 1009 1050 45 0 (spComb 0 case2MRow_45 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_46 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 46 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_46_bind : case2MRow_46 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 46 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_46_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 46 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_46_ok : checkLimbsB 32 4294967296 1009 1050 46 0 (spComb 0 case2MRow_46 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_47 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 47 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_47_bind : case2MRow_47 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 47 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_47_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 47 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_47_ok : checkLimbsB 32 4294967296 1009 1050 47 0 (spComb 0 case2MRow_47 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_48 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 48 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_48_bind : case2MRow_48 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 48 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_48_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 48 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_48_ok : checkLimbsB 32 4294967296 1009 1050 48 0 (spComb 0 case2MRow_48 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_49 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 49 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_49_bind : case2MRow_49 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 49 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_49_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 49 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_49_ok : checkLimbsB 32 4294967296 1009 1050 49 0 (spComb 0 case2MRow_49 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_50 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 50 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_50_bind : case2MRow_50 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 50 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_50_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 50 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_50_ok : checkLimbsB 32 4294967296 1009 1050 50 0 (spComb 0 case2MRow_50 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_51 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 51 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_51_bind : case2MRow_51 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 51 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_51_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 51 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_51_ok : checkLimbsB 32 4294967296 1009 1050 51 0 (spComb 0 case2MRow_51 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_52 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 52 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_52_bind : case2MRow_52 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 52 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_52_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 52 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_52_ok : checkLimbsB 32 4294967296 1009 1050 52 0 (spComb 0 case2MRow_52 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_53 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 53 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_53_bind : case2MRow_53 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 53 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_53_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 53 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_53_ok : checkLimbsB 32 4294967296 1009 1050 53 0 (spComb 0 case2MRow_53 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_54 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 54 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_54_bind : case2MRow_54 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 54 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_54_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 54 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_54_ok : checkLimbsB 32 4294967296 1009 1050 54 0 (spComb 0 case2MRow_54 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_55 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 55 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_55_bind : case2MRow_55 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 55 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_55_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 55 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_55_ok : checkLimbsB 32 4294967296 1009 1050 55 0 (spComb 0 case2MRow_55 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_56 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 56 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_56_bind : case2MRow_56 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 56 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_56_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 56 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_56_ok : checkLimbsB 32 4294967296 1009 1050 56 0 (spComb 0 case2MRow_56 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_57 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 57 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_57_bind : case2MRow_57 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 57 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_57_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 57 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_57_ok : checkLimbsB 32 4294967296 1009 1050 57 0 (spComb 0 case2MRow_57 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_58 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 58 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_58_bind : case2MRow_58 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 58 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_58_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 58 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_58_ok : checkLimbsB 32 4294967296 1009 1050 58 0 (spComb 0 case2MRow_58 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_59 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 59 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_59_bind : case2MRow_59 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 59 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_59_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 59 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_59_ok : checkLimbsB 32 4294967296 1009 1050 59 0 (spComb 0 case2MRow_59 case2NPacked) = true := case2Product (by decide +kernel)

end Conjectures.Erdos.P931
