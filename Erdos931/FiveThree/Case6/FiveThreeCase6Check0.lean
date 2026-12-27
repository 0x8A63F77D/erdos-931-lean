module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_0 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 0 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_0_bind : case6MRow_0 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 0 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_0_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 0 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_0_ok : checkLimbsB 32 4294967296 1009 1601 0 0 (spComb 0 case6MRow_0 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1_bind : case6MRow_1 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1_ok : checkLimbsB 32 4294967296 1009 1601 1 0 (spComb 0 case6MRow_1 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_2 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 2 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_2_bind : case6MRow_2 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 2 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_2_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 2 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_2_ok : checkLimbsB 32 4294967296 1009 1601 2 0 (spComb 0 case6MRow_2 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_3 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 3 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_3_bind : case6MRow_3 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 3 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_3_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 3 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_3_ok : checkLimbsB 32 4294967296 1009 1601 3 0 (spComb 0 case6MRow_3 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_4 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 4 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_4_bind : case6MRow_4 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 4 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_4_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 4 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_4_ok : checkLimbsB 32 4294967296 1009 1601 4 0 (spComb 0 case6MRow_4 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_5 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 5 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_5_bind : case6MRow_5 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 5 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_5_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 5 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_5_ok : checkLimbsB 32 4294967296 1009 1601 5 0 (spComb 0 case6MRow_5 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_6 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 6 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_6_bind : case6MRow_6 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 6 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_6_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 6 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_6_ok : checkLimbsB 32 4294967296 1009 1601 6 0 (spComb 0 case6MRow_6 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_7 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 7 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_7_bind : case6MRow_7 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 7 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_7_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 7 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_7_ok : checkLimbsB 32 4294967296 1009 1601 7 0 (spComb 0 case6MRow_7 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_8 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 8 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_8_bind : case6MRow_8 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 8 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_8_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 8 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_8_ok : checkLimbsB 32 4294967296 1009 1601 8 0 (spComb 0 case6MRow_8 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_9 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 9 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_9_bind : case6MRow_9 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 9 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_9_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 9 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_9_ok : checkLimbsB 32 4294967296 1009 1601 9 0 (spComb 0 case6MRow_9 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_10 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 10 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_10_bind : case6MRow_10 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 10 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_10_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 10 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_10_ok : checkLimbsB 32 4294967296 1009 1601 10 0 (spComb 0 case6MRow_10 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_11 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 11 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_11_bind : case6MRow_11 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 11 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_11_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 11 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_11_ok : checkLimbsB 32 4294967296 1009 1601 11 0 (spComb 0 case6MRow_11 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_12 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 12 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_12_bind : case6MRow_12 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 12 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_12_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 12 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_12_ok : checkLimbsB 32 4294967296 1009 1601 12 0 (spComb 0 case6MRow_12 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_13 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 13 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_13_bind : case6MRow_13 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 13 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_13_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 13 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_13_ok : checkLimbsB 32 4294967296 1009 1601 13 0 (spComb 0 case6MRow_13 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_14 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 14 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_14_bind : case6MRow_14 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 14 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_14_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 14 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_14_ok : checkLimbsB 32 4294967296 1009 1601 14 0 (spComb 0 case6MRow_14 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_15 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 15 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_15_bind : case6MRow_15 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 15 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_15_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 15 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_15_ok : checkLimbsB 32 4294967296 1009 1601 15 0 (spComb 0 case6MRow_15 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_16 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 16 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_16_bind : case6MRow_16 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 16 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_16_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 16 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_16_ok : checkLimbsB 32 4294967296 1009 1601 16 0 (spComb 0 case6MRow_16 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_17 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 17 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_17_bind : case6MRow_17 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 17 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_17_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 17 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_17_ok : checkLimbsB 32 4294967296 1009 1601 17 0 (spComb 0 case6MRow_17 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_18 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 18 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_18_bind : case6MRow_18 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 18 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_18_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 18 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_18_ok : checkLimbsB 32 4294967296 1009 1601 18 0 (spComb 0 case6MRow_18 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_19 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 19 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_19_bind : case6MRow_19 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 19 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_19_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 19 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_19_ok : checkLimbsB 32 4294967296 1009 1601 19 0 (spComb 0 case6MRow_19 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_20 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 20 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_20_bind : case6MRow_20 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 20 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_20_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 20 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_20_ok : checkLimbsB 32 4294967296 1009 1601 20 0 (spComb 0 case6MRow_20 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_21 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 21 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_21_bind : case6MRow_21 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 21 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_21_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 21 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_21_ok : checkLimbsB 32 4294967296 1009 1601 21 0 (spComb 0 case6MRow_21 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_22 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 22 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_22_bind : case6MRow_22 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 22 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_22_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 22 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_22_ok : checkLimbsB 32 4294967296 1009 1601 22 0 (spComb 0 case6MRow_22 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_23 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 23 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_23_bind : case6MRow_23 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 23 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_23_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 23 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_23_ok : checkLimbsB 32 4294967296 1009 1601 23 0 (spComb 0 case6MRow_23 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_24 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 24 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_24_bind : case6MRow_24 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 24 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_24_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 24 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_24_ok : checkLimbsB 32 4294967296 1009 1601 24 0 (spComb 0 case6MRow_24 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_25 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 25 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_25_bind : case6MRow_25 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 25 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_25_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 25 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_25_ok : checkLimbsB 32 4294967296 1009 1601 25 0 (spComb 0 case6MRow_25 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_26 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 26 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_26_bind : case6MRow_26 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 26 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_26_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 26 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_26_ok : checkLimbsB 32 4294967296 1009 1601 26 0 (spComb 0 case6MRow_26 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_27 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 27 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_27_bind : case6MRow_27 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 27 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_27_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 27 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_27_ok : checkLimbsB 32 4294967296 1009 1601 27 0 (spComb 0 case6MRow_27 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_28 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 28 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_28_bind : case6MRow_28 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 28 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_28_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 28 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_28_ok : checkLimbsB 32 4294967296 1009 1601 28 0 (spComb 0 case6MRow_28 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_29 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 29 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_29_bind : case6MRow_29 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 29 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_29_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 29 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_29_ok : checkLimbsB 32 4294967296 1009 1601 29 0 (spComb 0 case6MRow_29 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_30 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 30 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_30_bind : case6MRow_30 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 30 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_30_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 30 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_30_ok : checkLimbsB 32 4294967296 1009 1601 30 0 (spComb 0 case6MRow_30 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_31 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 31 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_31_bind : case6MRow_31 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 31 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_31_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 31 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_31_ok : checkLimbsB 32 4294967296 1009 1601 31 0 (spComb 0 case6MRow_31 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_32 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 32 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_32_bind : case6MRow_32 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 32 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_32_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 32 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_32_ok : checkLimbsB 32 4294967296 1009 1601 32 0 (spComb 0 case6MRow_32 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_33 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 33 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_33_bind : case6MRow_33 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 33 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_33_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 33 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_33_ok : checkLimbsB 32 4294967296 1009 1601 33 0 (spComb 0 case6MRow_33 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_34 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 34 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_34_bind : case6MRow_34 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 34 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_34_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 34 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_34_ok : checkLimbsB 32 4294967296 1009 1601 34 0 (spComb 0 case6MRow_34 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_35 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 35 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_35_bind : case6MRow_35 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 35 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_35_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 35 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_35_ok : checkLimbsB 32 4294967296 1009 1601 35 0 (spComb 0 case6MRow_35 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_36 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 36 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_36_bind : case6MRow_36 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 36 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_36_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 36 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_36_ok : checkLimbsB 32 4294967296 1009 1601 36 0 (spComb 0 case6MRow_36 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_37 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 37 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_37_bind : case6MRow_37 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 37 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_37_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 37 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_37_ok : checkLimbsB 32 4294967296 1009 1601 37 0 (spComb 0 case6MRow_37 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_38 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 38 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_38_bind : case6MRow_38 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 38 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_38_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 38 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_38_ok : checkLimbsB 32 4294967296 1009 1601 38 0 (spComb 0 case6MRow_38 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_39 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 39 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_39_bind : case6MRow_39 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 39 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_39_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 39 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_39_ok : checkLimbsB 32 4294967296 1009 1601 39 0 (spComb 0 case6MRow_39 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_40 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 40 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_40_bind : case6MRow_40 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 40 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_40_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 40 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_40_ok : checkLimbsB 32 4294967296 1009 1601 40 0 (spComb 0 case6MRow_40 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_41 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 41 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_41_bind : case6MRow_41 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 41 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_41_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 41 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_41_ok : checkLimbsB 32 4294967296 1009 1601 41 0 (spComb 0 case6MRow_41 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_42 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 42 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_42_bind : case6MRow_42 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 42 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_42_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 42 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_42_ok : checkLimbsB 32 4294967296 1009 1601 42 0 (spComb 0 case6MRow_42 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_43 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 43 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_43_bind : case6MRow_43 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 43 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_43_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 43 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_43_ok : checkLimbsB 32 4294967296 1009 1601 43 0 (spComb 0 case6MRow_43 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_44 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 44 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_44_bind : case6MRow_44 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 44 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_44_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 44 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_44_ok : checkLimbsB 32 4294967296 1009 1601 44 0 (spComb 0 case6MRow_44 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_0 : List (List ℕ) := [
  case6MRow_0, case6MRow_1, case6MRow_2, case6MRow_3, case6MRow_4, case6MRow_5, case6MRow_6, case6MRow_7,
  case6MRow_8, case6MRow_9, case6MRow_10, case6MRow_11, case6MRow_12, case6MRow_13, case6MRow_14, case6MRow_15,
  case6MRow_16, case6MRow_17, case6MRow_18, case6MRow_19, case6MRow_20, case6MRow_21, case6MRow_22, case6MRow_23,
  case6MRow_24, case6MRow_25, case6MRow_26, case6MRow_27, case6MRow_28, case6MRow_29, case6MRow_30, case6MRow_31,
  case6MRow_32, case6MRow_33, case6MRow_34, case6MRow_35, case6MRow_36, case6MRow_37, case6MRow_38, case6MRow_39,
  case6MRow_40, case6MRow_41, case6MRow_42, case6MRow_43, case6MRow_44
]
theorem case6MRows_0_len : case6MRows_0.length = 45 := by simp only [case6MRows_0, List.length_cons, List.length_nil]

theorem case6NBound_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 45) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 22
    (Packed53.rangeSplit 11
      (Packed53.rangeSplit 5
        (Packed53.rangeSplit 2
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case6NBound_0_ok)
            (Packed53.rangeOne case6NBound_1_ok))
          (Packed53.rangeSplit 3
            (Packed53.rangeOne case6NBound_2_ok)
            (Packed53.rangeSplit 4
              (Packed53.rangeOne case6NBound_3_ok)
              (Packed53.rangeOne case6NBound_4_ok))))
        (Packed53.rangeSplit 8
          (Packed53.rangeSplit 6
            (Packed53.rangeOne case6NBound_5_ok)
            (Packed53.rangeSplit 7
              (Packed53.rangeOne case6NBound_6_ok)
              (Packed53.rangeOne case6NBound_7_ok)))
          (Packed53.rangeSplit 9
            (Packed53.rangeOne case6NBound_8_ok)
            (Packed53.rangeSplit 10
              (Packed53.rangeOne case6NBound_9_ok)
              (Packed53.rangeOne case6NBound_10_ok)))))
      (Packed53.rangeSplit 16
        (Packed53.rangeSplit 13
          (Packed53.rangeSplit 12
            (Packed53.rangeOne case6NBound_11_ok)
            (Packed53.rangeOne case6NBound_12_ok))
          (Packed53.rangeSplit 14
            (Packed53.rangeOne case6NBound_13_ok)
            (Packed53.rangeSplit 15
              (Packed53.rangeOne case6NBound_14_ok)
              (Packed53.rangeOne case6NBound_15_ok))))
        (Packed53.rangeSplit 19
          (Packed53.rangeSplit 17
            (Packed53.rangeOne case6NBound_16_ok)
            (Packed53.rangeSplit 18
              (Packed53.rangeOne case6NBound_17_ok)
              (Packed53.rangeOne case6NBound_18_ok)))
          (Packed53.rangeSplit 20
            (Packed53.rangeOne case6NBound_19_ok)
            (Packed53.rangeSplit 21
              (Packed53.rangeOne case6NBound_20_ok)
              (Packed53.rangeOne case6NBound_21_ok))))))
    (Packed53.rangeSplit 33
      (Packed53.rangeSplit 27
        (Packed53.rangeSplit 24
          (Packed53.rangeSplit 23
            (Packed53.rangeOne case6NBound_22_ok)
            (Packed53.rangeOne case6NBound_23_ok))
          (Packed53.rangeSplit 25
            (Packed53.rangeOne case6NBound_24_ok)
            (Packed53.rangeSplit 26
              (Packed53.rangeOne case6NBound_25_ok)
              (Packed53.rangeOne case6NBound_26_ok))))
        (Packed53.rangeSplit 30
          (Packed53.rangeSplit 28
            (Packed53.rangeOne case6NBound_27_ok)
            (Packed53.rangeSplit 29
              (Packed53.rangeOne case6NBound_28_ok)
              (Packed53.rangeOne case6NBound_29_ok)))
          (Packed53.rangeSplit 31
            (Packed53.rangeOne case6NBound_30_ok)
            (Packed53.rangeSplit 32
              (Packed53.rangeOne case6NBound_31_ok)
              (Packed53.rangeOne case6NBound_32_ok)))))
      (Packed53.rangeSplit 39
        (Packed53.rangeSplit 36
          (Packed53.rangeSplit 34
            (Packed53.rangeOne case6NBound_33_ok)
            (Packed53.rangeSplit 35
              (Packed53.rangeOne case6NBound_34_ok)
              (Packed53.rangeOne case6NBound_35_ok)))
          (Packed53.rangeSplit 37
            (Packed53.rangeOne case6NBound_36_ok)
            (Packed53.rangeSplit 38
              (Packed53.rangeOne case6NBound_37_ok)
              (Packed53.rangeOne case6NBound_38_ok))))
        (Packed53.rangeSplit 42
          (Packed53.rangeSplit 40
            (Packed53.rangeOne case6NBound_39_ok)
            (Packed53.rangeSplit 41
              (Packed53.rangeOne case6NBound_40_ok)
              (Packed53.rangeOne case6NBound_41_ok)))
          (Packed53.rangeSplit 43
            (Packed53.rangeOne case6NBound_42_ok)
            (Packed53.rangeSplit 44
              (Packed53.rangeOne case6NBound_43_ok)
              (Packed53.rangeOne case6NBound_44_ok)))))))

theorem case6MRow_bind_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 45) :
    case6MRows_0.getD (i - 0) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 22
    (Packed53.rangeSplit 11
      (Packed53.rangeSplit 5
        (Packed53.rangeSplit 2
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case6MRow_0_bind)
            (Packed53.rangeOne case6MRow_1_bind))
          (Packed53.rangeSplit 3
            (Packed53.rangeOne case6MRow_2_bind)
            (Packed53.rangeSplit 4
              (Packed53.rangeOne case6MRow_3_bind)
              (Packed53.rangeOne case6MRow_4_bind))))
        (Packed53.rangeSplit 8
          (Packed53.rangeSplit 6
            (Packed53.rangeOne case6MRow_5_bind)
            (Packed53.rangeSplit 7
              (Packed53.rangeOne case6MRow_6_bind)
              (Packed53.rangeOne case6MRow_7_bind)))
          (Packed53.rangeSplit 9
            (Packed53.rangeOne case6MRow_8_bind)
            (Packed53.rangeSplit 10
              (Packed53.rangeOne case6MRow_9_bind)
              (Packed53.rangeOne case6MRow_10_bind)))))
      (Packed53.rangeSplit 16
        (Packed53.rangeSplit 13
          (Packed53.rangeSplit 12
            (Packed53.rangeOne case6MRow_11_bind)
            (Packed53.rangeOne case6MRow_12_bind))
          (Packed53.rangeSplit 14
            (Packed53.rangeOne case6MRow_13_bind)
            (Packed53.rangeSplit 15
              (Packed53.rangeOne case6MRow_14_bind)
              (Packed53.rangeOne case6MRow_15_bind))))
        (Packed53.rangeSplit 19
          (Packed53.rangeSplit 17
            (Packed53.rangeOne case6MRow_16_bind)
            (Packed53.rangeSplit 18
              (Packed53.rangeOne case6MRow_17_bind)
              (Packed53.rangeOne case6MRow_18_bind)))
          (Packed53.rangeSplit 20
            (Packed53.rangeOne case6MRow_19_bind)
            (Packed53.rangeSplit 21
              (Packed53.rangeOne case6MRow_20_bind)
              (Packed53.rangeOne case6MRow_21_bind))))))
    (Packed53.rangeSplit 33
      (Packed53.rangeSplit 27
        (Packed53.rangeSplit 24
          (Packed53.rangeSplit 23
            (Packed53.rangeOne case6MRow_22_bind)
            (Packed53.rangeOne case6MRow_23_bind))
          (Packed53.rangeSplit 25
            (Packed53.rangeOne case6MRow_24_bind)
            (Packed53.rangeSplit 26
              (Packed53.rangeOne case6MRow_25_bind)
              (Packed53.rangeOne case6MRow_26_bind))))
        (Packed53.rangeSplit 30
          (Packed53.rangeSplit 28
            (Packed53.rangeOne case6MRow_27_bind)
            (Packed53.rangeSplit 29
              (Packed53.rangeOne case6MRow_28_bind)
              (Packed53.rangeOne case6MRow_29_bind)))
          (Packed53.rangeSplit 31
            (Packed53.rangeOne case6MRow_30_bind)
            (Packed53.rangeSplit 32
              (Packed53.rangeOne case6MRow_31_bind)
              (Packed53.rangeOne case6MRow_32_bind)))))
      (Packed53.rangeSplit 39
        (Packed53.rangeSplit 36
          (Packed53.rangeSplit 34
            (Packed53.rangeOne case6MRow_33_bind)
            (Packed53.rangeSplit 35
              (Packed53.rangeOne case6MRow_34_bind)
              (Packed53.rangeOne case6MRow_35_bind)))
          (Packed53.rangeSplit 37
            (Packed53.rangeOne case6MRow_36_bind)
            (Packed53.rangeSplit 38
              (Packed53.rangeOne case6MRow_37_bind)
              (Packed53.rangeOne case6MRow_38_bind))))
        (Packed53.rangeSplit 42
          (Packed53.rangeSplit 40
            (Packed53.rangeOne case6MRow_39_bind)
            (Packed53.rangeSplit 41
              (Packed53.rangeOne case6MRow_40_bind)
              (Packed53.rangeOne case6MRow_41_bind)))
          (Packed53.rangeSplit 43
            (Packed53.rangeOne case6MRow_42_bind)
            (Packed53.rangeSplit 44
              (Packed53.rangeOne case6MRow_43_bind)
              (Packed53.rangeOne case6MRow_44_bind)))))))

theorem case6Row_ok_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 45) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_0.getD (i - 0) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 22
    (Packed53.rangeSplit 11
      (Packed53.rangeSplit 5
        (Packed53.rangeSplit 2
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case6Row_0_ok)
            (Packed53.rangeOne case6Row_1_ok))
          (Packed53.rangeSplit 3
            (Packed53.rangeOne case6Row_2_ok)
            (Packed53.rangeSplit 4
              (Packed53.rangeOne case6Row_3_ok)
              (Packed53.rangeOne case6Row_4_ok))))
        (Packed53.rangeSplit 8
          (Packed53.rangeSplit 6
            (Packed53.rangeOne case6Row_5_ok)
            (Packed53.rangeSplit 7
              (Packed53.rangeOne case6Row_6_ok)
              (Packed53.rangeOne case6Row_7_ok)))
          (Packed53.rangeSplit 9
            (Packed53.rangeOne case6Row_8_ok)
            (Packed53.rangeSplit 10
              (Packed53.rangeOne case6Row_9_ok)
              (Packed53.rangeOne case6Row_10_ok)))))
      (Packed53.rangeSplit 16
        (Packed53.rangeSplit 13
          (Packed53.rangeSplit 12
            (Packed53.rangeOne case6Row_11_ok)
            (Packed53.rangeOne case6Row_12_ok))
          (Packed53.rangeSplit 14
            (Packed53.rangeOne case6Row_13_ok)
            (Packed53.rangeSplit 15
              (Packed53.rangeOne case6Row_14_ok)
              (Packed53.rangeOne case6Row_15_ok))))
        (Packed53.rangeSplit 19
          (Packed53.rangeSplit 17
            (Packed53.rangeOne case6Row_16_ok)
            (Packed53.rangeSplit 18
              (Packed53.rangeOne case6Row_17_ok)
              (Packed53.rangeOne case6Row_18_ok)))
          (Packed53.rangeSplit 20
            (Packed53.rangeOne case6Row_19_ok)
            (Packed53.rangeSplit 21
              (Packed53.rangeOne case6Row_20_ok)
              (Packed53.rangeOne case6Row_21_ok))))))
    (Packed53.rangeSplit 33
      (Packed53.rangeSplit 27
        (Packed53.rangeSplit 24
          (Packed53.rangeSplit 23
            (Packed53.rangeOne case6Row_22_ok)
            (Packed53.rangeOne case6Row_23_ok))
          (Packed53.rangeSplit 25
            (Packed53.rangeOne case6Row_24_ok)
            (Packed53.rangeSplit 26
              (Packed53.rangeOne case6Row_25_ok)
              (Packed53.rangeOne case6Row_26_ok))))
        (Packed53.rangeSplit 30
          (Packed53.rangeSplit 28
            (Packed53.rangeOne case6Row_27_ok)
            (Packed53.rangeSplit 29
              (Packed53.rangeOne case6Row_28_ok)
              (Packed53.rangeOne case6Row_29_ok)))
          (Packed53.rangeSplit 31
            (Packed53.rangeOne case6Row_30_ok)
            (Packed53.rangeSplit 32
              (Packed53.rangeOne case6Row_31_ok)
              (Packed53.rangeOne case6Row_32_ok)))))
      (Packed53.rangeSplit 39
        (Packed53.rangeSplit 36
          (Packed53.rangeSplit 34
            (Packed53.rangeOne case6Row_33_ok)
            (Packed53.rangeSplit 35
              (Packed53.rangeOne case6Row_34_ok)
              (Packed53.rangeOne case6Row_35_ok)))
          (Packed53.rangeSplit 37
            (Packed53.rangeOne case6Row_36_ok)
            (Packed53.rangeSplit 38
              (Packed53.rangeOne case6Row_37_ok)
              (Packed53.rangeOne case6Row_38_ok))))
        (Packed53.rangeSplit 42
          (Packed53.rangeSplit 40
            (Packed53.rangeOne case6Row_39_ok)
            (Packed53.rangeSplit 41
              (Packed53.rangeOne case6Row_40_ok)
              (Packed53.rangeOne case6Row_41_ok)))
          (Packed53.rangeSplit 43
            (Packed53.rangeOne case6Row_42_ok)
            (Packed53.rangeSplit 44
              (Packed53.rangeOne case6Row_43_ok)
              (Packed53.rangeOne case6Row_44_ok)))))))

end Conjectures.Erdos.P931
