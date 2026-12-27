module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_0 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 0 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_0_bind : case9MRow_0 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 0 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_0_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 0 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_0_ok : checkLimbsB 32 4294967296 1009 1919 0 0 (spComb 0 case9MRow_0 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1_bind : case9MRow_1 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1_ok : checkLimbsB 32 4294967296 1009 1919 1 0 (spComb 0 case9MRow_1 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_2 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 2 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_2_bind : case9MRow_2 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 2 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_2_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 2 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_2_ok : checkLimbsB 32 4294967296 1009 1919 2 0 (spComb 0 case9MRow_2 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_3 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 3 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_3_bind : case9MRow_3 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 3 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_3_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 3 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_3_ok : checkLimbsB 32 4294967296 1009 1919 3 0 (spComb 0 case9MRow_3 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_4 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 4 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_4_bind : case9MRow_4 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 4 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_4_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 4 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_4_ok : checkLimbsB 32 4294967296 1009 1919 4 0 (spComb 0 case9MRow_4 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_5 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 5 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_5_bind : case9MRow_5 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 5 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_5_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 5 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_5_ok : checkLimbsB 32 4294967296 1009 1919 5 0 (spComb 0 case9MRow_5 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_6 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 6 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_6_bind : case9MRow_6 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 6 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_6_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 6 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_6_ok : checkLimbsB 32 4294967296 1009 1919 6 0 (spComb 0 case9MRow_6 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_7 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 7 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_7_bind : case9MRow_7 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 7 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_7_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 7 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_7_ok : checkLimbsB 32 4294967296 1009 1919 7 0 (spComb 0 case9MRow_7 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_8 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 8 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_8_bind : case9MRow_8 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 8 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_8_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 8 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_8_ok : checkLimbsB 32 4294967296 1009 1919 8 0 (spComb 0 case9MRow_8 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_9 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 9 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_9_bind : case9MRow_9 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 9 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_9_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 9 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_9_ok : checkLimbsB 32 4294967296 1009 1919 9 0 (spComb 0 case9MRow_9 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_10 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 10 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_10_bind : case9MRow_10 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 10 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_10_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 10 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_10_ok : checkLimbsB 32 4294967296 1009 1919 10 0 (spComb 0 case9MRow_10 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_11 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 11 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_11_bind : case9MRow_11 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 11 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_11_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 11 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_11_ok : checkLimbsB 32 4294967296 1009 1919 11 0 (spComb 0 case9MRow_11 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_12 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 12 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_12_bind : case9MRow_12 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 12 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_12_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 12 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_12_ok : checkLimbsB 32 4294967296 1009 1919 12 0 (spComb 0 case9MRow_12 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_13 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 13 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_13_bind : case9MRow_13 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 13 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_13_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 13 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_13_ok : checkLimbsB 32 4294967296 1009 1919 13 0 (spComb 0 case9MRow_13 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_14 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 14 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_14_bind : case9MRow_14 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 14 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_14_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 14 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_14_ok : checkLimbsB 32 4294967296 1009 1919 14 0 (spComb 0 case9MRow_14 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_15 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 15 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_15_bind : case9MRow_15 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 15 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_15_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 15 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_15_ok : checkLimbsB 32 4294967296 1009 1919 15 0 (spComb 0 case9MRow_15 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_16 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 16 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_16_bind : case9MRow_16 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 16 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_16_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 16 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_16_ok : checkLimbsB 32 4294967296 1009 1919 16 0 (spComb 0 case9MRow_16 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_17 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 17 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_17_bind : case9MRow_17 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 17 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_17_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 17 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_17_ok : checkLimbsB 32 4294967296 1009 1919 17 0 (spComb 0 case9MRow_17 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_18 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 18 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_18_bind : case9MRow_18 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 18 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_18_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 18 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_18_ok : checkLimbsB 32 4294967296 1009 1919 18 0 (spComb 0 case9MRow_18 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_19 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 19 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_19_bind : case9MRow_19 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 19 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_19_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 19 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_19_ok : checkLimbsB 32 4294967296 1009 1919 19 0 (spComb 0 case9MRow_19 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_20 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 20 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_20_bind : case9MRow_20 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 20 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_20_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 20 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_20_ok : checkLimbsB 32 4294967296 1009 1919 20 0 (spComb 0 case9MRow_20 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_21 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 21 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_21_bind : case9MRow_21 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 21 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_21_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 21 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_21_ok : checkLimbsB 32 4294967296 1009 1919 21 0 (spComb 0 case9MRow_21 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_22 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 22 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_22_bind : case9MRow_22 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 22 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_22_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 22 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_22_ok : checkLimbsB 32 4294967296 1009 1919 22 0 (spComb 0 case9MRow_22 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_23 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 23 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_23_bind : case9MRow_23 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 23 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_23_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 23 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_23_ok : checkLimbsB 32 4294967296 1009 1919 23 0 (spComb 0 case9MRow_23 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_24 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 24 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_24_bind : case9MRow_24 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 24 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_24_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 24 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_24_ok : checkLimbsB 32 4294967296 1009 1919 24 0 (spComb 0 case9MRow_24 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_25 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 25 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_25_bind : case9MRow_25 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 25 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_25_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 25 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_25_ok : checkLimbsB 32 4294967296 1009 1919 25 0 (spComb 0 case9MRow_25 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_26 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 26 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_26_bind : case9MRow_26 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 26 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_26_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 26 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_26_ok : checkLimbsB 32 4294967296 1009 1919 26 0 (spComb 0 case9MRow_26 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_27 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 27 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_27_bind : case9MRow_27 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 27 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_27_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 27 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_27_ok : checkLimbsB 32 4294967296 1009 1919 27 0 (spComb 0 case9MRow_27 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_28 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 28 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_28_bind : case9MRow_28 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 28 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_28_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 28 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_28_ok : checkLimbsB 32 4294967296 1009 1919 28 0 (spComb 0 case9MRow_28 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_29 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 29 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_29_bind : case9MRow_29 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 29 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_29_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 29 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_29_ok : checkLimbsB 32 4294967296 1009 1919 29 0 (spComb 0 case9MRow_29 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_30 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 30 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_30_bind : case9MRow_30 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 30 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_30_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 30 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_30_ok : checkLimbsB 32 4294967296 1009 1919 30 0 (spComb 0 case9MRow_30 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_31 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 31 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_31_bind : case9MRow_31 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 31 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_31_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 31 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_31_ok : checkLimbsB 32 4294967296 1009 1919 31 0 (spComb 0 case9MRow_31 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_32 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 32 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_32_bind : case9MRow_32 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 32 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_32_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 32 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_32_ok : checkLimbsB 32 4294967296 1009 1919 32 0 (spComb 0 case9MRow_32 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_33 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 33 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_33_bind : case9MRow_33 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 33 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_33_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 33 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_33_ok : checkLimbsB 32 4294967296 1009 1919 33 0 (spComb 0 case9MRow_33 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_34 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 34 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_34_bind : case9MRow_34 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 34 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_34_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 34 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_34_ok : checkLimbsB 32 4294967296 1009 1919 34 0 (spComb 0 case9MRow_34 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_35 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 35 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_35_bind : case9MRow_35 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 35 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_35_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 35 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_35_ok : checkLimbsB 32 4294967296 1009 1919 35 0 (spComb 0 case9MRow_35 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_36 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 36 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_36_bind : case9MRow_36 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 36 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_36_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 36 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_36_ok : checkLimbsB 32 4294967296 1009 1919 36 0 (spComb 0 case9MRow_36 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_37 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 37 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_37_bind : case9MRow_37 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 37 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_37_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 37 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_37_ok : checkLimbsB 32 4294967296 1009 1919 37 0 (spComb 0 case9MRow_37 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_38 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 38 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_38_bind : case9MRow_38 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 38 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_38_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 38 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_38_ok : checkLimbsB 32 4294967296 1009 1919 38 0 (spComb 0 case9MRow_38 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_39 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 39 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_39_bind : case9MRow_39 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 39 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_39_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 39 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_39_ok : checkLimbsB 32 4294967296 1009 1919 39 0 (spComb 0 case9MRow_39 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_40 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 40 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_40_bind : case9MRow_40 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 40 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_40_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 40 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_40_ok : checkLimbsB 32 4294967296 1009 1919 40 0 (spComb 0 case9MRow_40 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_41 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 41 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_41_bind : case9MRow_41 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 41 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_41_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 41 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_41_ok : checkLimbsB 32 4294967296 1009 1919 41 0 (spComb 0 case9MRow_41 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_42 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 42 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_42_bind : case9MRow_42 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 42 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_42_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 42 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_42_ok : checkLimbsB 32 4294967296 1009 1919 42 0 (spComb 0 case9MRow_42 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_43 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 43 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_43_bind : case9MRow_43 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 43 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_43_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 43 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_43_ok : checkLimbsB 32 4294967296 1009 1919 43 0 (spComb 0 case9MRow_43 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_44 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 44 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_44_bind : case9MRow_44 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 44 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_44_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 44 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_44_ok : checkLimbsB 32 4294967296 1009 1919 44 0 (spComb 0 case9MRow_44 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
