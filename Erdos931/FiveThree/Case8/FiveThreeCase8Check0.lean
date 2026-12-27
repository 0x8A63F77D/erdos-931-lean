module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case8.FiveThreeCase8NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case8MRow_0 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 0 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_0_bind : case8MRow_0 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 0 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_0_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 0 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_0_ok : checkLimbsB 32 4294967296 1009 1286 0 0 (spComb 0 case8MRow_0 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1_bind : case8MRow_1 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1_ok : checkLimbsB 32 4294967296 1009 1286 1 0 (spComb 0 case8MRow_1 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_2 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 2 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_2_bind : case8MRow_2 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 2 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_2_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 2 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_2_ok : checkLimbsB 32 4294967296 1009 1286 2 0 (spComb 0 case8MRow_2 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_3 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 3 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_3_bind : case8MRow_3 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 3 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_3_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 3 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_3_ok : checkLimbsB 32 4294967296 1009 1286 3 0 (spComb 0 case8MRow_3 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_4 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 4 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_4_bind : case8MRow_4 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 4 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_4_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 4 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_4_ok : checkLimbsB 32 4294967296 1009 1286 4 0 (spComb 0 case8MRow_4 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_5 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 5 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_5_bind : case8MRow_5 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 5 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_5_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 5 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_5_ok : checkLimbsB 32 4294967296 1009 1286 5 0 (spComb 0 case8MRow_5 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_6 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 6 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_6_bind : case8MRow_6 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 6 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_6_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 6 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_6_ok : checkLimbsB 32 4294967296 1009 1286 6 0 (spComb 0 case8MRow_6 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_7 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 7 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_7_bind : case8MRow_7 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 7 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_7_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 7 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_7_ok : checkLimbsB 32 4294967296 1009 1286 7 0 (spComb 0 case8MRow_7 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_8 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 8 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_8_bind : case8MRow_8 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 8 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_8_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 8 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_8_ok : checkLimbsB 32 4294967296 1009 1286 8 0 (spComb 0 case8MRow_8 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_9 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 9 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_9_bind : case8MRow_9 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 9 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_9_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 9 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_9_ok : checkLimbsB 32 4294967296 1009 1286 9 0 (spComb 0 case8MRow_9 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_10 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 10 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_10_bind : case8MRow_10 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 10 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_10_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 10 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_10_ok : checkLimbsB 32 4294967296 1009 1286 10 0 (spComb 0 case8MRow_10 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_11 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 11 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_11_bind : case8MRow_11 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 11 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_11_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 11 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_11_ok : checkLimbsB 32 4294967296 1009 1286 11 0 (spComb 0 case8MRow_11 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_12 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 12 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_12_bind : case8MRow_12 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 12 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_12_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 12 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_12_ok : checkLimbsB 32 4294967296 1009 1286 12 0 (spComb 0 case8MRow_12 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_13 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 13 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_13_bind : case8MRow_13 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 13 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_13_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 13 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_13_ok : checkLimbsB 32 4294967296 1009 1286 13 0 (spComb 0 case8MRow_13 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_14 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 14 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_14_bind : case8MRow_14 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 14 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_14_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 14 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_14_ok : checkLimbsB 32 4294967296 1009 1286 14 0 (spComb 0 case8MRow_14 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_15 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 15 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_15_bind : case8MRow_15 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 15 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_15_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 15 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_15_ok : checkLimbsB 32 4294967296 1009 1286 15 0 (spComb 0 case8MRow_15 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_16 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 16 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_16_bind : case8MRow_16 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 16 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_16_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 16 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_16_ok : checkLimbsB 32 4294967296 1009 1286 16 0 (spComb 0 case8MRow_16 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_17 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 17 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_17_bind : case8MRow_17 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 17 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_17_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 17 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_17_ok : checkLimbsB 32 4294967296 1009 1286 17 0 (spComb 0 case8MRow_17 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_18 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 18 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_18_bind : case8MRow_18 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 18 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_18_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 18 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_18_ok : checkLimbsB 32 4294967296 1009 1286 18 0 (spComb 0 case8MRow_18 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_19 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 19 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_19_bind : case8MRow_19 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 19 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_19_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 19 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_19_ok : checkLimbsB 32 4294967296 1009 1286 19 0 (spComb 0 case8MRow_19 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_20 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 20 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_20_bind : case8MRow_20 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 20 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_20_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 20 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_20_ok : checkLimbsB 32 4294967296 1009 1286 20 0 (spComb 0 case8MRow_20 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_21 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 21 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_21_bind : case8MRow_21 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 21 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_21_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 21 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_21_ok : checkLimbsB 32 4294967296 1009 1286 21 0 (spComb 0 case8MRow_21 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_22 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 22 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_22_bind : case8MRow_22 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 22 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_22_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 22 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_22_ok : checkLimbsB 32 4294967296 1009 1286 22 0 (spComb 0 case8MRow_22 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_23 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 23 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_23_bind : case8MRow_23 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 23 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_23_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 23 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_23_ok : checkLimbsB 32 4294967296 1009 1286 23 0 (spComb 0 case8MRow_23 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_24 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 24 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_24_bind : case8MRow_24 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 24 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_24_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 24 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_24_ok : checkLimbsB 32 4294967296 1009 1286 24 0 (spComb 0 case8MRow_24 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_25 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 25 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_25_bind : case8MRow_25 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 25 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_25_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 25 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_25_ok : checkLimbsB 32 4294967296 1009 1286 25 0 (spComb 0 case8MRow_25 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_26 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 26 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_26_bind : case8MRow_26 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 26 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_26_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 26 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_26_ok : checkLimbsB 32 4294967296 1009 1286 26 0 (spComb 0 case8MRow_26 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_27 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 27 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_27_bind : case8MRow_27 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 27 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_27_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 27 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_27_ok : checkLimbsB 32 4294967296 1009 1286 27 0 (spComb 0 case8MRow_27 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_28 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 28 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_28_bind : case8MRow_28 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 28 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_28_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 28 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_28_ok : checkLimbsB 32 4294967296 1009 1286 28 0 (spComb 0 case8MRow_28 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_29 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 29 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_29_bind : case8MRow_29 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 29 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_29_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 29 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_29_ok : checkLimbsB 32 4294967296 1009 1286 29 0 (spComb 0 case8MRow_29 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_30 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 30 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_30_bind : case8MRow_30 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 30 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_30_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 30 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_30_ok : checkLimbsB 32 4294967296 1009 1286 30 0 (spComb 0 case8MRow_30 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_31 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 31 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_31_bind : case8MRow_31 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 31 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_31_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 31 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_31_ok : checkLimbsB 32 4294967296 1009 1286 31 0 (spComb 0 case8MRow_31 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_32 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 32 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_32_bind : case8MRow_32 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 32 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_32_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 32 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_32_ok : checkLimbsB 32 4294967296 1009 1286 32 0 (spComb 0 case8MRow_32 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_33 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 33 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_33_bind : case8MRow_33 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 33 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_33_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 33 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_33_ok : checkLimbsB 32 4294967296 1009 1286 33 0 (spComb 0 case8MRow_33 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_34 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 34 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_34_bind : case8MRow_34 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 34 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_34_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 34 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_34_ok : checkLimbsB 32 4294967296 1009 1286 34 0 (spComb 0 case8MRow_34 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_35 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 35 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_35_bind : case8MRow_35 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 35 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_35_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 35 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_35_ok : checkLimbsB 32 4294967296 1009 1286 35 0 (spComb 0 case8MRow_35 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_36 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 36 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_36_bind : case8MRow_36 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 36 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_36_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 36 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_36_ok : checkLimbsB 32 4294967296 1009 1286 36 0 (spComb 0 case8MRow_36 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_37 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 37 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_37_bind : case8MRow_37 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 37 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_37_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 37 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_37_ok : checkLimbsB 32 4294967296 1009 1286 37 0 (spComb 0 case8MRow_37 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_38 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 38 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_38_bind : case8MRow_38 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 38 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_38_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 38 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_38_ok : checkLimbsB 32 4294967296 1009 1286 38 0 (spComb 0 case8MRow_38 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_39 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 39 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_39_bind : case8MRow_39 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 39 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_39_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 39 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_39_ok : checkLimbsB 32 4294967296 1009 1286 39 0 (spComb 0 case8MRow_39 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_40 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 40 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_40_bind : case8MRow_40 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 40 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_40_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 40 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_40_ok : checkLimbsB 32 4294967296 1009 1286 40 0 (spComb 0 case8MRow_40 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_41 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 41 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_41_bind : case8MRow_41 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 41 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_41_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 41 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_41_ok : checkLimbsB 32 4294967296 1009 1286 41 0 (spComb 0 case8MRow_41 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_42 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 42 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_42_bind : case8MRow_42 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 42 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_42_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 42 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_42_ok : checkLimbsB 32 4294967296 1009 1286 42 0 (spComb 0 case8MRow_42 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_43 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 43 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_43_bind : case8MRow_43 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 43 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_43_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 43 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_43_ok : checkLimbsB 32 4294967296 1009 1286 43 0 (spComb 0 case8MRow_43 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_44 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 44 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_44_bind : case8MRow_44 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 44 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_44_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 44 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_44_ok : checkLimbsB 32 4294967296 1009 1286 44 0 (spComb 0 case8MRow_44 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_45 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 45 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_45_bind : case8MRow_45 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 45 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_45_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 45 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_45_ok : checkLimbsB 32 4294967296 1009 1286 45 0 (spComb 0 case8MRow_45 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_46 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 46 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_46_bind : case8MRow_46 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 46 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_46_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 46 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_46_ok : checkLimbsB 32 4294967296 1009 1286 46 0 (spComb 0 case8MRow_46 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_47 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 47 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_47_bind : case8MRow_47 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 47 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_47_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 47 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_47_ok : checkLimbsB 32 4294967296 1009 1286 47 0 (spComb 0 case8MRow_47 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_48 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 48 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_48_bind : case8MRow_48 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 48 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_48_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 48 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_48_ok : checkLimbsB 32 4294967296 1009 1286 48 0 (spComb 0 case8MRow_48 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_49 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 49 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_49_bind : case8MRow_49 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 49 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_49_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 49 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_49_ok : checkLimbsB 32 4294967296 1009 1286 49 0 (spComb 0 case8MRow_49 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRows_0 : List (List ℕ) := [
  case8MRow_0, case8MRow_1, case8MRow_2, case8MRow_3, case8MRow_4, case8MRow_5, case8MRow_6, case8MRow_7,
  case8MRow_8, case8MRow_9, case8MRow_10, case8MRow_11, case8MRow_12, case8MRow_13, case8MRow_14, case8MRow_15,
  case8MRow_16, case8MRow_17, case8MRow_18, case8MRow_19, case8MRow_20, case8MRow_21, case8MRow_22, case8MRow_23,
  case8MRow_24, case8MRow_25, case8MRow_26, case8MRow_27, case8MRow_28, case8MRow_29, case8MRow_30, case8MRow_31,
  case8MRow_32, case8MRow_33, case8MRow_34, case8MRow_35, case8MRow_36, case8MRow_37, case8MRow_38, case8MRow_39,
  case8MRow_40, case8MRow_41, case8MRow_42, case8MRow_43, case8MRow_44, case8MRow_45, case8MRow_46, case8MRow_47,
  case8MRow_48, case8MRow_49
]
theorem case8MRows_0_len : case8MRows_0.length = 50 := by simp only [case8MRows_0, List.length_cons, List.length_nil]

theorem case8NBound_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 50) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 25
    (Packed53.rangeSplit 12
      (Packed53.rangeSplit 6
        (Packed53.rangeSplit 3
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case8NBound_0_ok)
            (Packed53.rangeSplit 2
              (Packed53.rangeOne case8NBound_1_ok)
              (Packed53.rangeOne case8NBound_2_ok)))
          (Packed53.rangeSplit 4
            (Packed53.rangeOne case8NBound_3_ok)
            (Packed53.rangeSplit 5
              (Packed53.rangeOne case8NBound_4_ok)
              (Packed53.rangeOne case8NBound_5_ok))))
        (Packed53.rangeSplit 9
          (Packed53.rangeSplit 7
            (Packed53.rangeOne case8NBound_6_ok)
            (Packed53.rangeSplit 8
              (Packed53.rangeOne case8NBound_7_ok)
              (Packed53.rangeOne case8NBound_8_ok)))
          (Packed53.rangeSplit 10
            (Packed53.rangeOne case8NBound_9_ok)
            (Packed53.rangeSplit 11
              (Packed53.rangeOne case8NBound_10_ok)
              (Packed53.rangeOne case8NBound_11_ok)))))
      (Packed53.rangeSplit 18
        (Packed53.rangeSplit 15
          (Packed53.rangeSplit 13
            (Packed53.rangeOne case8NBound_12_ok)
            (Packed53.rangeSplit 14
              (Packed53.rangeOne case8NBound_13_ok)
              (Packed53.rangeOne case8NBound_14_ok)))
          (Packed53.rangeSplit 16
            (Packed53.rangeOne case8NBound_15_ok)
            (Packed53.rangeSplit 17
              (Packed53.rangeOne case8NBound_16_ok)
              (Packed53.rangeOne case8NBound_17_ok))))
        (Packed53.rangeSplit 21
          (Packed53.rangeSplit 19
            (Packed53.rangeOne case8NBound_18_ok)
            (Packed53.rangeSplit 20
              (Packed53.rangeOne case8NBound_19_ok)
              (Packed53.rangeOne case8NBound_20_ok)))
          (Packed53.rangeSplit 23
            (Packed53.rangeSplit 22
              (Packed53.rangeOne case8NBound_21_ok)
              (Packed53.rangeOne case8NBound_22_ok))
            (Packed53.rangeSplit 24
              (Packed53.rangeOne case8NBound_23_ok)
              (Packed53.rangeOne case8NBound_24_ok))))))
    (Packed53.rangeSplit 37
      (Packed53.rangeSplit 31
        (Packed53.rangeSplit 28
          (Packed53.rangeSplit 26
            (Packed53.rangeOne case8NBound_25_ok)
            (Packed53.rangeSplit 27
              (Packed53.rangeOne case8NBound_26_ok)
              (Packed53.rangeOne case8NBound_27_ok)))
          (Packed53.rangeSplit 29
            (Packed53.rangeOne case8NBound_28_ok)
            (Packed53.rangeSplit 30
              (Packed53.rangeOne case8NBound_29_ok)
              (Packed53.rangeOne case8NBound_30_ok))))
        (Packed53.rangeSplit 34
          (Packed53.rangeSplit 32
            (Packed53.rangeOne case8NBound_31_ok)
            (Packed53.rangeSplit 33
              (Packed53.rangeOne case8NBound_32_ok)
              (Packed53.rangeOne case8NBound_33_ok)))
          (Packed53.rangeSplit 35
            (Packed53.rangeOne case8NBound_34_ok)
            (Packed53.rangeSplit 36
              (Packed53.rangeOne case8NBound_35_ok)
              (Packed53.rangeOne case8NBound_36_ok)))))
      (Packed53.rangeSplit 43
        (Packed53.rangeSplit 40
          (Packed53.rangeSplit 38
            (Packed53.rangeOne case8NBound_37_ok)
            (Packed53.rangeSplit 39
              (Packed53.rangeOne case8NBound_38_ok)
              (Packed53.rangeOne case8NBound_39_ok)))
          (Packed53.rangeSplit 41
            (Packed53.rangeOne case8NBound_40_ok)
            (Packed53.rangeSplit 42
              (Packed53.rangeOne case8NBound_41_ok)
              (Packed53.rangeOne case8NBound_42_ok))))
        (Packed53.rangeSplit 46
          (Packed53.rangeSplit 44
            (Packed53.rangeOne case8NBound_43_ok)
            (Packed53.rangeSplit 45
              (Packed53.rangeOne case8NBound_44_ok)
              (Packed53.rangeOne case8NBound_45_ok)))
          (Packed53.rangeSplit 48
            (Packed53.rangeSplit 47
              (Packed53.rangeOne case8NBound_46_ok)
              (Packed53.rangeOne case8NBound_47_ok))
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case8NBound_48_ok)
              (Packed53.rangeOne case8NBound_49_ok)))))))

theorem case8MRow_bind_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 50) :
    case8MRows_0.getD (i - 0) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 25
    (Packed53.rangeSplit 12
      (Packed53.rangeSplit 6
        (Packed53.rangeSplit 3
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case8MRow_0_bind)
            (Packed53.rangeSplit 2
              (Packed53.rangeOne case8MRow_1_bind)
              (Packed53.rangeOne case8MRow_2_bind)))
          (Packed53.rangeSplit 4
            (Packed53.rangeOne case8MRow_3_bind)
            (Packed53.rangeSplit 5
              (Packed53.rangeOne case8MRow_4_bind)
              (Packed53.rangeOne case8MRow_5_bind))))
        (Packed53.rangeSplit 9
          (Packed53.rangeSplit 7
            (Packed53.rangeOne case8MRow_6_bind)
            (Packed53.rangeSplit 8
              (Packed53.rangeOne case8MRow_7_bind)
              (Packed53.rangeOne case8MRow_8_bind)))
          (Packed53.rangeSplit 10
            (Packed53.rangeOne case8MRow_9_bind)
            (Packed53.rangeSplit 11
              (Packed53.rangeOne case8MRow_10_bind)
              (Packed53.rangeOne case8MRow_11_bind)))))
      (Packed53.rangeSplit 18
        (Packed53.rangeSplit 15
          (Packed53.rangeSplit 13
            (Packed53.rangeOne case8MRow_12_bind)
            (Packed53.rangeSplit 14
              (Packed53.rangeOne case8MRow_13_bind)
              (Packed53.rangeOne case8MRow_14_bind)))
          (Packed53.rangeSplit 16
            (Packed53.rangeOne case8MRow_15_bind)
            (Packed53.rangeSplit 17
              (Packed53.rangeOne case8MRow_16_bind)
              (Packed53.rangeOne case8MRow_17_bind))))
        (Packed53.rangeSplit 21
          (Packed53.rangeSplit 19
            (Packed53.rangeOne case8MRow_18_bind)
            (Packed53.rangeSplit 20
              (Packed53.rangeOne case8MRow_19_bind)
              (Packed53.rangeOne case8MRow_20_bind)))
          (Packed53.rangeSplit 23
            (Packed53.rangeSplit 22
              (Packed53.rangeOne case8MRow_21_bind)
              (Packed53.rangeOne case8MRow_22_bind))
            (Packed53.rangeSplit 24
              (Packed53.rangeOne case8MRow_23_bind)
              (Packed53.rangeOne case8MRow_24_bind))))))
    (Packed53.rangeSplit 37
      (Packed53.rangeSplit 31
        (Packed53.rangeSplit 28
          (Packed53.rangeSplit 26
            (Packed53.rangeOne case8MRow_25_bind)
            (Packed53.rangeSplit 27
              (Packed53.rangeOne case8MRow_26_bind)
              (Packed53.rangeOne case8MRow_27_bind)))
          (Packed53.rangeSplit 29
            (Packed53.rangeOne case8MRow_28_bind)
            (Packed53.rangeSplit 30
              (Packed53.rangeOne case8MRow_29_bind)
              (Packed53.rangeOne case8MRow_30_bind))))
        (Packed53.rangeSplit 34
          (Packed53.rangeSplit 32
            (Packed53.rangeOne case8MRow_31_bind)
            (Packed53.rangeSplit 33
              (Packed53.rangeOne case8MRow_32_bind)
              (Packed53.rangeOne case8MRow_33_bind)))
          (Packed53.rangeSplit 35
            (Packed53.rangeOne case8MRow_34_bind)
            (Packed53.rangeSplit 36
              (Packed53.rangeOne case8MRow_35_bind)
              (Packed53.rangeOne case8MRow_36_bind)))))
      (Packed53.rangeSplit 43
        (Packed53.rangeSplit 40
          (Packed53.rangeSplit 38
            (Packed53.rangeOne case8MRow_37_bind)
            (Packed53.rangeSplit 39
              (Packed53.rangeOne case8MRow_38_bind)
              (Packed53.rangeOne case8MRow_39_bind)))
          (Packed53.rangeSplit 41
            (Packed53.rangeOne case8MRow_40_bind)
            (Packed53.rangeSplit 42
              (Packed53.rangeOne case8MRow_41_bind)
              (Packed53.rangeOne case8MRow_42_bind))))
        (Packed53.rangeSplit 46
          (Packed53.rangeSplit 44
            (Packed53.rangeOne case8MRow_43_bind)
            (Packed53.rangeSplit 45
              (Packed53.rangeOne case8MRow_44_bind)
              (Packed53.rangeOne case8MRow_45_bind)))
          (Packed53.rangeSplit 48
            (Packed53.rangeSplit 47
              (Packed53.rangeOne case8MRow_46_bind)
              (Packed53.rangeOne case8MRow_47_bind))
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case8MRow_48_bind)
              (Packed53.rangeOne case8MRow_49_bind)))))))

theorem case8Row_ok_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 50) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MRows_0.getD (i - 0) []) case8NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 25
    (Packed53.rangeSplit 12
      (Packed53.rangeSplit 6
        (Packed53.rangeSplit 3
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case8Row_0_ok)
            (Packed53.rangeSplit 2
              (Packed53.rangeOne case8Row_1_ok)
              (Packed53.rangeOne case8Row_2_ok)))
          (Packed53.rangeSplit 4
            (Packed53.rangeOne case8Row_3_ok)
            (Packed53.rangeSplit 5
              (Packed53.rangeOne case8Row_4_ok)
              (Packed53.rangeOne case8Row_5_ok))))
        (Packed53.rangeSplit 9
          (Packed53.rangeSplit 7
            (Packed53.rangeOne case8Row_6_ok)
            (Packed53.rangeSplit 8
              (Packed53.rangeOne case8Row_7_ok)
              (Packed53.rangeOne case8Row_8_ok)))
          (Packed53.rangeSplit 10
            (Packed53.rangeOne case8Row_9_ok)
            (Packed53.rangeSplit 11
              (Packed53.rangeOne case8Row_10_ok)
              (Packed53.rangeOne case8Row_11_ok)))))
      (Packed53.rangeSplit 18
        (Packed53.rangeSplit 15
          (Packed53.rangeSplit 13
            (Packed53.rangeOne case8Row_12_ok)
            (Packed53.rangeSplit 14
              (Packed53.rangeOne case8Row_13_ok)
              (Packed53.rangeOne case8Row_14_ok)))
          (Packed53.rangeSplit 16
            (Packed53.rangeOne case8Row_15_ok)
            (Packed53.rangeSplit 17
              (Packed53.rangeOne case8Row_16_ok)
              (Packed53.rangeOne case8Row_17_ok))))
        (Packed53.rangeSplit 21
          (Packed53.rangeSplit 19
            (Packed53.rangeOne case8Row_18_ok)
            (Packed53.rangeSplit 20
              (Packed53.rangeOne case8Row_19_ok)
              (Packed53.rangeOne case8Row_20_ok)))
          (Packed53.rangeSplit 23
            (Packed53.rangeSplit 22
              (Packed53.rangeOne case8Row_21_ok)
              (Packed53.rangeOne case8Row_22_ok))
            (Packed53.rangeSplit 24
              (Packed53.rangeOne case8Row_23_ok)
              (Packed53.rangeOne case8Row_24_ok))))))
    (Packed53.rangeSplit 37
      (Packed53.rangeSplit 31
        (Packed53.rangeSplit 28
          (Packed53.rangeSplit 26
            (Packed53.rangeOne case8Row_25_ok)
            (Packed53.rangeSplit 27
              (Packed53.rangeOne case8Row_26_ok)
              (Packed53.rangeOne case8Row_27_ok)))
          (Packed53.rangeSplit 29
            (Packed53.rangeOne case8Row_28_ok)
            (Packed53.rangeSplit 30
              (Packed53.rangeOne case8Row_29_ok)
              (Packed53.rangeOne case8Row_30_ok))))
        (Packed53.rangeSplit 34
          (Packed53.rangeSplit 32
            (Packed53.rangeOne case8Row_31_ok)
            (Packed53.rangeSplit 33
              (Packed53.rangeOne case8Row_32_ok)
              (Packed53.rangeOne case8Row_33_ok)))
          (Packed53.rangeSplit 35
            (Packed53.rangeOne case8Row_34_ok)
            (Packed53.rangeSplit 36
              (Packed53.rangeOne case8Row_35_ok)
              (Packed53.rangeOne case8Row_36_ok)))))
      (Packed53.rangeSplit 43
        (Packed53.rangeSplit 40
          (Packed53.rangeSplit 38
            (Packed53.rangeOne case8Row_37_ok)
            (Packed53.rangeSplit 39
              (Packed53.rangeOne case8Row_38_ok)
              (Packed53.rangeOne case8Row_39_ok)))
          (Packed53.rangeSplit 41
            (Packed53.rangeOne case8Row_40_ok)
            (Packed53.rangeSplit 42
              (Packed53.rangeOne case8Row_41_ok)
              (Packed53.rangeOne case8Row_42_ok))))
        (Packed53.rangeSplit 46
          (Packed53.rangeSplit 44
            (Packed53.rangeOne case8Row_43_ok)
            (Packed53.rangeSplit 45
              (Packed53.rangeOne case8Row_44_ok)
              (Packed53.rangeOne case8Row_45_ok)))
          (Packed53.rangeSplit 48
            (Packed53.rangeSplit 47
              (Packed53.rangeOne case8Row_46_ok)
              (Packed53.rangeOne case8Row_47_ok))
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case8Row_48_ok)
              (Packed53.rangeOne case8Row_49_ok)))))))

end Conjectures.Erdos.P931
