module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_0 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 0 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_0_bind : case5MRow_0 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 0 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_0_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 0 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_0_ok : checkLimbsB 32 4294967296 1009 1397 0 0 (spComb 0 case5MRow_0 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1_bind : case5MRow_1 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1_ok : checkLimbsB 32 4294967296 1009 1397 1 0 (spComb 0 case5MRow_1 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_2 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 2 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_2_bind : case5MRow_2 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 2 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_2_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 2 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_2_ok : checkLimbsB 32 4294967296 1009 1397 2 0 (spComb 0 case5MRow_2 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_3 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 3 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_3_bind : case5MRow_3 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 3 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_3_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 3 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_3_ok : checkLimbsB 32 4294967296 1009 1397 3 0 (spComb 0 case5MRow_3 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_4 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 4 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_4_bind : case5MRow_4 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 4 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_4_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 4 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_4_ok : checkLimbsB 32 4294967296 1009 1397 4 0 (spComb 0 case5MRow_4 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_5 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 5 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_5_bind : case5MRow_5 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 5 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_5_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 5 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_5_ok : checkLimbsB 32 4294967296 1009 1397 5 0 (spComb 0 case5MRow_5 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_6 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 6 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_6_bind : case5MRow_6 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 6 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_6_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 6 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_6_ok : checkLimbsB 32 4294967296 1009 1397 6 0 (spComb 0 case5MRow_6 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_7 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 7 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_7_bind : case5MRow_7 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 7 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_7_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 7 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_7_ok : checkLimbsB 32 4294967296 1009 1397 7 0 (spComb 0 case5MRow_7 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_8 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 8 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_8_bind : case5MRow_8 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 8 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_8_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 8 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_8_ok : checkLimbsB 32 4294967296 1009 1397 8 0 (spComb 0 case5MRow_8 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_9 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 9 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_9_bind : case5MRow_9 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 9 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_9_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 9 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_9_ok : checkLimbsB 32 4294967296 1009 1397 9 0 (spComb 0 case5MRow_9 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_10 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 10 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_10_bind : case5MRow_10 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 10 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_10_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 10 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_10_ok : checkLimbsB 32 4294967296 1009 1397 10 0 (spComb 0 case5MRow_10 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_11 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 11 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_11_bind : case5MRow_11 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 11 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_11_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 11 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_11_ok : checkLimbsB 32 4294967296 1009 1397 11 0 (spComb 0 case5MRow_11 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_12 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 12 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_12_bind : case5MRow_12 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 12 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_12_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 12 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_12_ok : checkLimbsB 32 4294967296 1009 1397 12 0 (spComb 0 case5MRow_12 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_13 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 13 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_13_bind : case5MRow_13 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 13 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_13_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 13 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_13_ok : checkLimbsB 32 4294967296 1009 1397 13 0 (spComb 0 case5MRow_13 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_14 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 14 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_14_bind : case5MRow_14 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 14 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_14_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 14 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_14_ok : checkLimbsB 32 4294967296 1009 1397 14 0 (spComb 0 case5MRow_14 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_15 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 15 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_15_bind : case5MRow_15 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 15 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_15_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 15 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_15_ok : checkLimbsB 32 4294967296 1009 1397 15 0 (spComb 0 case5MRow_15 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_16 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 16 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_16_bind : case5MRow_16 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 16 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_16_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 16 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_16_ok : checkLimbsB 32 4294967296 1009 1397 16 0 (spComb 0 case5MRow_16 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_17 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 17 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_17_bind : case5MRow_17 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 17 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_17_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 17 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_17_ok : checkLimbsB 32 4294967296 1009 1397 17 0 (spComb 0 case5MRow_17 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_18 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 18 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_18_bind : case5MRow_18 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 18 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_18_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 18 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_18_ok : checkLimbsB 32 4294967296 1009 1397 18 0 (spComb 0 case5MRow_18 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_19 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 19 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_19_bind : case5MRow_19 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 19 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_19_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 19 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_19_ok : checkLimbsB 32 4294967296 1009 1397 19 0 (spComb 0 case5MRow_19 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_20 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 20 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_20_bind : case5MRow_20 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 20 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_20_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 20 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_20_ok : checkLimbsB 32 4294967296 1009 1397 20 0 (spComb 0 case5MRow_20 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_21 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 21 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_21_bind : case5MRow_21 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 21 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_21_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 21 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_21_ok : checkLimbsB 32 4294967296 1009 1397 21 0 (spComb 0 case5MRow_21 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_22 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 22 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_22_bind : case5MRow_22 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 22 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_22_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 22 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_22_ok : checkLimbsB 32 4294967296 1009 1397 22 0 (spComb 0 case5MRow_22 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_23 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 23 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_23_bind : case5MRow_23 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 23 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_23_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 23 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_23_ok : checkLimbsB 32 4294967296 1009 1397 23 0 (spComb 0 case5MRow_23 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_24 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 24 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_24_bind : case5MRow_24 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 24 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_24_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 24 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_24_ok : checkLimbsB 32 4294967296 1009 1397 24 0 (spComb 0 case5MRow_24 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_25 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 25 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_25_bind : case5MRow_25 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 25 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_25_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 25 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_25_ok : checkLimbsB 32 4294967296 1009 1397 25 0 (spComb 0 case5MRow_25 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_26 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 26 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_26_bind : case5MRow_26 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 26 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_26_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 26 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_26_ok : checkLimbsB 32 4294967296 1009 1397 26 0 (spComb 0 case5MRow_26 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_27 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 27 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_27_bind : case5MRow_27 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 27 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_27_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 27 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_27_ok : checkLimbsB 32 4294967296 1009 1397 27 0 (spComb 0 case5MRow_27 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_28 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 28 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_28_bind : case5MRow_28 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 28 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_28_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 28 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_28_ok : checkLimbsB 32 4294967296 1009 1397 28 0 (spComb 0 case5MRow_28 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_29 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 29 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_29_bind : case5MRow_29 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 29 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_29_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 29 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_29_ok : checkLimbsB 32 4294967296 1009 1397 29 0 (spComb 0 case5MRow_29 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_30 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 30 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_30_bind : case5MRow_30 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 30 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_30_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 30 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_30_ok : checkLimbsB 32 4294967296 1009 1397 30 0 (spComb 0 case5MRow_30 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_31 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 31 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_31_bind : case5MRow_31 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 31 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_31_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 31 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_31_ok : checkLimbsB 32 4294967296 1009 1397 31 0 (spComb 0 case5MRow_31 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_32 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 32 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_32_bind : case5MRow_32 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 32 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_32_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 32 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_32_ok : checkLimbsB 32 4294967296 1009 1397 32 0 (spComb 0 case5MRow_32 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_33 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 33 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_33_bind : case5MRow_33 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 33 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_33_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 33 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_33_ok : checkLimbsB 32 4294967296 1009 1397 33 0 (spComb 0 case5MRow_33 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_34 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 34 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_34_bind : case5MRow_34 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 34 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_34_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 34 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_34_ok : checkLimbsB 32 4294967296 1009 1397 34 0 (spComb 0 case5MRow_34 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_35 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 35 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_35_bind : case5MRow_35 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 35 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_35_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 35 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_35_ok : checkLimbsB 32 4294967296 1009 1397 35 0 (spComb 0 case5MRow_35 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_36 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 36 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_36_bind : case5MRow_36 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 36 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_36_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 36 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_36_ok : checkLimbsB 32 4294967296 1009 1397 36 0 (spComb 0 case5MRow_36 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_37 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 37 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_37_bind : case5MRow_37 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 37 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_37_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 37 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_37_ok : checkLimbsB 32 4294967296 1009 1397 37 0 (spComb 0 case5MRow_37 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_38 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 38 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_38_bind : case5MRow_38 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 38 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_38_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 38 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_38_ok : checkLimbsB 32 4294967296 1009 1397 38 0 (spComb 0 case5MRow_38 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_39 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 39 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_39_bind : case5MRow_39 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 39 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_39_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 39 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_39_ok : checkLimbsB 32 4294967296 1009 1397 39 0 (spComb 0 case5MRow_39 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_40 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 40 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_40_bind : case5MRow_40 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 40 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_40_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 40 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_40_ok : checkLimbsB 32 4294967296 1009 1397 40 0 (spComb 0 case5MRow_40 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_41 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 41 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_41_bind : case5MRow_41 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 41 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_41_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 41 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_41_ok : checkLimbsB 32 4294967296 1009 1397 41 0 (spComb 0 case5MRow_41 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_42 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 42 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_42_bind : case5MRow_42 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 42 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_42_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 42 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_42_ok : checkLimbsB 32 4294967296 1009 1397 42 0 (spComb 0 case5MRow_42 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_43 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 43 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_43_bind : case5MRow_43 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 43 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_43_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 43 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_43_ok : checkLimbsB 32 4294967296 1009 1397 43 0 (spComb 0 case5MRow_43 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_44 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 44 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_44_bind : case5MRow_44 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 44 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_44_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 44 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_44_ok : checkLimbsB 32 4294967296 1009 1397 44 0 (spComb 0 case5MRow_44 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_45 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 45 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_45_bind : case5MRow_45 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 45 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_45_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 45 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_45_ok : checkLimbsB 32 4294967296 1009 1397 45 0 (spComb 0 case5MRow_45 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_46 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 46 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_46_bind : case5MRow_46 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 46 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_46_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 46 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_46_ok : checkLimbsB 32 4294967296 1009 1397 46 0 (spComb 0 case5MRow_46 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_47 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 47 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_47_bind : case5MRow_47 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 47 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_47_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 47 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_47_ok : checkLimbsB 32 4294967296 1009 1397 47 0 (spComb 0 case5MRow_47 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_48 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 48 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_48_bind : case5MRow_48 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 48 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_48_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 48 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_48_ok : checkLimbsB 32 4294967296 1009 1397 48 0 (spComb 0 case5MRow_48 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_49 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 49 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_49_bind : case5MRow_49 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 49 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_49_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 49 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_49_ok : checkLimbsB 32 4294967296 1009 1397 49 0 (spComb 0 case5MRow_49 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_0 : List (List ℕ) := [
  case5MRow_0, case5MRow_1, case5MRow_2, case5MRow_3, case5MRow_4, case5MRow_5, case5MRow_6, case5MRow_7,
  case5MRow_8, case5MRow_9, case5MRow_10, case5MRow_11, case5MRow_12, case5MRow_13, case5MRow_14, case5MRow_15,
  case5MRow_16, case5MRow_17, case5MRow_18, case5MRow_19, case5MRow_20, case5MRow_21, case5MRow_22, case5MRow_23,
  case5MRow_24, case5MRow_25, case5MRow_26, case5MRow_27, case5MRow_28, case5MRow_29, case5MRow_30, case5MRow_31,
  case5MRow_32, case5MRow_33, case5MRow_34, case5MRow_35, case5MRow_36, case5MRow_37, case5MRow_38, case5MRow_39,
  case5MRow_40, case5MRow_41, case5MRow_42, case5MRow_43, case5MRow_44, case5MRow_45, case5MRow_46, case5MRow_47,
  case5MRow_48, case5MRow_49
]
theorem case5MRows_0_len : case5MRows_0.length = 50 := by simp only [case5MRows_0, List.length_cons, List.length_nil]

theorem case5NBound_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 50) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 25
    (Packed53.rangeSplit 12
      (Packed53.rangeSplit 6
        (Packed53.rangeSplit 3
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case5NBound_0_ok)
            (Packed53.rangeSplit 2
              (Packed53.rangeOne case5NBound_1_ok)
              (Packed53.rangeOne case5NBound_2_ok)))
          (Packed53.rangeSplit 4
            (Packed53.rangeOne case5NBound_3_ok)
            (Packed53.rangeSplit 5
              (Packed53.rangeOne case5NBound_4_ok)
              (Packed53.rangeOne case5NBound_5_ok))))
        (Packed53.rangeSplit 9
          (Packed53.rangeSplit 7
            (Packed53.rangeOne case5NBound_6_ok)
            (Packed53.rangeSplit 8
              (Packed53.rangeOne case5NBound_7_ok)
              (Packed53.rangeOne case5NBound_8_ok)))
          (Packed53.rangeSplit 10
            (Packed53.rangeOne case5NBound_9_ok)
            (Packed53.rangeSplit 11
              (Packed53.rangeOne case5NBound_10_ok)
              (Packed53.rangeOne case5NBound_11_ok)))))
      (Packed53.rangeSplit 18
        (Packed53.rangeSplit 15
          (Packed53.rangeSplit 13
            (Packed53.rangeOne case5NBound_12_ok)
            (Packed53.rangeSplit 14
              (Packed53.rangeOne case5NBound_13_ok)
              (Packed53.rangeOne case5NBound_14_ok)))
          (Packed53.rangeSplit 16
            (Packed53.rangeOne case5NBound_15_ok)
            (Packed53.rangeSplit 17
              (Packed53.rangeOne case5NBound_16_ok)
              (Packed53.rangeOne case5NBound_17_ok))))
        (Packed53.rangeSplit 21
          (Packed53.rangeSplit 19
            (Packed53.rangeOne case5NBound_18_ok)
            (Packed53.rangeSplit 20
              (Packed53.rangeOne case5NBound_19_ok)
              (Packed53.rangeOne case5NBound_20_ok)))
          (Packed53.rangeSplit 23
            (Packed53.rangeSplit 22
              (Packed53.rangeOne case5NBound_21_ok)
              (Packed53.rangeOne case5NBound_22_ok))
            (Packed53.rangeSplit 24
              (Packed53.rangeOne case5NBound_23_ok)
              (Packed53.rangeOne case5NBound_24_ok))))))
    (Packed53.rangeSplit 37
      (Packed53.rangeSplit 31
        (Packed53.rangeSplit 28
          (Packed53.rangeSplit 26
            (Packed53.rangeOne case5NBound_25_ok)
            (Packed53.rangeSplit 27
              (Packed53.rangeOne case5NBound_26_ok)
              (Packed53.rangeOne case5NBound_27_ok)))
          (Packed53.rangeSplit 29
            (Packed53.rangeOne case5NBound_28_ok)
            (Packed53.rangeSplit 30
              (Packed53.rangeOne case5NBound_29_ok)
              (Packed53.rangeOne case5NBound_30_ok))))
        (Packed53.rangeSplit 34
          (Packed53.rangeSplit 32
            (Packed53.rangeOne case5NBound_31_ok)
            (Packed53.rangeSplit 33
              (Packed53.rangeOne case5NBound_32_ok)
              (Packed53.rangeOne case5NBound_33_ok)))
          (Packed53.rangeSplit 35
            (Packed53.rangeOne case5NBound_34_ok)
            (Packed53.rangeSplit 36
              (Packed53.rangeOne case5NBound_35_ok)
              (Packed53.rangeOne case5NBound_36_ok)))))
      (Packed53.rangeSplit 43
        (Packed53.rangeSplit 40
          (Packed53.rangeSplit 38
            (Packed53.rangeOne case5NBound_37_ok)
            (Packed53.rangeSplit 39
              (Packed53.rangeOne case5NBound_38_ok)
              (Packed53.rangeOne case5NBound_39_ok)))
          (Packed53.rangeSplit 41
            (Packed53.rangeOne case5NBound_40_ok)
            (Packed53.rangeSplit 42
              (Packed53.rangeOne case5NBound_41_ok)
              (Packed53.rangeOne case5NBound_42_ok))))
        (Packed53.rangeSplit 46
          (Packed53.rangeSplit 44
            (Packed53.rangeOne case5NBound_43_ok)
            (Packed53.rangeSplit 45
              (Packed53.rangeOne case5NBound_44_ok)
              (Packed53.rangeOne case5NBound_45_ok)))
          (Packed53.rangeSplit 48
            (Packed53.rangeSplit 47
              (Packed53.rangeOne case5NBound_46_ok)
              (Packed53.rangeOne case5NBound_47_ok))
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case5NBound_48_ok)
              (Packed53.rangeOne case5NBound_49_ok)))))))

theorem case5MRow_bind_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 50) :
    case5MRows_0.getD (i - 0) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 25
    (Packed53.rangeSplit 12
      (Packed53.rangeSplit 6
        (Packed53.rangeSplit 3
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case5MRow_0_bind)
            (Packed53.rangeSplit 2
              (Packed53.rangeOne case5MRow_1_bind)
              (Packed53.rangeOne case5MRow_2_bind)))
          (Packed53.rangeSplit 4
            (Packed53.rangeOne case5MRow_3_bind)
            (Packed53.rangeSplit 5
              (Packed53.rangeOne case5MRow_4_bind)
              (Packed53.rangeOne case5MRow_5_bind))))
        (Packed53.rangeSplit 9
          (Packed53.rangeSplit 7
            (Packed53.rangeOne case5MRow_6_bind)
            (Packed53.rangeSplit 8
              (Packed53.rangeOne case5MRow_7_bind)
              (Packed53.rangeOne case5MRow_8_bind)))
          (Packed53.rangeSplit 10
            (Packed53.rangeOne case5MRow_9_bind)
            (Packed53.rangeSplit 11
              (Packed53.rangeOne case5MRow_10_bind)
              (Packed53.rangeOne case5MRow_11_bind)))))
      (Packed53.rangeSplit 18
        (Packed53.rangeSplit 15
          (Packed53.rangeSplit 13
            (Packed53.rangeOne case5MRow_12_bind)
            (Packed53.rangeSplit 14
              (Packed53.rangeOne case5MRow_13_bind)
              (Packed53.rangeOne case5MRow_14_bind)))
          (Packed53.rangeSplit 16
            (Packed53.rangeOne case5MRow_15_bind)
            (Packed53.rangeSplit 17
              (Packed53.rangeOne case5MRow_16_bind)
              (Packed53.rangeOne case5MRow_17_bind))))
        (Packed53.rangeSplit 21
          (Packed53.rangeSplit 19
            (Packed53.rangeOne case5MRow_18_bind)
            (Packed53.rangeSplit 20
              (Packed53.rangeOne case5MRow_19_bind)
              (Packed53.rangeOne case5MRow_20_bind)))
          (Packed53.rangeSplit 23
            (Packed53.rangeSplit 22
              (Packed53.rangeOne case5MRow_21_bind)
              (Packed53.rangeOne case5MRow_22_bind))
            (Packed53.rangeSplit 24
              (Packed53.rangeOne case5MRow_23_bind)
              (Packed53.rangeOne case5MRow_24_bind))))))
    (Packed53.rangeSplit 37
      (Packed53.rangeSplit 31
        (Packed53.rangeSplit 28
          (Packed53.rangeSplit 26
            (Packed53.rangeOne case5MRow_25_bind)
            (Packed53.rangeSplit 27
              (Packed53.rangeOne case5MRow_26_bind)
              (Packed53.rangeOne case5MRow_27_bind)))
          (Packed53.rangeSplit 29
            (Packed53.rangeOne case5MRow_28_bind)
            (Packed53.rangeSplit 30
              (Packed53.rangeOne case5MRow_29_bind)
              (Packed53.rangeOne case5MRow_30_bind))))
        (Packed53.rangeSplit 34
          (Packed53.rangeSplit 32
            (Packed53.rangeOne case5MRow_31_bind)
            (Packed53.rangeSplit 33
              (Packed53.rangeOne case5MRow_32_bind)
              (Packed53.rangeOne case5MRow_33_bind)))
          (Packed53.rangeSplit 35
            (Packed53.rangeOne case5MRow_34_bind)
            (Packed53.rangeSplit 36
              (Packed53.rangeOne case5MRow_35_bind)
              (Packed53.rangeOne case5MRow_36_bind)))))
      (Packed53.rangeSplit 43
        (Packed53.rangeSplit 40
          (Packed53.rangeSplit 38
            (Packed53.rangeOne case5MRow_37_bind)
            (Packed53.rangeSplit 39
              (Packed53.rangeOne case5MRow_38_bind)
              (Packed53.rangeOne case5MRow_39_bind)))
          (Packed53.rangeSplit 41
            (Packed53.rangeOne case5MRow_40_bind)
            (Packed53.rangeSplit 42
              (Packed53.rangeOne case5MRow_41_bind)
              (Packed53.rangeOne case5MRow_42_bind))))
        (Packed53.rangeSplit 46
          (Packed53.rangeSplit 44
            (Packed53.rangeOne case5MRow_43_bind)
            (Packed53.rangeSplit 45
              (Packed53.rangeOne case5MRow_44_bind)
              (Packed53.rangeOne case5MRow_45_bind)))
          (Packed53.rangeSplit 48
            (Packed53.rangeSplit 47
              (Packed53.rangeOne case5MRow_46_bind)
              (Packed53.rangeOne case5MRow_47_bind))
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case5MRow_48_bind)
              (Packed53.rangeOne case5MRow_49_bind)))))))

theorem case5Row_ok_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 50) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_0.getD (i - 0) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 25
    (Packed53.rangeSplit 12
      (Packed53.rangeSplit 6
        (Packed53.rangeSplit 3
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case5Row_0_ok)
            (Packed53.rangeSplit 2
              (Packed53.rangeOne case5Row_1_ok)
              (Packed53.rangeOne case5Row_2_ok)))
          (Packed53.rangeSplit 4
            (Packed53.rangeOne case5Row_3_ok)
            (Packed53.rangeSplit 5
              (Packed53.rangeOne case5Row_4_ok)
              (Packed53.rangeOne case5Row_5_ok))))
        (Packed53.rangeSplit 9
          (Packed53.rangeSplit 7
            (Packed53.rangeOne case5Row_6_ok)
            (Packed53.rangeSplit 8
              (Packed53.rangeOne case5Row_7_ok)
              (Packed53.rangeOne case5Row_8_ok)))
          (Packed53.rangeSplit 10
            (Packed53.rangeOne case5Row_9_ok)
            (Packed53.rangeSplit 11
              (Packed53.rangeOne case5Row_10_ok)
              (Packed53.rangeOne case5Row_11_ok)))))
      (Packed53.rangeSplit 18
        (Packed53.rangeSplit 15
          (Packed53.rangeSplit 13
            (Packed53.rangeOne case5Row_12_ok)
            (Packed53.rangeSplit 14
              (Packed53.rangeOne case5Row_13_ok)
              (Packed53.rangeOne case5Row_14_ok)))
          (Packed53.rangeSplit 16
            (Packed53.rangeOne case5Row_15_ok)
            (Packed53.rangeSplit 17
              (Packed53.rangeOne case5Row_16_ok)
              (Packed53.rangeOne case5Row_17_ok))))
        (Packed53.rangeSplit 21
          (Packed53.rangeSplit 19
            (Packed53.rangeOne case5Row_18_ok)
            (Packed53.rangeSplit 20
              (Packed53.rangeOne case5Row_19_ok)
              (Packed53.rangeOne case5Row_20_ok)))
          (Packed53.rangeSplit 23
            (Packed53.rangeSplit 22
              (Packed53.rangeOne case5Row_21_ok)
              (Packed53.rangeOne case5Row_22_ok))
            (Packed53.rangeSplit 24
              (Packed53.rangeOne case5Row_23_ok)
              (Packed53.rangeOne case5Row_24_ok))))))
    (Packed53.rangeSplit 37
      (Packed53.rangeSplit 31
        (Packed53.rangeSplit 28
          (Packed53.rangeSplit 26
            (Packed53.rangeOne case5Row_25_ok)
            (Packed53.rangeSplit 27
              (Packed53.rangeOne case5Row_26_ok)
              (Packed53.rangeOne case5Row_27_ok)))
          (Packed53.rangeSplit 29
            (Packed53.rangeOne case5Row_28_ok)
            (Packed53.rangeSplit 30
              (Packed53.rangeOne case5Row_29_ok)
              (Packed53.rangeOne case5Row_30_ok))))
        (Packed53.rangeSplit 34
          (Packed53.rangeSplit 32
            (Packed53.rangeOne case5Row_31_ok)
            (Packed53.rangeSplit 33
              (Packed53.rangeOne case5Row_32_ok)
              (Packed53.rangeOne case5Row_33_ok)))
          (Packed53.rangeSplit 35
            (Packed53.rangeOne case5Row_34_ok)
            (Packed53.rangeSplit 36
              (Packed53.rangeOne case5Row_35_ok)
              (Packed53.rangeOne case5Row_36_ok)))))
      (Packed53.rangeSplit 43
        (Packed53.rangeSplit 40
          (Packed53.rangeSplit 38
            (Packed53.rangeOne case5Row_37_ok)
            (Packed53.rangeSplit 39
              (Packed53.rangeOne case5Row_38_ok)
              (Packed53.rangeOne case5Row_39_ok)))
          (Packed53.rangeSplit 41
            (Packed53.rangeOne case5Row_40_ok)
            (Packed53.rangeSplit 42
              (Packed53.rangeOne case5Row_41_ok)
              (Packed53.rangeOne case5Row_42_ok))))
        (Packed53.rangeSplit 46
          (Packed53.rangeSplit 44
            (Packed53.rangeOne case5Row_43_ok)
            (Packed53.rangeSplit 45
              (Packed53.rangeOne case5Row_44_ok)
              (Packed53.rangeOne case5Row_45_ok)))
          (Packed53.rangeSplit 48
            (Packed53.rangeSplit 47
              (Packed53.rangeOne case5Row_46_ok)
              (Packed53.rangeOne case5Row_47_ok))
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case5Row_48_ok)
              (Packed53.rangeOne case5Row_49_ok)))))))

end Conjectures.Erdos.P931
