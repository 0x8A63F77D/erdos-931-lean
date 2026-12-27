module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case10.FiveThreeCase10NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case10MRow_0 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 0 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_0_bind : case10MRow_0 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 0 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_0_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 0 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_0_ok : checkLimbsB 32 4294967296 1009 1017 0 0 (spComb 0 case10MRow_0 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_1 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_1_bind : case10MRow_1 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_1_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 1 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_1_ok : checkLimbsB 32 4294967296 1009 1017 1 0 (spComb 0 case10MRow_1 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_2 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 2 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_2_bind : case10MRow_2 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 2 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_2_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 2 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_2_ok : checkLimbsB 32 4294967296 1009 1017 2 0 (spComb 0 case10MRow_2 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_3 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 3 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_3_bind : case10MRow_3 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 3 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_3_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 3 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_3_ok : checkLimbsB 32 4294967296 1009 1017 3 0 (spComb 0 case10MRow_3 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_4 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 4 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_4_bind : case10MRow_4 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 4 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_4_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 4 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_4_ok : checkLimbsB 32 4294967296 1009 1017 4 0 (spComb 0 case10MRow_4 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_5 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 5 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_5_bind : case10MRow_5 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 5 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_5_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 5 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_5_ok : checkLimbsB 32 4294967296 1009 1017 5 0 (spComb 0 case10MRow_5 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_6 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 6 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_6_bind : case10MRow_6 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 6 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_6_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 6 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_6_ok : checkLimbsB 32 4294967296 1009 1017 6 0 (spComb 0 case10MRow_6 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_7 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 7 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_7_bind : case10MRow_7 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 7 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_7_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 7 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_7_ok : checkLimbsB 32 4294967296 1009 1017 7 0 (spComb 0 case10MRow_7 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_8 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 8 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_8_bind : case10MRow_8 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 8 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_8_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 8 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_8_ok : checkLimbsB 32 4294967296 1009 1017 8 0 (spComb 0 case10MRow_8 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_9 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 9 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_9_bind : case10MRow_9 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 9 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_9_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 9 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_9_ok : checkLimbsB 32 4294967296 1009 1017 9 0 (spComb 0 case10MRow_9 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_10 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 10 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_10_bind : case10MRow_10 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 10 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_10_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 10 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_10_ok : checkLimbsB 32 4294967296 1009 1017 10 0 (spComb 0 case10MRow_10 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_11 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 11 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_11_bind : case10MRow_11 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 11 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_11_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 11 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_11_ok : checkLimbsB 32 4294967296 1009 1017 11 0 (spComb 0 case10MRow_11 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_12 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 12 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_12_bind : case10MRow_12 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 12 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_12_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 12 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_12_ok : checkLimbsB 32 4294967296 1009 1017 12 0 (spComb 0 case10MRow_12 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_13 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 13 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_13_bind : case10MRow_13 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 13 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_13_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 13 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_13_ok : checkLimbsB 32 4294967296 1009 1017 13 0 (spComb 0 case10MRow_13 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_14 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 14 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_14_bind : case10MRow_14 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 14 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_14_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 14 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_14_ok : checkLimbsB 32 4294967296 1009 1017 14 0 (spComb 0 case10MRow_14 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_15 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 15 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_15_bind : case10MRow_15 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 15 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_15_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 15 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_15_ok : checkLimbsB 32 4294967296 1009 1017 15 0 (spComb 0 case10MRow_15 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_16 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 16 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_16_bind : case10MRow_16 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 16 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_16_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 16 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_16_ok : checkLimbsB 32 4294967296 1009 1017 16 0 (spComb 0 case10MRow_16 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_17 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 17 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_17_bind : case10MRow_17 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 17 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_17_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 17 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_17_ok : checkLimbsB 32 4294967296 1009 1017 17 0 (spComb 0 case10MRow_17 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_18 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 18 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_18_bind : case10MRow_18 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 18 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_18_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 18 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_18_ok : checkLimbsB 32 4294967296 1009 1017 18 0 (spComb 0 case10MRow_18 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_19 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 19 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_19_bind : case10MRow_19 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 19 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_19_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 19 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_19_ok : checkLimbsB 32 4294967296 1009 1017 19 0 (spComb 0 case10MRow_19 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_20 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 20 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_20_bind : case10MRow_20 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 20 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_20_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 20 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_20_ok : checkLimbsB 32 4294967296 1009 1017 20 0 (spComb 0 case10MRow_20 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_21 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 21 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_21_bind : case10MRow_21 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 21 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_21_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 21 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_21_ok : checkLimbsB 32 4294967296 1009 1017 21 0 (spComb 0 case10MRow_21 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_22 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 22 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_22_bind : case10MRow_22 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 22 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_22_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 22 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_22_ok : checkLimbsB 32 4294967296 1009 1017 22 0 (spComb 0 case10MRow_22 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_23 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 23 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_23_bind : case10MRow_23 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 23 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_23_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 23 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_23_ok : checkLimbsB 32 4294967296 1009 1017 23 0 (spComb 0 case10MRow_23 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_24 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 24 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_24_bind : case10MRow_24 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 24 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_24_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 24 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_24_ok : checkLimbsB 32 4294967296 1009 1017 24 0 (spComb 0 case10MRow_24 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_25 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 25 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_25_bind : case10MRow_25 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 25 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_25_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 25 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_25_ok : checkLimbsB 32 4294967296 1009 1017 25 0 (spComb 0 case10MRow_25 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_26 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 26 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_26_bind : case10MRow_26 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 26 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_26_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 26 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_26_ok : checkLimbsB 32 4294967296 1009 1017 26 0 (spComb 0 case10MRow_26 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_27 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 27 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_27_bind : case10MRow_27 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 27 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_27_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 27 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_27_ok : checkLimbsB 32 4294967296 1009 1017 27 0 (spComb 0 case10MRow_27 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_28 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 28 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_28_bind : case10MRow_28 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 28 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_28_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 28 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_28_ok : checkLimbsB 32 4294967296 1009 1017 28 0 (spComb 0 case10MRow_28 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_29 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 29 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_29_bind : case10MRow_29 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 29 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_29_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 29 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_29_ok : checkLimbsB 32 4294967296 1009 1017 29 0 (spComb 0 case10MRow_29 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_30 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 30 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_30_bind : case10MRow_30 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 30 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_30_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 30 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_30_ok : checkLimbsB 32 4294967296 1009 1017 30 0 (spComb 0 case10MRow_30 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_31 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 31 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_31_bind : case10MRow_31 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 31 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_31_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 31 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_31_ok : checkLimbsB 32 4294967296 1009 1017 31 0 (spComb 0 case10MRow_31 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_32 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 32 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_32_bind : case10MRow_32 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 32 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_32_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 32 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_32_ok : checkLimbsB 32 4294967296 1009 1017 32 0 (spComb 0 case10MRow_32 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_33 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 33 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_33_bind : case10MRow_33 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 33 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_33_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 33 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_33_ok : checkLimbsB 32 4294967296 1009 1017 33 0 (spComb 0 case10MRow_33 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_34 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 34 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_34_bind : case10MRow_34 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 34 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_34_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 34 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_34_ok : checkLimbsB 32 4294967296 1009 1017 34 0 (spComb 0 case10MRow_34 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_35 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 35 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_35_bind : case10MRow_35 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 35 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_35_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 35 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_35_ok : checkLimbsB 32 4294967296 1009 1017 35 0 (spComb 0 case10MRow_35 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_36 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 36 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_36_bind : case10MRow_36 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 36 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_36_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 36 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_36_ok : checkLimbsB 32 4294967296 1009 1017 36 0 (spComb 0 case10MRow_36 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_37 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 37 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_37_bind : case10MRow_37 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 37 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_37_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 37 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_37_ok : checkLimbsB 32 4294967296 1009 1017 37 0 (spComb 0 case10MRow_37 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_38 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 38 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_38_bind : case10MRow_38 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 38 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_38_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 38 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_38_ok : checkLimbsB 32 4294967296 1009 1017 38 0 (spComb 0 case10MRow_38 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_39 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 39 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_39_bind : case10MRow_39 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 39 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_39_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 39 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_39_ok : checkLimbsB 32 4294967296 1009 1017 39 0 (spComb 0 case10MRow_39 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_40 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 40 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_40_bind : case10MRow_40 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 40 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_40_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 40 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_40_ok : checkLimbsB 32 4294967296 1009 1017 40 0 (spComb 0 case10MRow_40 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_41 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 41 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_41_bind : case10MRow_41 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 41 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_41_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 41 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_41_ok : checkLimbsB 32 4294967296 1009 1017 41 0 (spComb 0 case10MRow_41 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_42 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 42 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_42_bind : case10MRow_42 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 42 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_42_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 42 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_42_ok : checkLimbsB 32 4294967296 1009 1017 42 0 (spComb 0 case10MRow_42 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_43 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 43 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_43_bind : case10MRow_43 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 43 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_43_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 43 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_43_ok : checkLimbsB 32 4294967296 1009 1017 43 0 (spComb 0 case10MRow_43 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_44 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 44 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_44_bind : case10MRow_44 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 44 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_44_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 44 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_44_ok : checkLimbsB 32 4294967296 1009 1017 44 0 (spComb 0 case10MRow_44 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_45 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 45 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_45_bind : case10MRow_45 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 45 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_45_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 45 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_45_ok : checkLimbsB 32 4294967296 1009 1017 45 0 (spComb 0 case10MRow_45 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_46 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 46 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_46_bind : case10MRow_46 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 46 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_46_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 46 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_46_ok : checkLimbsB 32 4294967296 1009 1017 46 0 (spComb 0 case10MRow_46 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_47 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 47 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_47_bind : case10MRow_47 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 47 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_47_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 47 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_47_ok : checkLimbsB 32 4294967296 1009 1017 47 0 (spComb 0 case10MRow_47 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_48 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 48 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_48_bind : case10MRow_48 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 48 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_48_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 48 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_48_ok : checkLimbsB 32 4294967296 1009 1017 48 0 (spComb 0 case10MRow_48 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_49 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 49 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_49_bind : case10MRow_49 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 49 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_49_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 49 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_49_ok : checkLimbsB 32 4294967296 1009 1017 49 0 (spComb 0 case10MRow_49 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_50 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 50 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_50_bind : case10MRow_50 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 50 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_50_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 50 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_50_ok : checkLimbsB 32 4294967296 1009 1017 50 0 (spComb 0 case10MRow_50 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_51 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 51 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_51_bind : case10MRow_51 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 51 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_51_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 51 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_51_ok : checkLimbsB 32 4294967296 1009 1017 51 0 (spComb 0 case10MRow_51 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_52 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 52 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_52_bind : case10MRow_52 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 52 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_52_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 52 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_52_ok : checkLimbsB 32 4294967296 1009 1017 52 0 (spComb 0 case10MRow_52 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_53 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 53 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_53_bind : case10MRow_53 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 53 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_53_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 53 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_53_ok : checkLimbsB 32 4294967296 1009 1017 53 0 (spComb 0 case10MRow_53 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_54 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 54 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_54_bind : case10MRow_54 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 54 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_54_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 54 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_54_ok : checkLimbsB 32 4294967296 1009 1017 54 0 (spComb 0 case10MRow_54 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_55 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 55 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_55_bind : case10MRow_55 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 55 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_55_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 55 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_55_ok : checkLimbsB 32 4294967296 1009 1017 55 0 (spComb 0 case10MRow_55 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_56 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 56 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_56_bind : case10MRow_56 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 56 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_56_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 56 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_56_ok : checkLimbsB 32 4294967296 1009 1017 56 0 (spComb 0 case10MRow_56 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_57 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 57 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_57_bind : case10MRow_57 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 57 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_57_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 57 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_57_ok : checkLimbsB 32 4294967296 1009 1017 57 0 (spComb 0 case10MRow_57 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_58 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 58 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_58_bind : case10MRow_58 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 58 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_58_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 58 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_58_ok : checkLimbsB 32 4294967296 1009 1017 58 0 (spComb 0 case10MRow_58 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_59 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 59 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_59_bind : case10MRow_59 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 59 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_59_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 59 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_59_ok : checkLimbsB 32 4294967296 1009 1017 59 0 (spComb 0 case10MRow_59 case10NPacked) = true := case10Product (by decide +kernel)

end Conjectures.Erdos.P931
