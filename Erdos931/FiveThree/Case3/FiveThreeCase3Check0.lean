module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_0 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 0 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_0_bind : case3MRow_0 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 0 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_0_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 0 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_0_ok : checkLimbsB 32 4294967296 1009 1649 0 0 (spComb 0 case3MRow_0 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1_bind : case3MRow_1 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1_ok : checkLimbsB 32 4294967296 1009 1649 1 0 (spComb 0 case3MRow_1 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_2 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 2 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_2_bind : case3MRow_2 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 2 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_2_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 2 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_2_ok : checkLimbsB 32 4294967296 1009 1649 2 0 (spComb 0 case3MRow_2 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_3 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 3 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_3_bind : case3MRow_3 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 3 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_3_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 3 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_3_ok : checkLimbsB 32 4294967296 1009 1649 3 0 (spComb 0 case3MRow_3 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_4 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 4 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_4_bind : case3MRow_4 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 4 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_4_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 4 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_4_ok : checkLimbsB 32 4294967296 1009 1649 4 0 (spComb 0 case3MRow_4 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_5 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 5 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_5_bind : case3MRow_5 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 5 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_5_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 5 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_5_ok : checkLimbsB 32 4294967296 1009 1649 5 0 (spComb 0 case3MRow_5 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_6 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 6 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_6_bind : case3MRow_6 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 6 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_6_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 6 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_6_ok : checkLimbsB 32 4294967296 1009 1649 6 0 (spComb 0 case3MRow_6 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_7 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 7 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_7_bind : case3MRow_7 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 7 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_7_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 7 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_7_ok : checkLimbsB 32 4294967296 1009 1649 7 0 (spComb 0 case3MRow_7 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_8 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 8 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_8_bind : case3MRow_8 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 8 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_8_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 8 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_8_ok : checkLimbsB 32 4294967296 1009 1649 8 0 (spComb 0 case3MRow_8 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_9 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 9 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_9_bind : case3MRow_9 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 9 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_9_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 9 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_9_ok : checkLimbsB 32 4294967296 1009 1649 9 0 (spComb 0 case3MRow_9 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_10 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 10 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_10_bind : case3MRow_10 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 10 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_10_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 10 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_10_ok : checkLimbsB 32 4294967296 1009 1649 10 0 (spComb 0 case3MRow_10 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_11 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 11 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_11_bind : case3MRow_11 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 11 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_11_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 11 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_11_ok : checkLimbsB 32 4294967296 1009 1649 11 0 (spComb 0 case3MRow_11 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_12 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 12 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_12_bind : case3MRow_12 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 12 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_12_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 12 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_12_ok : checkLimbsB 32 4294967296 1009 1649 12 0 (spComb 0 case3MRow_12 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_13 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 13 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_13_bind : case3MRow_13 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 13 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_13_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 13 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_13_ok : checkLimbsB 32 4294967296 1009 1649 13 0 (spComb 0 case3MRow_13 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_14 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 14 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_14_bind : case3MRow_14 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 14 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_14_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 14 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_14_ok : checkLimbsB 32 4294967296 1009 1649 14 0 (spComb 0 case3MRow_14 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_15 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 15 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_15_bind : case3MRow_15 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 15 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_15_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 15 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_15_ok : checkLimbsB 32 4294967296 1009 1649 15 0 (spComb 0 case3MRow_15 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_16 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 16 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_16_bind : case3MRow_16 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 16 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_16_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 16 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_16_ok : checkLimbsB 32 4294967296 1009 1649 16 0 (spComb 0 case3MRow_16 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_17 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 17 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_17_bind : case3MRow_17 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 17 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_17_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 17 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_17_ok : checkLimbsB 32 4294967296 1009 1649 17 0 (spComb 0 case3MRow_17 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_18 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 18 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_18_bind : case3MRow_18 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 18 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_18_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 18 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_18_ok : checkLimbsB 32 4294967296 1009 1649 18 0 (spComb 0 case3MRow_18 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_19 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 19 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_19_bind : case3MRow_19 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 19 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_19_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 19 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_19_ok : checkLimbsB 32 4294967296 1009 1649 19 0 (spComb 0 case3MRow_19 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_20 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 20 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_20_bind : case3MRow_20 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 20 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_20_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 20 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_20_ok : checkLimbsB 32 4294967296 1009 1649 20 0 (spComb 0 case3MRow_20 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_21 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 21 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_21_bind : case3MRow_21 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 21 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_21_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 21 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_21_ok : checkLimbsB 32 4294967296 1009 1649 21 0 (spComb 0 case3MRow_21 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_22 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 22 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_22_bind : case3MRow_22 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 22 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_22_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 22 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_22_ok : checkLimbsB 32 4294967296 1009 1649 22 0 (spComb 0 case3MRow_22 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_23 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 23 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_23_bind : case3MRow_23 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 23 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_23_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 23 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_23_ok : checkLimbsB 32 4294967296 1009 1649 23 0 (spComb 0 case3MRow_23 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_24 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 24 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_24_bind : case3MRow_24 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 24 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_24_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 24 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_24_ok : checkLimbsB 32 4294967296 1009 1649 24 0 (spComb 0 case3MRow_24 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_25 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 25 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_25_bind : case3MRow_25 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 25 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_25_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 25 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_25_ok : checkLimbsB 32 4294967296 1009 1649 25 0 (spComb 0 case3MRow_25 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_26 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 26 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_26_bind : case3MRow_26 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 26 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_26_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 26 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_26_ok : checkLimbsB 32 4294967296 1009 1649 26 0 (spComb 0 case3MRow_26 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_27 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 27 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_27_bind : case3MRow_27 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 27 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_27_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 27 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_27_ok : checkLimbsB 32 4294967296 1009 1649 27 0 (spComb 0 case3MRow_27 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_28 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 28 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_28_bind : case3MRow_28 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 28 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_28_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 28 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_28_ok : checkLimbsB 32 4294967296 1009 1649 28 0 (spComb 0 case3MRow_28 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_29 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 29 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_29_bind : case3MRow_29 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 29 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_29_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 29 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_29_ok : checkLimbsB 32 4294967296 1009 1649 29 0 (spComb 0 case3MRow_29 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_30 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 30 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_30_bind : case3MRow_30 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 30 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_30_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 30 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_30_ok : checkLimbsB 32 4294967296 1009 1649 30 0 (spComb 0 case3MRow_30 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_31 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 31 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_31_bind : case3MRow_31 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 31 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_31_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 31 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_31_ok : checkLimbsB 32 4294967296 1009 1649 31 0 (spComb 0 case3MRow_31 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_32 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 32 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_32_bind : case3MRow_32 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 32 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_32_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 32 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_32_ok : checkLimbsB 32 4294967296 1009 1649 32 0 (spComb 0 case3MRow_32 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_33 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 33 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_33_bind : case3MRow_33 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 33 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_33_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 33 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_33_ok : checkLimbsB 32 4294967296 1009 1649 33 0 (spComb 0 case3MRow_33 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_34 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 34 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_34_bind : case3MRow_34 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 34 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_34_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 34 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_34_ok : checkLimbsB 32 4294967296 1009 1649 34 0 (spComb 0 case3MRow_34 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_35 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 35 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_35_bind : case3MRow_35 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 35 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_35_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 35 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_35_ok : checkLimbsB 32 4294967296 1009 1649 35 0 (spComb 0 case3MRow_35 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_36 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 36 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_36_bind : case3MRow_36 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 36 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_36_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 36 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_36_ok : checkLimbsB 32 4294967296 1009 1649 36 0 (spComb 0 case3MRow_36 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_37 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 37 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_37_bind : case3MRow_37 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 37 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_37_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 37 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_37_ok : checkLimbsB 32 4294967296 1009 1649 37 0 (spComb 0 case3MRow_37 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_38 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 38 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_38_bind : case3MRow_38 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 38 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_38_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 38 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_38_ok : checkLimbsB 32 4294967296 1009 1649 38 0 (spComb 0 case3MRow_38 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_39 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 39 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_39_bind : case3MRow_39 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 39 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_39_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 39 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_39_ok : checkLimbsB 32 4294967296 1009 1649 39 0 (spComb 0 case3MRow_39 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_40 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 40 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_40_bind : case3MRow_40 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 40 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_40_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 40 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_40_ok : checkLimbsB 32 4294967296 1009 1649 40 0 (spComb 0 case3MRow_40 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_41 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 41 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_41_bind : case3MRow_41 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 41 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_41_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 41 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_41_ok : checkLimbsB 32 4294967296 1009 1649 41 0 (spComb 0 case3MRow_41 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_42 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 42 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_42_bind : case3MRow_42 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 42 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_42_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 42 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_42_ok : checkLimbsB 32 4294967296 1009 1649 42 0 (spComb 0 case3MRow_42 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_43 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 43 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_43_bind : case3MRow_43 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 43 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_43_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 43 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_43_ok : checkLimbsB 32 4294967296 1009 1649 43 0 (spComb 0 case3MRow_43 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_44 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 44 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_44_bind : case3MRow_44 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 44 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_44_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 44 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_44_ok : checkLimbsB 32 4294967296 1009 1649 44 0 (spComb 0 case3MRow_44 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_0 : List (List ℕ) := [
  case3MRow_0, case3MRow_1, case3MRow_2, case3MRow_3, case3MRow_4, case3MRow_5, case3MRow_6, case3MRow_7,
  case3MRow_8, case3MRow_9, case3MRow_10, case3MRow_11, case3MRow_12, case3MRow_13, case3MRow_14, case3MRow_15,
  case3MRow_16, case3MRow_17, case3MRow_18, case3MRow_19, case3MRow_20, case3MRow_21, case3MRow_22, case3MRow_23,
  case3MRow_24, case3MRow_25, case3MRow_26, case3MRow_27, case3MRow_28, case3MRow_29, case3MRow_30, case3MRow_31,
  case3MRow_32, case3MRow_33, case3MRow_34, case3MRow_35, case3MRow_36, case3MRow_37, case3MRow_38, case3MRow_39,
  case3MRow_40, case3MRow_41, case3MRow_42, case3MRow_43, case3MRow_44
]
theorem case3MRows_0_len : case3MRows_0.length = 45 := by simp only [case3MRows_0, List.length_cons, List.length_nil]

theorem case3NBound_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 45) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 22
    (Packed53.rangeSplit 11
      (Packed53.rangeSplit 5
        (Packed53.rangeSplit 2
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case3NBound_0_ok)
            (Packed53.rangeOne case3NBound_1_ok))
          (Packed53.rangeSplit 3
            (Packed53.rangeOne case3NBound_2_ok)
            (Packed53.rangeSplit 4
              (Packed53.rangeOne case3NBound_3_ok)
              (Packed53.rangeOne case3NBound_4_ok))))
        (Packed53.rangeSplit 8
          (Packed53.rangeSplit 6
            (Packed53.rangeOne case3NBound_5_ok)
            (Packed53.rangeSplit 7
              (Packed53.rangeOne case3NBound_6_ok)
              (Packed53.rangeOne case3NBound_7_ok)))
          (Packed53.rangeSplit 9
            (Packed53.rangeOne case3NBound_8_ok)
            (Packed53.rangeSplit 10
              (Packed53.rangeOne case3NBound_9_ok)
              (Packed53.rangeOne case3NBound_10_ok)))))
      (Packed53.rangeSplit 16
        (Packed53.rangeSplit 13
          (Packed53.rangeSplit 12
            (Packed53.rangeOne case3NBound_11_ok)
            (Packed53.rangeOne case3NBound_12_ok))
          (Packed53.rangeSplit 14
            (Packed53.rangeOne case3NBound_13_ok)
            (Packed53.rangeSplit 15
              (Packed53.rangeOne case3NBound_14_ok)
              (Packed53.rangeOne case3NBound_15_ok))))
        (Packed53.rangeSplit 19
          (Packed53.rangeSplit 17
            (Packed53.rangeOne case3NBound_16_ok)
            (Packed53.rangeSplit 18
              (Packed53.rangeOne case3NBound_17_ok)
              (Packed53.rangeOne case3NBound_18_ok)))
          (Packed53.rangeSplit 20
            (Packed53.rangeOne case3NBound_19_ok)
            (Packed53.rangeSplit 21
              (Packed53.rangeOne case3NBound_20_ok)
              (Packed53.rangeOne case3NBound_21_ok))))))
    (Packed53.rangeSplit 33
      (Packed53.rangeSplit 27
        (Packed53.rangeSplit 24
          (Packed53.rangeSplit 23
            (Packed53.rangeOne case3NBound_22_ok)
            (Packed53.rangeOne case3NBound_23_ok))
          (Packed53.rangeSplit 25
            (Packed53.rangeOne case3NBound_24_ok)
            (Packed53.rangeSplit 26
              (Packed53.rangeOne case3NBound_25_ok)
              (Packed53.rangeOne case3NBound_26_ok))))
        (Packed53.rangeSplit 30
          (Packed53.rangeSplit 28
            (Packed53.rangeOne case3NBound_27_ok)
            (Packed53.rangeSplit 29
              (Packed53.rangeOne case3NBound_28_ok)
              (Packed53.rangeOne case3NBound_29_ok)))
          (Packed53.rangeSplit 31
            (Packed53.rangeOne case3NBound_30_ok)
            (Packed53.rangeSplit 32
              (Packed53.rangeOne case3NBound_31_ok)
              (Packed53.rangeOne case3NBound_32_ok)))))
      (Packed53.rangeSplit 39
        (Packed53.rangeSplit 36
          (Packed53.rangeSplit 34
            (Packed53.rangeOne case3NBound_33_ok)
            (Packed53.rangeSplit 35
              (Packed53.rangeOne case3NBound_34_ok)
              (Packed53.rangeOne case3NBound_35_ok)))
          (Packed53.rangeSplit 37
            (Packed53.rangeOne case3NBound_36_ok)
            (Packed53.rangeSplit 38
              (Packed53.rangeOne case3NBound_37_ok)
              (Packed53.rangeOne case3NBound_38_ok))))
        (Packed53.rangeSplit 42
          (Packed53.rangeSplit 40
            (Packed53.rangeOne case3NBound_39_ok)
            (Packed53.rangeSplit 41
              (Packed53.rangeOne case3NBound_40_ok)
              (Packed53.rangeOne case3NBound_41_ok)))
          (Packed53.rangeSplit 43
            (Packed53.rangeOne case3NBound_42_ok)
            (Packed53.rangeSplit 44
              (Packed53.rangeOne case3NBound_43_ok)
              (Packed53.rangeOne case3NBound_44_ok)))))))

theorem case3MRow_bind_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 45) :
    case3MRows_0.getD (i - 0) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 22
    (Packed53.rangeSplit 11
      (Packed53.rangeSplit 5
        (Packed53.rangeSplit 2
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case3MRow_0_bind)
            (Packed53.rangeOne case3MRow_1_bind))
          (Packed53.rangeSplit 3
            (Packed53.rangeOne case3MRow_2_bind)
            (Packed53.rangeSplit 4
              (Packed53.rangeOne case3MRow_3_bind)
              (Packed53.rangeOne case3MRow_4_bind))))
        (Packed53.rangeSplit 8
          (Packed53.rangeSplit 6
            (Packed53.rangeOne case3MRow_5_bind)
            (Packed53.rangeSplit 7
              (Packed53.rangeOne case3MRow_6_bind)
              (Packed53.rangeOne case3MRow_7_bind)))
          (Packed53.rangeSplit 9
            (Packed53.rangeOne case3MRow_8_bind)
            (Packed53.rangeSplit 10
              (Packed53.rangeOne case3MRow_9_bind)
              (Packed53.rangeOne case3MRow_10_bind)))))
      (Packed53.rangeSplit 16
        (Packed53.rangeSplit 13
          (Packed53.rangeSplit 12
            (Packed53.rangeOne case3MRow_11_bind)
            (Packed53.rangeOne case3MRow_12_bind))
          (Packed53.rangeSplit 14
            (Packed53.rangeOne case3MRow_13_bind)
            (Packed53.rangeSplit 15
              (Packed53.rangeOne case3MRow_14_bind)
              (Packed53.rangeOne case3MRow_15_bind))))
        (Packed53.rangeSplit 19
          (Packed53.rangeSplit 17
            (Packed53.rangeOne case3MRow_16_bind)
            (Packed53.rangeSplit 18
              (Packed53.rangeOne case3MRow_17_bind)
              (Packed53.rangeOne case3MRow_18_bind)))
          (Packed53.rangeSplit 20
            (Packed53.rangeOne case3MRow_19_bind)
            (Packed53.rangeSplit 21
              (Packed53.rangeOne case3MRow_20_bind)
              (Packed53.rangeOne case3MRow_21_bind))))))
    (Packed53.rangeSplit 33
      (Packed53.rangeSplit 27
        (Packed53.rangeSplit 24
          (Packed53.rangeSplit 23
            (Packed53.rangeOne case3MRow_22_bind)
            (Packed53.rangeOne case3MRow_23_bind))
          (Packed53.rangeSplit 25
            (Packed53.rangeOne case3MRow_24_bind)
            (Packed53.rangeSplit 26
              (Packed53.rangeOne case3MRow_25_bind)
              (Packed53.rangeOne case3MRow_26_bind))))
        (Packed53.rangeSplit 30
          (Packed53.rangeSplit 28
            (Packed53.rangeOne case3MRow_27_bind)
            (Packed53.rangeSplit 29
              (Packed53.rangeOne case3MRow_28_bind)
              (Packed53.rangeOne case3MRow_29_bind)))
          (Packed53.rangeSplit 31
            (Packed53.rangeOne case3MRow_30_bind)
            (Packed53.rangeSplit 32
              (Packed53.rangeOne case3MRow_31_bind)
              (Packed53.rangeOne case3MRow_32_bind)))))
      (Packed53.rangeSplit 39
        (Packed53.rangeSplit 36
          (Packed53.rangeSplit 34
            (Packed53.rangeOne case3MRow_33_bind)
            (Packed53.rangeSplit 35
              (Packed53.rangeOne case3MRow_34_bind)
              (Packed53.rangeOne case3MRow_35_bind)))
          (Packed53.rangeSplit 37
            (Packed53.rangeOne case3MRow_36_bind)
            (Packed53.rangeSplit 38
              (Packed53.rangeOne case3MRow_37_bind)
              (Packed53.rangeOne case3MRow_38_bind))))
        (Packed53.rangeSplit 42
          (Packed53.rangeSplit 40
            (Packed53.rangeOne case3MRow_39_bind)
            (Packed53.rangeSplit 41
              (Packed53.rangeOne case3MRow_40_bind)
              (Packed53.rangeOne case3MRow_41_bind)))
          (Packed53.rangeSplit 43
            (Packed53.rangeOne case3MRow_42_bind)
            (Packed53.rangeSplit 44
              (Packed53.rangeOne case3MRow_43_bind)
              (Packed53.rangeOne case3MRow_44_bind)))))))

theorem case3Row_ok_c0 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 45) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_0.getD (i - 0) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 22
    (Packed53.rangeSplit 11
      (Packed53.rangeSplit 5
        (Packed53.rangeSplit 2
          (Packed53.rangeSplit 1
            (Packed53.rangeOne case3Row_0_ok)
            (Packed53.rangeOne case3Row_1_ok))
          (Packed53.rangeSplit 3
            (Packed53.rangeOne case3Row_2_ok)
            (Packed53.rangeSplit 4
              (Packed53.rangeOne case3Row_3_ok)
              (Packed53.rangeOne case3Row_4_ok))))
        (Packed53.rangeSplit 8
          (Packed53.rangeSplit 6
            (Packed53.rangeOne case3Row_5_ok)
            (Packed53.rangeSplit 7
              (Packed53.rangeOne case3Row_6_ok)
              (Packed53.rangeOne case3Row_7_ok)))
          (Packed53.rangeSplit 9
            (Packed53.rangeOne case3Row_8_ok)
            (Packed53.rangeSplit 10
              (Packed53.rangeOne case3Row_9_ok)
              (Packed53.rangeOne case3Row_10_ok)))))
      (Packed53.rangeSplit 16
        (Packed53.rangeSplit 13
          (Packed53.rangeSplit 12
            (Packed53.rangeOne case3Row_11_ok)
            (Packed53.rangeOne case3Row_12_ok))
          (Packed53.rangeSplit 14
            (Packed53.rangeOne case3Row_13_ok)
            (Packed53.rangeSplit 15
              (Packed53.rangeOne case3Row_14_ok)
              (Packed53.rangeOne case3Row_15_ok))))
        (Packed53.rangeSplit 19
          (Packed53.rangeSplit 17
            (Packed53.rangeOne case3Row_16_ok)
            (Packed53.rangeSplit 18
              (Packed53.rangeOne case3Row_17_ok)
              (Packed53.rangeOne case3Row_18_ok)))
          (Packed53.rangeSplit 20
            (Packed53.rangeOne case3Row_19_ok)
            (Packed53.rangeSplit 21
              (Packed53.rangeOne case3Row_20_ok)
              (Packed53.rangeOne case3Row_21_ok))))))
    (Packed53.rangeSplit 33
      (Packed53.rangeSplit 27
        (Packed53.rangeSplit 24
          (Packed53.rangeSplit 23
            (Packed53.rangeOne case3Row_22_ok)
            (Packed53.rangeOne case3Row_23_ok))
          (Packed53.rangeSplit 25
            (Packed53.rangeOne case3Row_24_ok)
            (Packed53.rangeSplit 26
              (Packed53.rangeOne case3Row_25_ok)
              (Packed53.rangeOne case3Row_26_ok))))
        (Packed53.rangeSplit 30
          (Packed53.rangeSplit 28
            (Packed53.rangeOne case3Row_27_ok)
            (Packed53.rangeSplit 29
              (Packed53.rangeOne case3Row_28_ok)
              (Packed53.rangeOne case3Row_29_ok)))
          (Packed53.rangeSplit 31
            (Packed53.rangeOne case3Row_30_ok)
            (Packed53.rangeSplit 32
              (Packed53.rangeOne case3Row_31_ok)
              (Packed53.rangeOne case3Row_32_ok)))))
      (Packed53.rangeSplit 39
        (Packed53.rangeSplit 36
          (Packed53.rangeSplit 34
            (Packed53.rangeOne case3Row_33_ok)
            (Packed53.rangeSplit 35
              (Packed53.rangeOne case3Row_34_ok)
              (Packed53.rangeOne case3Row_35_ok)))
          (Packed53.rangeSplit 37
            (Packed53.rangeOne case3Row_36_ok)
            (Packed53.rangeSplit 38
              (Packed53.rangeOne case3Row_37_ok)
              (Packed53.rangeOne case3Row_38_ok))))
        (Packed53.rangeSplit 42
          (Packed53.rangeSplit 40
            (Packed53.rangeOne case3Row_39_ok)
            (Packed53.rangeSplit 41
              (Packed53.rangeOne case3Row_40_ok)
              (Packed53.rangeOne case3Row_41_ok)))
          (Packed53.rangeSplit 43
            (Packed53.rangeOne case3Row_42_ok)
            (Packed53.rangeSplit 44
              (Packed53.rangeOne case3Row_43_ok)
              (Packed53.rangeOne case3Row_44_ok)))))))

end Conjectures.Erdos.P931
