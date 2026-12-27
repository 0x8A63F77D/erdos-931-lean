module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_1025 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1025 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1025_bind : case3MRow_1025 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1025 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1025_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1025 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1025_ok : checkLimbsB 32 4294967296 1009 1649 1025 0 (spComb 0 case3MRow_1025 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1026 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1026 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1026_bind : case3MRow_1026 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1026 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1026_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1026 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1026_ok : checkLimbsB 32 4294967296 1009 1649 1026 0 (spComb 0 case3MRow_1026 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1027 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1027 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1027_bind : case3MRow_1027 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1027 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1027_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1027 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1027_ok : checkLimbsB 32 4294967296 1009 1649 1027 0 (spComb 0 case3MRow_1027 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1028 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1028 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1028_bind : case3MRow_1028 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1028 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1028_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1028 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1028_ok : checkLimbsB 32 4294967296 1009 1649 1028 0 (spComb 0 case3MRow_1028 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1029 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1029 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1029_bind : case3MRow_1029 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1029 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1029_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1029 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1029_ok : checkLimbsB 32 4294967296 1009 1649 1029 0 (spComb 0 case3MRow_1029 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1030 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1030 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1030_bind : case3MRow_1030 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1030 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1030_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1030 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1030_ok : checkLimbsB 32 4294967296 1009 1649 1030 0 (spComb 0 case3MRow_1030 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1031 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1031 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1031_bind : case3MRow_1031 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1031 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1031_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1031 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1031_ok : checkLimbsB 32 4294967296 1009 1649 1031 0 (spComb 0 case3MRow_1031 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1032 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1032 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1032_bind : case3MRow_1032 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1032 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1032_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1032 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1032_ok : checkLimbsB 32 4294967296 1009 1649 1032 0 (spComb 0 case3MRow_1032 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1033 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1033 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1033_bind : case3MRow_1033 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1033 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1033_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1033 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1033_ok : checkLimbsB 32 4294967296 1009 1649 1033 0 (spComb 0 case3MRow_1033 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1034 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1034 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1034_bind : case3MRow_1034 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1034 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1034_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1034 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1034_ok : checkLimbsB 32 4294967296 1009 1649 1034 0 (spComb 0 case3MRow_1034 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1035 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1035 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1035_bind : case3MRow_1035 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1035 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1035_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1035 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1035_ok : checkLimbsB 32 4294967296 1009 1649 1035 0 (spComb 0 case3MRow_1035 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1036 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1036 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1036_bind : case3MRow_1036 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1036 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1036_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1036 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1036_ok : checkLimbsB 32 4294967296 1009 1649 1036 0 (spComb 0 case3MRow_1036 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1037 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1037 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1037_bind : case3MRow_1037 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1037 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1037_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1037 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1037_ok : checkLimbsB 32 4294967296 1009 1649 1037 0 (spComb 0 case3MRow_1037 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1038 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1038 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1038_bind : case3MRow_1038 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1038 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1038_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1038 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1038_ok : checkLimbsB 32 4294967296 1009 1649 1038 0 (spComb 0 case3MRow_1038 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1039 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1039 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1039_bind : case3MRow_1039 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1039 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1039_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1039 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1039_ok : checkLimbsB 32 4294967296 1009 1649 1039 0 (spComb 0 case3MRow_1039 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1040 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1040 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1040_bind : case3MRow_1040 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1040 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1040_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1040 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1040_ok : checkLimbsB 32 4294967296 1009 1649 1040 0 (spComb 0 case3MRow_1040 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1041 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1041 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1041_bind : case3MRow_1041 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1041 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1041_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1041 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1041_ok : checkLimbsB 32 4294967296 1009 1649 1041 0 (spComb 0 case3MRow_1041 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1042 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1042 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1042_bind : case3MRow_1042 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1042 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1042_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1042 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1042_ok : checkLimbsB 32 4294967296 1009 1649 1042 0 (spComb 0 case3MRow_1042 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1043 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1043 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1043_bind : case3MRow_1043 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1043 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1043_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1043 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1043_ok : checkLimbsB 32 4294967296 1009 1649 1043 0 (spComb 0 case3MRow_1043 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1044 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1044 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1044_bind : case3MRow_1044 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1044 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1044_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1044 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1044_ok : checkLimbsB 32 4294967296 1009 1649 1044 0 (spComb 0 case3MRow_1044 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1045 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1045 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1045_bind : case3MRow_1045 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1045 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1045_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1045 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1045_ok : checkLimbsB 32 4294967296 1009 1649 1045 0 (spComb 0 case3MRow_1045 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1046 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1046 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1046_bind : case3MRow_1046 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1046 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1046_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1046 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1046_ok : checkLimbsB 32 4294967296 1009 1649 1046 0 (spComb 0 case3MRow_1046 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1047 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1047 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1047_bind : case3MRow_1047 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1047 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1047_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1047 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1047_ok : checkLimbsB 32 4294967296 1009 1649 1047 0 (spComb 0 case3MRow_1047 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1048 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1048 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1048_bind : case3MRow_1048 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1048 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1048_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1048 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1048_ok : checkLimbsB 32 4294967296 1009 1649 1048 0 (spComb 0 case3MRow_1048 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1049 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1049 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1049_bind : case3MRow_1049 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1049 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1049_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1049 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1049_ok : checkLimbsB 32 4294967296 1009 1649 1049 0 (spComb 0 case3MRow_1049 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1050 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1050 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1050_bind : case3MRow_1050 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1050 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1050_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1050 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1050_ok : checkLimbsB 32 4294967296 1009 1649 1050 0 (spComb 0 case3MRow_1050 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_30 : List (List ℕ) := [
  case3MRow_1025, case3MRow_1026, case3MRow_1027, case3MRow_1028, case3MRow_1029, case3MRow_1030, case3MRow_1031, case3MRow_1032,
  case3MRow_1033, case3MRow_1034, case3MRow_1035, case3MRow_1036, case3MRow_1037, case3MRow_1038, case3MRow_1039, case3MRow_1040,
  case3MRow_1041, case3MRow_1042, case3MRow_1043, case3MRow_1044, case3MRow_1045, case3MRow_1046, case3MRow_1047, case3MRow_1048,
  case3MRow_1049, case3MRow_1050
]
theorem case3MRows_30_len : case3MRows_30.length = 26 := by simp only [case3MRows_30, List.length_cons, List.length_nil]

theorem case3NBound_c30 (i : ℕ) (h1 : 1025 ≤ i) (h2 : i < 1051) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1038
    (Packed53.rangeSplit 1031
      (Packed53.rangeSplit 1028
        (Packed53.rangeSplit 1026
          (Packed53.rangeOne case3NBound_1025_ok)
          (Packed53.rangeSplit 1027
            (Packed53.rangeOne case3NBound_1026_ok)
            (Packed53.rangeOne case3NBound_1027_ok)))
        (Packed53.rangeSplit 1029
          (Packed53.rangeOne case3NBound_1028_ok)
          (Packed53.rangeSplit 1030
            (Packed53.rangeOne case3NBound_1029_ok)
            (Packed53.rangeOne case3NBound_1030_ok))))
      (Packed53.rangeSplit 1034
        (Packed53.rangeSplit 1032
          (Packed53.rangeOne case3NBound_1031_ok)
          (Packed53.rangeSplit 1033
            (Packed53.rangeOne case3NBound_1032_ok)
            (Packed53.rangeOne case3NBound_1033_ok)))
        (Packed53.rangeSplit 1036
          (Packed53.rangeSplit 1035
            (Packed53.rangeOne case3NBound_1034_ok)
            (Packed53.rangeOne case3NBound_1035_ok))
          (Packed53.rangeSplit 1037
            (Packed53.rangeOne case3NBound_1036_ok)
            (Packed53.rangeOne case3NBound_1037_ok)))))
    (Packed53.rangeSplit 1044
      (Packed53.rangeSplit 1041
        (Packed53.rangeSplit 1039
          (Packed53.rangeOne case3NBound_1038_ok)
          (Packed53.rangeSplit 1040
            (Packed53.rangeOne case3NBound_1039_ok)
            (Packed53.rangeOne case3NBound_1040_ok)))
        (Packed53.rangeSplit 1042
          (Packed53.rangeOne case3NBound_1041_ok)
          (Packed53.rangeSplit 1043
            (Packed53.rangeOne case3NBound_1042_ok)
            (Packed53.rangeOne case3NBound_1043_ok))))
      (Packed53.rangeSplit 1047
        (Packed53.rangeSplit 1045
          (Packed53.rangeOne case3NBound_1044_ok)
          (Packed53.rangeSplit 1046
            (Packed53.rangeOne case3NBound_1045_ok)
            (Packed53.rangeOne case3NBound_1046_ok)))
        (Packed53.rangeSplit 1049
          (Packed53.rangeSplit 1048
            (Packed53.rangeOne case3NBound_1047_ok)
            (Packed53.rangeOne case3NBound_1048_ok))
          (Packed53.rangeSplit 1050
            (Packed53.rangeOne case3NBound_1049_ok)
            (Packed53.rangeOne case3NBound_1050_ok))))))

theorem case3MRow_bind_c30 (i : ℕ) (h1 : 1025 ≤ i) (h2 : i < 1051) :
    case3MRows_30.getD (i - 1025) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1038
    (Packed53.rangeSplit 1031
      (Packed53.rangeSplit 1028
        (Packed53.rangeSplit 1026
          (Packed53.rangeOne case3MRow_1025_bind)
          (Packed53.rangeSplit 1027
            (Packed53.rangeOne case3MRow_1026_bind)
            (Packed53.rangeOne case3MRow_1027_bind)))
        (Packed53.rangeSplit 1029
          (Packed53.rangeOne case3MRow_1028_bind)
          (Packed53.rangeSplit 1030
            (Packed53.rangeOne case3MRow_1029_bind)
            (Packed53.rangeOne case3MRow_1030_bind))))
      (Packed53.rangeSplit 1034
        (Packed53.rangeSplit 1032
          (Packed53.rangeOne case3MRow_1031_bind)
          (Packed53.rangeSplit 1033
            (Packed53.rangeOne case3MRow_1032_bind)
            (Packed53.rangeOne case3MRow_1033_bind)))
        (Packed53.rangeSplit 1036
          (Packed53.rangeSplit 1035
            (Packed53.rangeOne case3MRow_1034_bind)
            (Packed53.rangeOne case3MRow_1035_bind))
          (Packed53.rangeSplit 1037
            (Packed53.rangeOne case3MRow_1036_bind)
            (Packed53.rangeOne case3MRow_1037_bind)))))
    (Packed53.rangeSplit 1044
      (Packed53.rangeSplit 1041
        (Packed53.rangeSplit 1039
          (Packed53.rangeOne case3MRow_1038_bind)
          (Packed53.rangeSplit 1040
            (Packed53.rangeOne case3MRow_1039_bind)
            (Packed53.rangeOne case3MRow_1040_bind)))
        (Packed53.rangeSplit 1042
          (Packed53.rangeOne case3MRow_1041_bind)
          (Packed53.rangeSplit 1043
            (Packed53.rangeOne case3MRow_1042_bind)
            (Packed53.rangeOne case3MRow_1043_bind))))
      (Packed53.rangeSplit 1047
        (Packed53.rangeSplit 1045
          (Packed53.rangeOne case3MRow_1044_bind)
          (Packed53.rangeSplit 1046
            (Packed53.rangeOne case3MRow_1045_bind)
            (Packed53.rangeOne case3MRow_1046_bind)))
        (Packed53.rangeSplit 1049
          (Packed53.rangeSplit 1048
            (Packed53.rangeOne case3MRow_1047_bind)
            (Packed53.rangeOne case3MRow_1048_bind))
          (Packed53.rangeSplit 1050
            (Packed53.rangeOne case3MRow_1049_bind)
            (Packed53.rangeOne case3MRow_1050_bind))))))

theorem case3Row_ok_c30 (i : ℕ) (h1 : 1025 ≤ i) (h2 : i < 1051) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_30.getD (i - 1025) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1038
    (Packed53.rangeSplit 1031
      (Packed53.rangeSplit 1028
        (Packed53.rangeSplit 1026
          (Packed53.rangeOne case3Row_1025_ok)
          (Packed53.rangeSplit 1027
            (Packed53.rangeOne case3Row_1026_ok)
            (Packed53.rangeOne case3Row_1027_ok)))
        (Packed53.rangeSplit 1029
          (Packed53.rangeOne case3Row_1028_ok)
          (Packed53.rangeSplit 1030
            (Packed53.rangeOne case3Row_1029_ok)
            (Packed53.rangeOne case3Row_1030_ok))))
      (Packed53.rangeSplit 1034
        (Packed53.rangeSplit 1032
          (Packed53.rangeOne case3Row_1031_ok)
          (Packed53.rangeSplit 1033
            (Packed53.rangeOne case3Row_1032_ok)
            (Packed53.rangeOne case3Row_1033_ok)))
        (Packed53.rangeSplit 1036
          (Packed53.rangeSplit 1035
            (Packed53.rangeOne case3Row_1034_ok)
            (Packed53.rangeOne case3Row_1035_ok))
          (Packed53.rangeSplit 1037
            (Packed53.rangeOne case3Row_1036_ok)
            (Packed53.rangeOne case3Row_1037_ok)))))
    (Packed53.rangeSplit 1044
      (Packed53.rangeSplit 1041
        (Packed53.rangeSplit 1039
          (Packed53.rangeOne case3Row_1038_ok)
          (Packed53.rangeSplit 1040
            (Packed53.rangeOne case3Row_1039_ok)
            (Packed53.rangeOne case3Row_1040_ok)))
        (Packed53.rangeSplit 1042
          (Packed53.rangeOne case3Row_1041_ok)
          (Packed53.rangeSplit 1043
            (Packed53.rangeOne case3Row_1042_ok)
            (Packed53.rangeOne case3Row_1043_ok))))
      (Packed53.rangeSplit 1047
        (Packed53.rangeSplit 1045
          (Packed53.rangeOne case3Row_1044_ok)
          (Packed53.rangeSplit 1046
            (Packed53.rangeOne case3Row_1045_ok)
            (Packed53.rangeOne case3Row_1046_ok)))
        (Packed53.rangeSplit 1049
          (Packed53.rangeSplit 1048
            (Packed53.rangeOne case3Row_1047_ok)
            (Packed53.rangeOne case3Row_1048_ok))
          (Packed53.rangeSplit 1050
            (Packed53.rangeOne case3Row_1049_ok)
            (Packed53.rangeOne case3Row_1050_ok))))))

end Conjectures.Erdos.P931
