module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_1059 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1059 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1059_bind : case4MRow_1059 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1059 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1059_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1059 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1059_ok : checkLimbsB 32 4294967296 1009 1664 1059 0 (spComb 0 case4MRow_1059 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1060 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1060 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1060_bind : case4MRow_1060 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1060 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1060_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1060 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1060_ok : checkLimbsB 32 4294967296 1009 1664 1060 0 (spComb 0 case4MRow_1060 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1061 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1061 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1061_bind : case4MRow_1061 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1061 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1061_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1061 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1061_ok : checkLimbsB 32 4294967296 1009 1664 1061 0 (spComb 0 case4MRow_1061 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1062 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1062 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1062_bind : case4MRow_1062 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1062 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1062_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1062 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1062_ok : checkLimbsB 32 4294967296 1009 1664 1062 0 (spComb 0 case4MRow_1062 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1063 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1063 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1063_bind : case4MRow_1063 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1063 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1063_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1063 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1063_ok : checkLimbsB 32 4294967296 1009 1664 1063 0 (spComb 0 case4MRow_1063 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1064 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1064 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1064_bind : case4MRow_1064 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1064 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1064_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1064 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1064_ok : checkLimbsB 32 4294967296 1009 1664 1064 0 (spComb 0 case4MRow_1064 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1065 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1065 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1065_bind : case4MRow_1065 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1065 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1065_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1065 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1065_ok : checkLimbsB 32 4294967296 1009 1664 1065 0 (spComb 0 case4MRow_1065 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1066 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1066 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1066_bind : case4MRow_1066 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1066 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1066_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1066 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1066_ok : checkLimbsB 32 4294967296 1009 1664 1066 0 (spComb 0 case4MRow_1066 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1067 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1067 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1067_bind : case4MRow_1067 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1067 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1067_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1067 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1067_ok : checkLimbsB 32 4294967296 1009 1664 1067 0 (spComb 0 case4MRow_1067 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1068 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1068 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1068_bind : case4MRow_1068 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1068 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1068_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1068 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1068_ok : checkLimbsB 32 4294967296 1009 1664 1068 0 (spComb 0 case4MRow_1068 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1069 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1069 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1069_bind : case4MRow_1069 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1069 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1069_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1069 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1069_ok : checkLimbsB 32 4294967296 1009 1664 1069 0 (spComb 0 case4MRow_1069 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1070 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1070 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1070_bind : case4MRow_1070 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1070 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1070_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1070 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1070_ok : checkLimbsB 32 4294967296 1009 1664 1070 0 (spComb 0 case4MRow_1070 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1071 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1071 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1071_bind : case4MRow_1071 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1071 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1071_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1071 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1071_ok : checkLimbsB 32 4294967296 1009 1664 1071 0 (spComb 0 case4MRow_1071 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1072 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1072 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1072_bind : case4MRow_1072 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1072 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1072_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1072 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1072_ok : checkLimbsB 32 4294967296 1009 1664 1072 0 (spComb 0 case4MRow_1072 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1073 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1073 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1073_bind : case4MRow_1073 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1073 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1073_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1073 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1073_ok : checkLimbsB 32 4294967296 1009 1664 1073 0 (spComb 0 case4MRow_1073 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1074 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1074 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1074_bind : case4MRow_1074 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1074 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1074_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1074 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1074_ok : checkLimbsB 32 4294967296 1009 1664 1074 0 (spComb 0 case4MRow_1074 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1075 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1075 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1075_bind : case4MRow_1075 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1075 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1075_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1075 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1075_ok : checkLimbsB 32 4294967296 1009 1664 1075 0 (spComb 0 case4MRow_1075 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1076 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1076 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1076_bind : case4MRow_1076 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1076 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1076_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1076 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1076_ok : checkLimbsB 32 4294967296 1009 1664 1076 0 (spComb 0 case4MRow_1076 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1077 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1077 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1077_bind : case4MRow_1077 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1077 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1077_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1077 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1077_ok : checkLimbsB 32 4294967296 1009 1664 1077 0 (spComb 0 case4MRow_1077 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1078 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1078 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1078_bind : case4MRow_1078 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1078 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1078_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1078 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1078_ok : checkLimbsB 32 4294967296 1009 1664 1078 0 (spComb 0 case4MRow_1078 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1079 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1079 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1079_bind : case4MRow_1079 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1079 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1079_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1079 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1079_ok : checkLimbsB 32 4294967296 1009 1664 1079 0 (spComb 0 case4MRow_1079 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1080 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1080 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1080_bind : case4MRow_1080 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1080 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1080_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1080 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1080_ok : checkLimbsB 32 4294967296 1009 1664 1080 0 (spComb 0 case4MRow_1080 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1081 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1081 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1081_bind : case4MRow_1081 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1081 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1081_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1081 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1081_ok : checkLimbsB 32 4294967296 1009 1664 1081 0 (spComb 0 case4MRow_1081 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1082 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1082 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1082_bind : case4MRow_1082 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1082 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1082_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1082 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1082_ok : checkLimbsB 32 4294967296 1009 1664 1082 0 (spComb 0 case4MRow_1082 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1083 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1083 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1083_bind : case4MRow_1083 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1083 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1083_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1083 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1083_ok : checkLimbsB 32 4294967296 1009 1664 1083 0 (spComb 0 case4MRow_1083 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1084 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1084 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1084_bind : case4MRow_1084 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1084 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1084_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1084 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1084_ok : checkLimbsB 32 4294967296 1009 1664 1084 0 (spComb 0 case4MRow_1084 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1085 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1085 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1085_bind : case4MRow_1085 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1085 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1085_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1085 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1085_ok : checkLimbsB 32 4294967296 1009 1664 1085 0 (spComb 0 case4MRow_1085 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1086 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1086 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1086_bind : case4MRow_1086 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1086 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1086_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1086 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1086_ok : checkLimbsB 32 4294967296 1009 1664 1086 0 (spComb 0 case4MRow_1086 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1087 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1087 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1087_bind : case4MRow_1087 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1087 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1087_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1087 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1087_ok : checkLimbsB 32 4294967296 1009 1664 1087 0 (spComb 0 case4MRow_1087 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_29 : List (List ℕ) := [
  case4MRow_1059, case4MRow_1060, case4MRow_1061, case4MRow_1062, case4MRow_1063, case4MRow_1064, case4MRow_1065, case4MRow_1066,
  case4MRow_1067, case4MRow_1068, case4MRow_1069, case4MRow_1070, case4MRow_1071, case4MRow_1072, case4MRow_1073, case4MRow_1074,
  case4MRow_1075, case4MRow_1076, case4MRow_1077, case4MRow_1078, case4MRow_1079, case4MRow_1080, case4MRow_1081, case4MRow_1082,
  case4MRow_1083, case4MRow_1084, case4MRow_1085, case4MRow_1086, case4MRow_1087
]
theorem case4MRows_29_len : case4MRows_29.length = 29 := by simp only [case4MRows_29, List.length_cons, List.length_nil]

theorem case4NBound_c29 (i : ℕ) (h1 : 1059 ≤ i) (h2 : i < 1088) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1073
    (Packed53.rangeSplit 1066
      (Packed53.rangeSplit 1062
        (Packed53.rangeSplit 1060
          (Packed53.rangeOne case4NBound_1059_ok)
          (Packed53.rangeSplit 1061
            (Packed53.rangeOne case4NBound_1060_ok)
            (Packed53.rangeOne case4NBound_1061_ok)))
        (Packed53.rangeSplit 1064
          (Packed53.rangeSplit 1063
            (Packed53.rangeOne case4NBound_1062_ok)
            (Packed53.rangeOne case4NBound_1063_ok))
          (Packed53.rangeSplit 1065
            (Packed53.rangeOne case4NBound_1064_ok)
            (Packed53.rangeOne case4NBound_1065_ok))))
      (Packed53.rangeSplit 1069
        (Packed53.rangeSplit 1067
          (Packed53.rangeOne case4NBound_1066_ok)
          (Packed53.rangeSplit 1068
            (Packed53.rangeOne case4NBound_1067_ok)
            (Packed53.rangeOne case4NBound_1068_ok)))
        (Packed53.rangeSplit 1071
          (Packed53.rangeSplit 1070
            (Packed53.rangeOne case4NBound_1069_ok)
            (Packed53.rangeOne case4NBound_1070_ok))
          (Packed53.rangeSplit 1072
            (Packed53.rangeOne case4NBound_1071_ok)
            (Packed53.rangeOne case4NBound_1072_ok)))))
    (Packed53.rangeSplit 1080
      (Packed53.rangeSplit 1076
        (Packed53.rangeSplit 1074
          (Packed53.rangeOne case4NBound_1073_ok)
          (Packed53.rangeSplit 1075
            (Packed53.rangeOne case4NBound_1074_ok)
            (Packed53.rangeOne case4NBound_1075_ok)))
        (Packed53.rangeSplit 1078
          (Packed53.rangeSplit 1077
            (Packed53.rangeOne case4NBound_1076_ok)
            (Packed53.rangeOne case4NBound_1077_ok))
          (Packed53.rangeSplit 1079
            (Packed53.rangeOne case4NBound_1078_ok)
            (Packed53.rangeOne case4NBound_1079_ok))))
      (Packed53.rangeSplit 1084
        (Packed53.rangeSplit 1082
          (Packed53.rangeSplit 1081
            (Packed53.rangeOne case4NBound_1080_ok)
            (Packed53.rangeOne case4NBound_1081_ok))
          (Packed53.rangeSplit 1083
            (Packed53.rangeOne case4NBound_1082_ok)
            (Packed53.rangeOne case4NBound_1083_ok)))
        (Packed53.rangeSplit 1086
          (Packed53.rangeSplit 1085
            (Packed53.rangeOne case4NBound_1084_ok)
            (Packed53.rangeOne case4NBound_1085_ok))
          (Packed53.rangeSplit 1087
            (Packed53.rangeOne case4NBound_1086_ok)
            (Packed53.rangeOne case4NBound_1087_ok))))))

theorem case4MRow_bind_c29 (i : ℕ) (h1 : 1059 ≤ i) (h2 : i < 1088) :
    case4MRows_29.getD (i - 1059) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1073
    (Packed53.rangeSplit 1066
      (Packed53.rangeSplit 1062
        (Packed53.rangeSplit 1060
          (Packed53.rangeOne case4MRow_1059_bind)
          (Packed53.rangeSplit 1061
            (Packed53.rangeOne case4MRow_1060_bind)
            (Packed53.rangeOne case4MRow_1061_bind)))
        (Packed53.rangeSplit 1064
          (Packed53.rangeSplit 1063
            (Packed53.rangeOne case4MRow_1062_bind)
            (Packed53.rangeOne case4MRow_1063_bind))
          (Packed53.rangeSplit 1065
            (Packed53.rangeOne case4MRow_1064_bind)
            (Packed53.rangeOne case4MRow_1065_bind))))
      (Packed53.rangeSplit 1069
        (Packed53.rangeSplit 1067
          (Packed53.rangeOne case4MRow_1066_bind)
          (Packed53.rangeSplit 1068
            (Packed53.rangeOne case4MRow_1067_bind)
            (Packed53.rangeOne case4MRow_1068_bind)))
        (Packed53.rangeSplit 1071
          (Packed53.rangeSplit 1070
            (Packed53.rangeOne case4MRow_1069_bind)
            (Packed53.rangeOne case4MRow_1070_bind))
          (Packed53.rangeSplit 1072
            (Packed53.rangeOne case4MRow_1071_bind)
            (Packed53.rangeOne case4MRow_1072_bind)))))
    (Packed53.rangeSplit 1080
      (Packed53.rangeSplit 1076
        (Packed53.rangeSplit 1074
          (Packed53.rangeOne case4MRow_1073_bind)
          (Packed53.rangeSplit 1075
            (Packed53.rangeOne case4MRow_1074_bind)
            (Packed53.rangeOne case4MRow_1075_bind)))
        (Packed53.rangeSplit 1078
          (Packed53.rangeSplit 1077
            (Packed53.rangeOne case4MRow_1076_bind)
            (Packed53.rangeOne case4MRow_1077_bind))
          (Packed53.rangeSplit 1079
            (Packed53.rangeOne case4MRow_1078_bind)
            (Packed53.rangeOne case4MRow_1079_bind))))
      (Packed53.rangeSplit 1084
        (Packed53.rangeSplit 1082
          (Packed53.rangeSplit 1081
            (Packed53.rangeOne case4MRow_1080_bind)
            (Packed53.rangeOne case4MRow_1081_bind))
          (Packed53.rangeSplit 1083
            (Packed53.rangeOne case4MRow_1082_bind)
            (Packed53.rangeOne case4MRow_1083_bind)))
        (Packed53.rangeSplit 1086
          (Packed53.rangeSplit 1085
            (Packed53.rangeOne case4MRow_1084_bind)
            (Packed53.rangeOne case4MRow_1085_bind))
          (Packed53.rangeSplit 1087
            (Packed53.rangeOne case4MRow_1086_bind)
            (Packed53.rangeOne case4MRow_1087_bind))))))

theorem case4Row_ok_c29 (i : ℕ) (h1 : 1059 ≤ i) (h2 : i < 1088) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_29.getD (i - 1059) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1073
    (Packed53.rangeSplit 1066
      (Packed53.rangeSplit 1062
        (Packed53.rangeSplit 1060
          (Packed53.rangeOne case4Row_1059_ok)
          (Packed53.rangeSplit 1061
            (Packed53.rangeOne case4Row_1060_ok)
            (Packed53.rangeOne case4Row_1061_ok)))
        (Packed53.rangeSplit 1064
          (Packed53.rangeSplit 1063
            (Packed53.rangeOne case4Row_1062_ok)
            (Packed53.rangeOne case4Row_1063_ok))
          (Packed53.rangeSplit 1065
            (Packed53.rangeOne case4Row_1064_ok)
            (Packed53.rangeOne case4Row_1065_ok))))
      (Packed53.rangeSplit 1069
        (Packed53.rangeSplit 1067
          (Packed53.rangeOne case4Row_1066_ok)
          (Packed53.rangeSplit 1068
            (Packed53.rangeOne case4Row_1067_ok)
            (Packed53.rangeOne case4Row_1068_ok)))
        (Packed53.rangeSplit 1071
          (Packed53.rangeSplit 1070
            (Packed53.rangeOne case4Row_1069_ok)
            (Packed53.rangeOne case4Row_1070_ok))
          (Packed53.rangeSplit 1072
            (Packed53.rangeOne case4Row_1071_ok)
            (Packed53.rangeOne case4Row_1072_ok)))))
    (Packed53.rangeSplit 1080
      (Packed53.rangeSplit 1076
        (Packed53.rangeSplit 1074
          (Packed53.rangeOne case4Row_1073_ok)
          (Packed53.rangeSplit 1075
            (Packed53.rangeOne case4Row_1074_ok)
            (Packed53.rangeOne case4Row_1075_ok)))
        (Packed53.rangeSplit 1078
          (Packed53.rangeSplit 1077
            (Packed53.rangeOne case4Row_1076_ok)
            (Packed53.rangeOne case4Row_1077_ok))
          (Packed53.rangeSplit 1079
            (Packed53.rangeOne case4Row_1078_ok)
            (Packed53.rangeOne case4Row_1079_ok))))
      (Packed53.rangeSplit 1084
        (Packed53.rangeSplit 1082
          (Packed53.rangeSplit 1081
            (Packed53.rangeOne case4Row_1080_ok)
            (Packed53.rangeOne case4Row_1081_ok))
          (Packed53.rangeSplit 1083
            (Packed53.rangeOne case4Row_1082_ok)
            (Packed53.rangeOne case4Row_1083_ok)))
        (Packed53.rangeSplit 1086
          (Packed53.rangeSplit 1085
            (Packed53.rangeOne case4Row_1084_ok)
            (Packed53.rangeOne case4Row_1085_ok))
          (Packed53.rangeSplit 1087
            (Packed53.rangeOne case4Row_1086_ok)
            (Packed53.rangeOne case4Row_1087_ok))))))

end Conjectures.Erdos.P931
