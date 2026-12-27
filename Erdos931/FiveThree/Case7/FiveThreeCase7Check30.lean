module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_1055 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1055 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1055_bind : case7MRow_1055 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1055 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1055_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1055 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1055_ok : checkLimbsB 32 4294967296 1009 1601 1055 0 (spComb 0 case7MRow_1055 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1056 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1056 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1056_bind : case7MRow_1056 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1056 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1056_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1056 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1056_ok : checkLimbsB 32 4294967296 1009 1601 1056 0 (spComb 0 case7MRow_1056 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1057 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1057 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1057_bind : case7MRow_1057 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1057 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1057_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1057 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1057_ok : checkLimbsB 32 4294967296 1009 1601 1057 0 (spComb 0 case7MRow_1057 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1058 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1058 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1058_bind : case7MRow_1058 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1058 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1058_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1058 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1058_ok : checkLimbsB 32 4294967296 1009 1601 1058 0 (spComb 0 case7MRow_1058 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1059 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1059 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1059_bind : case7MRow_1059 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1059 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1059_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1059 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1059_ok : checkLimbsB 32 4294967296 1009 1601 1059 0 (spComb 0 case7MRow_1059 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1060 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1060 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1060_bind : case7MRow_1060 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1060 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1060_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1060 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1060_ok : checkLimbsB 32 4294967296 1009 1601 1060 0 (spComb 0 case7MRow_1060 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1061 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1061 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1061_bind : case7MRow_1061 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1061 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1061_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1061 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1061_ok : checkLimbsB 32 4294967296 1009 1601 1061 0 (spComb 0 case7MRow_1061 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1062 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1062 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1062_bind : case7MRow_1062 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1062 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1062_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1062 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1062_ok : checkLimbsB 32 4294967296 1009 1601 1062 0 (spComb 0 case7MRow_1062 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1063 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1063 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1063_bind : case7MRow_1063 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1063 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1063_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1063 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1063_ok : checkLimbsB 32 4294967296 1009 1601 1063 0 (spComb 0 case7MRow_1063 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1064 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1064 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1064_bind : case7MRow_1064 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1064 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1064_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1064 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1064_ok : checkLimbsB 32 4294967296 1009 1601 1064 0 (spComb 0 case7MRow_1064 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1065 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1065 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1065_bind : case7MRow_1065 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1065 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1065_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1065 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1065_ok : checkLimbsB 32 4294967296 1009 1601 1065 0 (spComb 0 case7MRow_1065 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1066 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1066 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1066_bind : case7MRow_1066 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1066 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1066_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1066 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1066_ok : checkLimbsB 32 4294967296 1009 1601 1066 0 (spComb 0 case7MRow_1066 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1067 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1067 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1067_bind : case7MRow_1067 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1067 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1067_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1067 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1067_ok : checkLimbsB 32 4294967296 1009 1601 1067 0 (spComb 0 case7MRow_1067 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1068 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1068 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1068_bind : case7MRow_1068 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1068 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1068_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1068 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1068_ok : checkLimbsB 32 4294967296 1009 1601 1068 0 (spComb 0 case7MRow_1068 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1069 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1069 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1069_bind : case7MRow_1069 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1069 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1069_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1069 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1069_ok : checkLimbsB 32 4294967296 1009 1601 1069 0 (spComb 0 case7MRow_1069 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1070 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1070 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1070_bind : case7MRow_1070 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1070 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1070_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1070 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1070_ok : checkLimbsB 32 4294967296 1009 1601 1070 0 (spComb 0 case7MRow_1070 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1071 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1071 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1071_bind : case7MRow_1071 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1071 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1071_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1071 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1071_ok : checkLimbsB 32 4294967296 1009 1601 1071 0 (spComb 0 case7MRow_1071 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1072 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1072 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1072_bind : case7MRow_1072 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1072 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1072_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1072 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1072_ok : checkLimbsB 32 4294967296 1009 1601 1072 0 (spComb 0 case7MRow_1072 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1073 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1073 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1073_bind : case7MRow_1073 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1073 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1073_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1073 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1073_ok : checkLimbsB 32 4294967296 1009 1601 1073 0 (spComb 0 case7MRow_1073 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1074 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1074 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1074_bind : case7MRow_1074 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1074 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1074_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1074 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1074_ok : checkLimbsB 32 4294967296 1009 1601 1074 0 (spComb 0 case7MRow_1074 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1075 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1075 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1075_bind : case7MRow_1075 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1075 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1075_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1075 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1075_ok : checkLimbsB 32 4294967296 1009 1601 1075 0 (spComb 0 case7MRow_1075 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1076 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1076 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1076_bind : case7MRow_1076 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1076 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1076_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1076 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1076_ok : checkLimbsB 32 4294967296 1009 1601 1076 0 (spComb 0 case7MRow_1076 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1077 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1077 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1077_bind : case7MRow_1077 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1077 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1077_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1077 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1077_ok : checkLimbsB 32 4294967296 1009 1601 1077 0 (spComb 0 case7MRow_1077 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1078 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1078 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1078_bind : case7MRow_1078 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1078 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1078_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1078 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1078_ok : checkLimbsB 32 4294967296 1009 1601 1078 0 (spComb 0 case7MRow_1078 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1079 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1079 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1079_bind : case7MRow_1079 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1079 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1079_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1079 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1079_ok : checkLimbsB 32 4294967296 1009 1601 1079 0 (spComb 0 case7MRow_1079 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1080 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1080 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1080_bind : case7MRow_1080 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1080 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1080_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1080 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1080_ok : checkLimbsB 32 4294967296 1009 1601 1080 0 (spComb 0 case7MRow_1080 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1081 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1081 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1081_bind : case7MRow_1081 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1081 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1081_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1081 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1081_ok : checkLimbsB 32 4294967296 1009 1601 1081 0 (spComb 0 case7MRow_1081 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1082 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1082 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1082_bind : case7MRow_1082 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1082 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1082_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1082 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1082_ok : checkLimbsB 32 4294967296 1009 1601 1082 0 (spComb 0 case7MRow_1082 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1083 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1083 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1083_bind : case7MRow_1083 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1083 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1083_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1083 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1083_ok : checkLimbsB 32 4294967296 1009 1601 1083 0 (spComb 0 case7MRow_1083 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1084 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1084 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1084_bind : case7MRow_1084 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1084 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1084_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1084 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1084_ok : checkLimbsB 32 4294967296 1009 1601 1084 0 (spComb 0 case7MRow_1084 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1085 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1085 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1085_bind : case7MRow_1085 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1085 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1085_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1085 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1085_ok : checkLimbsB 32 4294967296 1009 1601 1085 0 (spComb 0 case7MRow_1085 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1086 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1086 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1086_bind : case7MRow_1086 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1086 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1086_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1086 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1086_ok : checkLimbsB 32 4294967296 1009 1601 1086 0 (spComb 0 case7MRow_1086 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1087 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1087 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1087_bind : case7MRow_1087 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1087 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1087_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1087 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1087_ok : checkLimbsB 32 4294967296 1009 1601 1087 0 (spComb 0 case7MRow_1087 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1088 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1088 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1088_bind : case7MRow_1088 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1088 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1088_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1088 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1088_ok : checkLimbsB 32 4294967296 1009 1601 1088 0 (spComb 0 case7MRow_1088 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1089 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1089 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1089_bind : case7MRow_1089 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1089 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1089_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1089 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1089_ok : checkLimbsB 32 4294967296 1009 1601 1089 0 (spComb 0 case7MRow_1089 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1090 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1090 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1090_bind : case7MRow_1090 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1090 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1090_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1090 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1090_ok : checkLimbsB 32 4294967296 1009 1601 1090 0 (spComb 0 case7MRow_1090 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1091 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1091 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1091_bind : case7MRow_1091 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1091 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1091_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1091 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1091_ok : checkLimbsB 32 4294967296 1009 1601 1091 0 (spComb 0 case7MRow_1091 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1092 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1092 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1092_bind : case7MRow_1092 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1092 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1092_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1092 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1092_ok : checkLimbsB 32 4294967296 1009 1601 1092 0 (spComb 0 case7MRow_1092 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1093 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1093 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1093_bind : case7MRow_1093 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1093 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1093_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1093 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1093_ok : checkLimbsB 32 4294967296 1009 1601 1093 0 (spComb 0 case7MRow_1093 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1094 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1094 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1094_bind : case7MRow_1094 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1094 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1094_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1094 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1094_ok : checkLimbsB 32 4294967296 1009 1601 1094 0 (spComb 0 case7MRow_1094 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1095 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1095 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1095_bind : case7MRow_1095 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1095 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1095_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1095 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1095_ok : checkLimbsB 32 4294967296 1009 1601 1095 0 (spComb 0 case7MRow_1095 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1096 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1096 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1096_bind : case7MRow_1096 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1096 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1096_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1096 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1096_ok : checkLimbsB 32 4294967296 1009 1601 1096 0 (spComb 0 case7MRow_1096 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1097 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1097 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1097_bind : case7MRow_1097 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1097 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1097_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1097 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1097_ok : checkLimbsB 32 4294967296 1009 1601 1097 0 (spComb 0 case7MRow_1097 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1098 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1098 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1098_bind : case7MRow_1098 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1098 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1098_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1098 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1098_ok : checkLimbsB 32 4294967296 1009 1601 1098 0 (spComb 0 case7MRow_1098 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1099 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1099 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1099_bind : case7MRow_1099 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1099 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1099_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1099 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1099_ok : checkLimbsB 32 4294967296 1009 1601 1099 0 (spComb 0 case7MRow_1099 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_30 : List (List ℕ) := [
  case7MRow_1055, case7MRow_1056, case7MRow_1057, case7MRow_1058, case7MRow_1059, case7MRow_1060, case7MRow_1061, case7MRow_1062,
  case7MRow_1063, case7MRow_1064, case7MRow_1065, case7MRow_1066, case7MRow_1067, case7MRow_1068, case7MRow_1069, case7MRow_1070,
  case7MRow_1071, case7MRow_1072, case7MRow_1073, case7MRow_1074, case7MRow_1075, case7MRow_1076, case7MRow_1077, case7MRow_1078,
  case7MRow_1079, case7MRow_1080, case7MRow_1081, case7MRow_1082, case7MRow_1083, case7MRow_1084, case7MRow_1085, case7MRow_1086,
  case7MRow_1087, case7MRow_1088, case7MRow_1089, case7MRow_1090, case7MRow_1091, case7MRow_1092, case7MRow_1093, case7MRow_1094,
  case7MRow_1095, case7MRow_1096, case7MRow_1097, case7MRow_1098, case7MRow_1099
]
theorem case7MRows_30_len : case7MRows_30.length = 45 := by simp only [case7MRows_30, List.length_cons, List.length_nil]

theorem case7NBound_c30 (i : ℕ) (h1 : 1055 ≤ i) (h2 : i < 1100) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1077
    (Packed53.rangeSplit 1066
      (Packed53.rangeSplit 1060
        (Packed53.rangeSplit 1057
          (Packed53.rangeSplit 1056
            (Packed53.rangeOne case7NBound_1055_ok)
            (Packed53.rangeOne case7NBound_1056_ok))
          (Packed53.rangeSplit 1058
            (Packed53.rangeOne case7NBound_1057_ok)
            (Packed53.rangeSplit 1059
              (Packed53.rangeOne case7NBound_1058_ok)
              (Packed53.rangeOne case7NBound_1059_ok))))
        (Packed53.rangeSplit 1063
          (Packed53.rangeSplit 1061
            (Packed53.rangeOne case7NBound_1060_ok)
            (Packed53.rangeSplit 1062
              (Packed53.rangeOne case7NBound_1061_ok)
              (Packed53.rangeOne case7NBound_1062_ok)))
          (Packed53.rangeSplit 1064
            (Packed53.rangeOne case7NBound_1063_ok)
            (Packed53.rangeSplit 1065
              (Packed53.rangeOne case7NBound_1064_ok)
              (Packed53.rangeOne case7NBound_1065_ok)))))
      (Packed53.rangeSplit 1071
        (Packed53.rangeSplit 1068
          (Packed53.rangeSplit 1067
            (Packed53.rangeOne case7NBound_1066_ok)
            (Packed53.rangeOne case7NBound_1067_ok))
          (Packed53.rangeSplit 1069
            (Packed53.rangeOne case7NBound_1068_ok)
            (Packed53.rangeSplit 1070
              (Packed53.rangeOne case7NBound_1069_ok)
              (Packed53.rangeOne case7NBound_1070_ok))))
        (Packed53.rangeSplit 1074
          (Packed53.rangeSplit 1072
            (Packed53.rangeOne case7NBound_1071_ok)
            (Packed53.rangeSplit 1073
              (Packed53.rangeOne case7NBound_1072_ok)
              (Packed53.rangeOne case7NBound_1073_ok)))
          (Packed53.rangeSplit 1075
            (Packed53.rangeOne case7NBound_1074_ok)
            (Packed53.rangeSplit 1076
              (Packed53.rangeOne case7NBound_1075_ok)
              (Packed53.rangeOne case7NBound_1076_ok))))))
    (Packed53.rangeSplit 1088
      (Packed53.rangeSplit 1082
        (Packed53.rangeSplit 1079
          (Packed53.rangeSplit 1078
            (Packed53.rangeOne case7NBound_1077_ok)
            (Packed53.rangeOne case7NBound_1078_ok))
          (Packed53.rangeSplit 1080
            (Packed53.rangeOne case7NBound_1079_ok)
            (Packed53.rangeSplit 1081
              (Packed53.rangeOne case7NBound_1080_ok)
              (Packed53.rangeOne case7NBound_1081_ok))))
        (Packed53.rangeSplit 1085
          (Packed53.rangeSplit 1083
            (Packed53.rangeOne case7NBound_1082_ok)
            (Packed53.rangeSplit 1084
              (Packed53.rangeOne case7NBound_1083_ok)
              (Packed53.rangeOne case7NBound_1084_ok)))
          (Packed53.rangeSplit 1086
            (Packed53.rangeOne case7NBound_1085_ok)
            (Packed53.rangeSplit 1087
              (Packed53.rangeOne case7NBound_1086_ok)
              (Packed53.rangeOne case7NBound_1087_ok)))))
      (Packed53.rangeSplit 1094
        (Packed53.rangeSplit 1091
          (Packed53.rangeSplit 1089
            (Packed53.rangeOne case7NBound_1088_ok)
            (Packed53.rangeSplit 1090
              (Packed53.rangeOne case7NBound_1089_ok)
              (Packed53.rangeOne case7NBound_1090_ok)))
          (Packed53.rangeSplit 1092
            (Packed53.rangeOne case7NBound_1091_ok)
            (Packed53.rangeSplit 1093
              (Packed53.rangeOne case7NBound_1092_ok)
              (Packed53.rangeOne case7NBound_1093_ok))))
        (Packed53.rangeSplit 1097
          (Packed53.rangeSplit 1095
            (Packed53.rangeOne case7NBound_1094_ok)
            (Packed53.rangeSplit 1096
              (Packed53.rangeOne case7NBound_1095_ok)
              (Packed53.rangeOne case7NBound_1096_ok)))
          (Packed53.rangeSplit 1098
            (Packed53.rangeOne case7NBound_1097_ok)
            (Packed53.rangeSplit 1099
              (Packed53.rangeOne case7NBound_1098_ok)
              (Packed53.rangeOne case7NBound_1099_ok)))))))

theorem case7MRow_bind_c30 (i : ℕ) (h1 : 1055 ≤ i) (h2 : i < 1100) :
    case7MRows_30.getD (i - 1055) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1077
    (Packed53.rangeSplit 1066
      (Packed53.rangeSplit 1060
        (Packed53.rangeSplit 1057
          (Packed53.rangeSplit 1056
            (Packed53.rangeOne case7MRow_1055_bind)
            (Packed53.rangeOne case7MRow_1056_bind))
          (Packed53.rangeSplit 1058
            (Packed53.rangeOne case7MRow_1057_bind)
            (Packed53.rangeSplit 1059
              (Packed53.rangeOne case7MRow_1058_bind)
              (Packed53.rangeOne case7MRow_1059_bind))))
        (Packed53.rangeSplit 1063
          (Packed53.rangeSplit 1061
            (Packed53.rangeOne case7MRow_1060_bind)
            (Packed53.rangeSplit 1062
              (Packed53.rangeOne case7MRow_1061_bind)
              (Packed53.rangeOne case7MRow_1062_bind)))
          (Packed53.rangeSplit 1064
            (Packed53.rangeOne case7MRow_1063_bind)
            (Packed53.rangeSplit 1065
              (Packed53.rangeOne case7MRow_1064_bind)
              (Packed53.rangeOne case7MRow_1065_bind)))))
      (Packed53.rangeSplit 1071
        (Packed53.rangeSplit 1068
          (Packed53.rangeSplit 1067
            (Packed53.rangeOne case7MRow_1066_bind)
            (Packed53.rangeOne case7MRow_1067_bind))
          (Packed53.rangeSplit 1069
            (Packed53.rangeOne case7MRow_1068_bind)
            (Packed53.rangeSplit 1070
              (Packed53.rangeOne case7MRow_1069_bind)
              (Packed53.rangeOne case7MRow_1070_bind))))
        (Packed53.rangeSplit 1074
          (Packed53.rangeSplit 1072
            (Packed53.rangeOne case7MRow_1071_bind)
            (Packed53.rangeSplit 1073
              (Packed53.rangeOne case7MRow_1072_bind)
              (Packed53.rangeOne case7MRow_1073_bind)))
          (Packed53.rangeSplit 1075
            (Packed53.rangeOne case7MRow_1074_bind)
            (Packed53.rangeSplit 1076
              (Packed53.rangeOne case7MRow_1075_bind)
              (Packed53.rangeOne case7MRow_1076_bind))))))
    (Packed53.rangeSplit 1088
      (Packed53.rangeSplit 1082
        (Packed53.rangeSplit 1079
          (Packed53.rangeSplit 1078
            (Packed53.rangeOne case7MRow_1077_bind)
            (Packed53.rangeOne case7MRow_1078_bind))
          (Packed53.rangeSplit 1080
            (Packed53.rangeOne case7MRow_1079_bind)
            (Packed53.rangeSplit 1081
              (Packed53.rangeOne case7MRow_1080_bind)
              (Packed53.rangeOne case7MRow_1081_bind))))
        (Packed53.rangeSplit 1085
          (Packed53.rangeSplit 1083
            (Packed53.rangeOne case7MRow_1082_bind)
            (Packed53.rangeSplit 1084
              (Packed53.rangeOne case7MRow_1083_bind)
              (Packed53.rangeOne case7MRow_1084_bind)))
          (Packed53.rangeSplit 1086
            (Packed53.rangeOne case7MRow_1085_bind)
            (Packed53.rangeSplit 1087
              (Packed53.rangeOne case7MRow_1086_bind)
              (Packed53.rangeOne case7MRow_1087_bind)))))
      (Packed53.rangeSplit 1094
        (Packed53.rangeSplit 1091
          (Packed53.rangeSplit 1089
            (Packed53.rangeOne case7MRow_1088_bind)
            (Packed53.rangeSplit 1090
              (Packed53.rangeOne case7MRow_1089_bind)
              (Packed53.rangeOne case7MRow_1090_bind)))
          (Packed53.rangeSplit 1092
            (Packed53.rangeOne case7MRow_1091_bind)
            (Packed53.rangeSplit 1093
              (Packed53.rangeOne case7MRow_1092_bind)
              (Packed53.rangeOne case7MRow_1093_bind))))
        (Packed53.rangeSplit 1097
          (Packed53.rangeSplit 1095
            (Packed53.rangeOne case7MRow_1094_bind)
            (Packed53.rangeSplit 1096
              (Packed53.rangeOne case7MRow_1095_bind)
              (Packed53.rangeOne case7MRow_1096_bind)))
          (Packed53.rangeSplit 1098
            (Packed53.rangeOne case7MRow_1097_bind)
            (Packed53.rangeSplit 1099
              (Packed53.rangeOne case7MRow_1098_bind)
              (Packed53.rangeOne case7MRow_1099_bind)))))))

theorem case7Row_ok_c30 (i : ℕ) (h1 : 1055 ≤ i) (h2 : i < 1100) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_30.getD (i - 1055) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1077
    (Packed53.rangeSplit 1066
      (Packed53.rangeSplit 1060
        (Packed53.rangeSplit 1057
          (Packed53.rangeSplit 1056
            (Packed53.rangeOne case7Row_1055_ok)
            (Packed53.rangeOne case7Row_1056_ok))
          (Packed53.rangeSplit 1058
            (Packed53.rangeOne case7Row_1057_ok)
            (Packed53.rangeSplit 1059
              (Packed53.rangeOne case7Row_1058_ok)
              (Packed53.rangeOne case7Row_1059_ok))))
        (Packed53.rangeSplit 1063
          (Packed53.rangeSplit 1061
            (Packed53.rangeOne case7Row_1060_ok)
            (Packed53.rangeSplit 1062
              (Packed53.rangeOne case7Row_1061_ok)
              (Packed53.rangeOne case7Row_1062_ok)))
          (Packed53.rangeSplit 1064
            (Packed53.rangeOne case7Row_1063_ok)
            (Packed53.rangeSplit 1065
              (Packed53.rangeOne case7Row_1064_ok)
              (Packed53.rangeOne case7Row_1065_ok)))))
      (Packed53.rangeSplit 1071
        (Packed53.rangeSplit 1068
          (Packed53.rangeSplit 1067
            (Packed53.rangeOne case7Row_1066_ok)
            (Packed53.rangeOne case7Row_1067_ok))
          (Packed53.rangeSplit 1069
            (Packed53.rangeOne case7Row_1068_ok)
            (Packed53.rangeSplit 1070
              (Packed53.rangeOne case7Row_1069_ok)
              (Packed53.rangeOne case7Row_1070_ok))))
        (Packed53.rangeSplit 1074
          (Packed53.rangeSplit 1072
            (Packed53.rangeOne case7Row_1071_ok)
            (Packed53.rangeSplit 1073
              (Packed53.rangeOne case7Row_1072_ok)
              (Packed53.rangeOne case7Row_1073_ok)))
          (Packed53.rangeSplit 1075
            (Packed53.rangeOne case7Row_1074_ok)
            (Packed53.rangeSplit 1076
              (Packed53.rangeOne case7Row_1075_ok)
              (Packed53.rangeOne case7Row_1076_ok))))))
    (Packed53.rangeSplit 1088
      (Packed53.rangeSplit 1082
        (Packed53.rangeSplit 1079
          (Packed53.rangeSplit 1078
            (Packed53.rangeOne case7Row_1077_ok)
            (Packed53.rangeOne case7Row_1078_ok))
          (Packed53.rangeSplit 1080
            (Packed53.rangeOne case7Row_1079_ok)
            (Packed53.rangeSplit 1081
              (Packed53.rangeOne case7Row_1080_ok)
              (Packed53.rangeOne case7Row_1081_ok))))
        (Packed53.rangeSplit 1085
          (Packed53.rangeSplit 1083
            (Packed53.rangeOne case7Row_1082_ok)
            (Packed53.rangeSplit 1084
              (Packed53.rangeOne case7Row_1083_ok)
              (Packed53.rangeOne case7Row_1084_ok)))
          (Packed53.rangeSplit 1086
            (Packed53.rangeOne case7Row_1085_ok)
            (Packed53.rangeSplit 1087
              (Packed53.rangeOne case7Row_1086_ok)
              (Packed53.rangeOne case7Row_1087_ok)))))
      (Packed53.rangeSplit 1094
        (Packed53.rangeSplit 1091
          (Packed53.rangeSplit 1089
            (Packed53.rangeOne case7Row_1088_ok)
            (Packed53.rangeSplit 1090
              (Packed53.rangeOne case7Row_1089_ok)
              (Packed53.rangeOne case7Row_1090_ok)))
          (Packed53.rangeSplit 1092
            (Packed53.rangeOne case7Row_1091_ok)
            (Packed53.rangeSplit 1093
              (Packed53.rangeOne case7Row_1092_ok)
              (Packed53.rangeOne case7Row_1093_ok))))
        (Packed53.rangeSplit 1097
          (Packed53.rangeSplit 1095
            (Packed53.rangeOne case7Row_1094_ok)
            (Packed53.rangeSplit 1096
              (Packed53.rangeOne case7Row_1095_ok)
              (Packed53.rangeOne case7Row_1096_ok)))
          (Packed53.rangeSplit 1098
            (Packed53.rangeOne case7Row_1097_ok)
            (Packed53.rangeSplit 1099
              (Packed53.rangeOne case7Row_1098_ok)
              (Packed53.rangeOne case7Row_1099_ok)))))))

end Conjectures.Erdos.P931
