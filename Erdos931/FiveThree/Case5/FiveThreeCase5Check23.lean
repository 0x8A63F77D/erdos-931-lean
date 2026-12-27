module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_1054 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1054 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1054_bind : case5MRow_1054 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1054 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1054_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1054 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1054_ok : checkLimbsB 32 4294967296 1009 1397 1054 0 (spComb 0 case5MRow_1054 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1055 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1055 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1055_bind : case5MRow_1055 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1055 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1055_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1055 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1055_ok : checkLimbsB 32 4294967296 1009 1397 1055 0 (spComb 0 case5MRow_1055 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1056 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1056 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1056_bind : case5MRow_1056 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1056 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1056_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1056 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1056_ok : checkLimbsB 32 4294967296 1009 1397 1056 0 (spComb 0 case5MRow_1056 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1057 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1057 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1057_bind : case5MRow_1057 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1057 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1057_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1057 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1057_ok : checkLimbsB 32 4294967296 1009 1397 1057 0 (spComb 0 case5MRow_1057 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1058 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1058 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1058_bind : case5MRow_1058 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1058 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1058_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1058 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1058_ok : checkLimbsB 32 4294967296 1009 1397 1058 0 (spComb 0 case5MRow_1058 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1059 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1059 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1059_bind : case5MRow_1059 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1059 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1059_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1059 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1059_ok : checkLimbsB 32 4294967296 1009 1397 1059 0 (spComb 0 case5MRow_1059 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1060 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1060 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1060_bind : case5MRow_1060 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1060 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1060_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1060 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1060_ok : checkLimbsB 32 4294967296 1009 1397 1060 0 (spComb 0 case5MRow_1060 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1061 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1061 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1061_bind : case5MRow_1061 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1061 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1061_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1061 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1061_ok : checkLimbsB 32 4294967296 1009 1397 1061 0 (spComb 0 case5MRow_1061 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1062 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1062 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1062_bind : case5MRow_1062 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1062 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1062_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1062 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1062_ok : checkLimbsB 32 4294967296 1009 1397 1062 0 (spComb 0 case5MRow_1062 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1063 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1063 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1063_bind : case5MRow_1063 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1063 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1063_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1063 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1063_ok : checkLimbsB 32 4294967296 1009 1397 1063 0 (spComb 0 case5MRow_1063 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1064 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1064 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1064_bind : case5MRow_1064 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1064 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1064_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1064 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1064_ok : checkLimbsB 32 4294967296 1009 1397 1064 0 (spComb 0 case5MRow_1064 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1065 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1065 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1065_bind : case5MRow_1065 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1065 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1065_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1065 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1065_ok : checkLimbsB 32 4294967296 1009 1397 1065 0 (spComb 0 case5MRow_1065 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1066 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1066 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1066_bind : case5MRow_1066 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1066 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1066_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1066 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1066_ok : checkLimbsB 32 4294967296 1009 1397 1066 0 (spComb 0 case5MRow_1066 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1067 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1067 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1067_bind : case5MRow_1067 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1067 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1067_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1067 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1067_ok : checkLimbsB 32 4294967296 1009 1397 1067 0 (spComb 0 case5MRow_1067 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1068 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1068 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1068_bind : case5MRow_1068 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1068 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1068_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1068 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1068_ok : checkLimbsB 32 4294967296 1009 1397 1068 0 (spComb 0 case5MRow_1068 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1069 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1069 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1069_bind : case5MRow_1069 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1069 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1069_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1069 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1069_ok : checkLimbsB 32 4294967296 1009 1397 1069 0 (spComb 0 case5MRow_1069 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1070 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1070 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1070_bind : case5MRow_1070 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1070 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1070_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1070 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1070_ok : checkLimbsB 32 4294967296 1009 1397 1070 0 (spComb 0 case5MRow_1070 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1071 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1071 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1071_bind : case5MRow_1071 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1071 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1071_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1071 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1071_ok : checkLimbsB 32 4294967296 1009 1397 1071 0 (spComb 0 case5MRow_1071 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1072 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1072 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1072_bind : case5MRow_1072 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1072 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1072_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1072 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1072_ok : checkLimbsB 32 4294967296 1009 1397 1072 0 (spComb 0 case5MRow_1072 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1073 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1073 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1073_bind : case5MRow_1073 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1073 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1073_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1073 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1073_ok : checkLimbsB 32 4294967296 1009 1397 1073 0 (spComb 0 case5MRow_1073 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1074 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1074 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1074_bind : case5MRow_1074 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1074 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1074_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1074 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1074_ok : checkLimbsB 32 4294967296 1009 1397 1074 0 (spComb 0 case5MRow_1074 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1075 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1075 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1075_bind : case5MRow_1075 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1075 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1075_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1075 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1075_ok : checkLimbsB 32 4294967296 1009 1397 1075 0 (spComb 0 case5MRow_1075 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1076 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1076 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1076_bind : case5MRow_1076 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1076 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1076_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1076 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1076_ok : checkLimbsB 32 4294967296 1009 1397 1076 0 (spComb 0 case5MRow_1076 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1077 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1077 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1077_bind : case5MRow_1077 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1077 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1077_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1077 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1077_ok : checkLimbsB 32 4294967296 1009 1397 1077 0 (spComb 0 case5MRow_1077 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1078 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1078 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1078_bind : case5MRow_1078 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1078 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1078_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1078 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1078_ok : checkLimbsB 32 4294967296 1009 1397 1078 0 (spComb 0 case5MRow_1078 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1079 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1079 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1079_bind : case5MRow_1079 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1079 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1079_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1079 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1079_ok : checkLimbsB 32 4294967296 1009 1397 1079 0 (spComb 0 case5MRow_1079 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1080 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1080 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1080_bind : case5MRow_1080 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1080 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1080_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1080 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1080_ok : checkLimbsB 32 4294967296 1009 1397 1080 0 (spComb 0 case5MRow_1080 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1081 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1081 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1081_bind : case5MRow_1081 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1081 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1081_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1081 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1081_ok : checkLimbsB 32 4294967296 1009 1397 1081 0 (spComb 0 case5MRow_1081 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1082 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1082 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1082_bind : case5MRow_1082 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1082 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1082_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1082 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1082_ok : checkLimbsB 32 4294967296 1009 1397 1082 0 (spComb 0 case5MRow_1082 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1083 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1083 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1083_bind : case5MRow_1083 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1083 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1083_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1083 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1083_ok : checkLimbsB 32 4294967296 1009 1397 1083 0 (spComb 0 case5MRow_1083 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1084 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1084 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1084_bind : case5MRow_1084 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1084 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1084_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1084 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1084_ok : checkLimbsB 32 4294967296 1009 1397 1084 0 (spComb 0 case5MRow_1084 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1085 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1085 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1085_bind : case5MRow_1085 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1085 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1085_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1085 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1085_ok : checkLimbsB 32 4294967296 1009 1397 1085 0 (spComb 0 case5MRow_1085 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1086 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1086 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1086_bind : case5MRow_1086 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1086 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1086_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1086 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1086_ok : checkLimbsB 32 4294967296 1009 1397 1086 0 (spComb 0 case5MRow_1086 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_23 : List (List ℕ) := [
  case5MRow_1054, case5MRow_1055, case5MRow_1056, case5MRow_1057, case5MRow_1058, case5MRow_1059, case5MRow_1060, case5MRow_1061,
  case5MRow_1062, case5MRow_1063, case5MRow_1064, case5MRow_1065, case5MRow_1066, case5MRow_1067, case5MRow_1068, case5MRow_1069,
  case5MRow_1070, case5MRow_1071, case5MRow_1072, case5MRow_1073, case5MRow_1074, case5MRow_1075, case5MRow_1076, case5MRow_1077,
  case5MRow_1078, case5MRow_1079, case5MRow_1080, case5MRow_1081, case5MRow_1082, case5MRow_1083, case5MRow_1084, case5MRow_1085,
  case5MRow_1086
]
theorem case5MRows_23_len : case5MRows_23.length = 33 := by simp only [case5MRows_23, List.length_cons, List.length_nil]

theorem case5NBound_c23 (i : ℕ) (h1 : 1054 ≤ i) (h2 : i < 1087) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1070
    (Packed53.rangeSplit 1062
      (Packed53.rangeSplit 1058
        (Packed53.rangeSplit 1056
          (Packed53.rangeSplit 1055
            (Packed53.rangeOne case5NBound_1054_ok)
            (Packed53.rangeOne case5NBound_1055_ok))
          (Packed53.rangeSplit 1057
            (Packed53.rangeOne case5NBound_1056_ok)
            (Packed53.rangeOne case5NBound_1057_ok)))
        (Packed53.rangeSplit 1060
          (Packed53.rangeSplit 1059
            (Packed53.rangeOne case5NBound_1058_ok)
            (Packed53.rangeOne case5NBound_1059_ok))
          (Packed53.rangeSplit 1061
            (Packed53.rangeOne case5NBound_1060_ok)
            (Packed53.rangeOne case5NBound_1061_ok))))
      (Packed53.rangeSplit 1066
        (Packed53.rangeSplit 1064
          (Packed53.rangeSplit 1063
            (Packed53.rangeOne case5NBound_1062_ok)
            (Packed53.rangeOne case5NBound_1063_ok))
          (Packed53.rangeSplit 1065
            (Packed53.rangeOne case5NBound_1064_ok)
            (Packed53.rangeOne case5NBound_1065_ok)))
        (Packed53.rangeSplit 1068
          (Packed53.rangeSplit 1067
            (Packed53.rangeOne case5NBound_1066_ok)
            (Packed53.rangeOne case5NBound_1067_ok))
          (Packed53.rangeSplit 1069
            (Packed53.rangeOne case5NBound_1068_ok)
            (Packed53.rangeOne case5NBound_1069_ok)))))
    (Packed53.rangeSplit 1078
      (Packed53.rangeSplit 1074
        (Packed53.rangeSplit 1072
          (Packed53.rangeSplit 1071
            (Packed53.rangeOne case5NBound_1070_ok)
            (Packed53.rangeOne case5NBound_1071_ok))
          (Packed53.rangeSplit 1073
            (Packed53.rangeOne case5NBound_1072_ok)
            (Packed53.rangeOne case5NBound_1073_ok)))
        (Packed53.rangeSplit 1076
          (Packed53.rangeSplit 1075
            (Packed53.rangeOne case5NBound_1074_ok)
            (Packed53.rangeOne case5NBound_1075_ok))
          (Packed53.rangeSplit 1077
            (Packed53.rangeOne case5NBound_1076_ok)
            (Packed53.rangeOne case5NBound_1077_ok))))
      (Packed53.rangeSplit 1082
        (Packed53.rangeSplit 1080
          (Packed53.rangeSplit 1079
            (Packed53.rangeOne case5NBound_1078_ok)
            (Packed53.rangeOne case5NBound_1079_ok))
          (Packed53.rangeSplit 1081
            (Packed53.rangeOne case5NBound_1080_ok)
            (Packed53.rangeOne case5NBound_1081_ok)))
        (Packed53.rangeSplit 1084
          (Packed53.rangeSplit 1083
            (Packed53.rangeOne case5NBound_1082_ok)
            (Packed53.rangeOne case5NBound_1083_ok))
          (Packed53.rangeSplit 1085
            (Packed53.rangeOne case5NBound_1084_ok)
            (Packed53.rangeSplit 1086
              (Packed53.rangeOne case5NBound_1085_ok)
              (Packed53.rangeOne case5NBound_1086_ok)))))))

theorem case5MRow_bind_c23 (i : ℕ) (h1 : 1054 ≤ i) (h2 : i < 1087) :
    case5MRows_23.getD (i - 1054) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1070
    (Packed53.rangeSplit 1062
      (Packed53.rangeSplit 1058
        (Packed53.rangeSplit 1056
          (Packed53.rangeSplit 1055
            (Packed53.rangeOne case5MRow_1054_bind)
            (Packed53.rangeOne case5MRow_1055_bind))
          (Packed53.rangeSplit 1057
            (Packed53.rangeOne case5MRow_1056_bind)
            (Packed53.rangeOne case5MRow_1057_bind)))
        (Packed53.rangeSplit 1060
          (Packed53.rangeSplit 1059
            (Packed53.rangeOne case5MRow_1058_bind)
            (Packed53.rangeOne case5MRow_1059_bind))
          (Packed53.rangeSplit 1061
            (Packed53.rangeOne case5MRow_1060_bind)
            (Packed53.rangeOne case5MRow_1061_bind))))
      (Packed53.rangeSplit 1066
        (Packed53.rangeSplit 1064
          (Packed53.rangeSplit 1063
            (Packed53.rangeOne case5MRow_1062_bind)
            (Packed53.rangeOne case5MRow_1063_bind))
          (Packed53.rangeSplit 1065
            (Packed53.rangeOne case5MRow_1064_bind)
            (Packed53.rangeOne case5MRow_1065_bind)))
        (Packed53.rangeSplit 1068
          (Packed53.rangeSplit 1067
            (Packed53.rangeOne case5MRow_1066_bind)
            (Packed53.rangeOne case5MRow_1067_bind))
          (Packed53.rangeSplit 1069
            (Packed53.rangeOne case5MRow_1068_bind)
            (Packed53.rangeOne case5MRow_1069_bind)))))
    (Packed53.rangeSplit 1078
      (Packed53.rangeSplit 1074
        (Packed53.rangeSplit 1072
          (Packed53.rangeSplit 1071
            (Packed53.rangeOne case5MRow_1070_bind)
            (Packed53.rangeOne case5MRow_1071_bind))
          (Packed53.rangeSplit 1073
            (Packed53.rangeOne case5MRow_1072_bind)
            (Packed53.rangeOne case5MRow_1073_bind)))
        (Packed53.rangeSplit 1076
          (Packed53.rangeSplit 1075
            (Packed53.rangeOne case5MRow_1074_bind)
            (Packed53.rangeOne case5MRow_1075_bind))
          (Packed53.rangeSplit 1077
            (Packed53.rangeOne case5MRow_1076_bind)
            (Packed53.rangeOne case5MRow_1077_bind))))
      (Packed53.rangeSplit 1082
        (Packed53.rangeSplit 1080
          (Packed53.rangeSplit 1079
            (Packed53.rangeOne case5MRow_1078_bind)
            (Packed53.rangeOne case5MRow_1079_bind))
          (Packed53.rangeSplit 1081
            (Packed53.rangeOne case5MRow_1080_bind)
            (Packed53.rangeOne case5MRow_1081_bind)))
        (Packed53.rangeSplit 1084
          (Packed53.rangeSplit 1083
            (Packed53.rangeOne case5MRow_1082_bind)
            (Packed53.rangeOne case5MRow_1083_bind))
          (Packed53.rangeSplit 1085
            (Packed53.rangeOne case5MRow_1084_bind)
            (Packed53.rangeSplit 1086
              (Packed53.rangeOne case5MRow_1085_bind)
              (Packed53.rangeOne case5MRow_1086_bind)))))))

theorem case5Row_ok_c23 (i : ℕ) (h1 : 1054 ≤ i) (h2 : i < 1087) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_23.getD (i - 1054) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1070
    (Packed53.rangeSplit 1062
      (Packed53.rangeSplit 1058
        (Packed53.rangeSplit 1056
          (Packed53.rangeSplit 1055
            (Packed53.rangeOne case5Row_1054_ok)
            (Packed53.rangeOne case5Row_1055_ok))
          (Packed53.rangeSplit 1057
            (Packed53.rangeOne case5Row_1056_ok)
            (Packed53.rangeOne case5Row_1057_ok)))
        (Packed53.rangeSplit 1060
          (Packed53.rangeSplit 1059
            (Packed53.rangeOne case5Row_1058_ok)
            (Packed53.rangeOne case5Row_1059_ok))
          (Packed53.rangeSplit 1061
            (Packed53.rangeOne case5Row_1060_ok)
            (Packed53.rangeOne case5Row_1061_ok))))
      (Packed53.rangeSplit 1066
        (Packed53.rangeSplit 1064
          (Packed53.rangeSplit 1063
            (Packed53.rangeOne case5Row_1062_ok)
            (Packed53.rangeOne case5Row_1063_ok))
          (Packed53.rangeSplit 1065
            (Packed53.rangeOne case5Row_1064_ok)
            (Packed53.rangeOne case5Row_1065_ok)))
        (Packed53.rangeSplit 1068
          (Packed53.rangeSplit 1067
            (Packed53.rangeOne case5Row_1066_ok)
            (Packed53.rangeOne case5Row_1067_ok))
          (Packed53.rangeSplit 1069
            (Packed53.rangeOne case5Row_1068_ok)
            (Packed53.rangeOne case5Row_1069_ok)))))
    (Packed53.rangeSplit 1078
      (Packed53.rangeSplit 1074
        (Packed53.rangeSplit 1072
          (Packed53.rangeSplit 1071
            (Packed53.rangeOne case5Row_1070_ok)
            (Packed53.rangeOne case5Row_1071_ok))
          (Packed53.rangeSplit 1073
            (Packed53.rangeOne case5Row_1072_ok)
            (Packed53.rangeOne case5Row_1073_ok)))
        (Packed53.rangeSplit 1076
          (Packed53.rangeSplit 1075
            (Packed53.rangeOne case5Row_1074_ok)
            (Packed53.rangeOne case5Row_1075_ok))
          (Packed53.rangeSplit 1077
            (Packed53.rangeOne case5Row_1076_ok)
            (Packed53.rangeOne case5Row_1077_ok))))
      (Packed53.rangeSplit 1082
        (Packed53.rangeSplit 1080
          (Packed53.rangeSplit 1079
            (Packed53.rangeOne case5Row_1078_ok)
            (Packed53.rangeOne case5Row_1079_ok))
          (Packed53.rangeSplit 1081
            (Packed53.rangeOne case5Row_1080_ok)
            (Packed53.rangeOne case5Row_1081_ok)))
        (Packed53.rangeSplit 1084
          (Packed53.rangeSplit 1083
            (Packed53.rangeOne case5Row_1082_ok)
            (Packed53.rangeOne case5Row_1083_ok))
          (Packed53.rangeSplit 1085
            (Packed53.rangeOne case5Row_1084_ok)
            (Packed53.rangeSplit 1086
              (Packed53.rangeOne case5Row_1085_ok)
              (Packed53.rangeOne case5Row_1086_ok)))))))

end Conjectures.Erdos.P931
