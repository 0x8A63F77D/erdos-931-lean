module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1047 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1047 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1047_bind : case9MRow_1047 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1047 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1047_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1047 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1047_ok : checkLimbsB 32 4294967296 1009 1919 1047 0 (spComb 0 case9MRow_1047 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1048 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1048 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1048_bind : case9MRow_1048 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1048 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1048_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1048 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1048_ok : checkLimbsB 32 4294967296 1009 1919 1048 0 (spComb 0 case9MRow_1048 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1049 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1049 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1049_bind : case9MRow_1049 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1049 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1049_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1049 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1049_ok : checkLimbsB 32 4294967296 1009 1919 1049 0 (spComb 0 case9MRow_1049 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1050 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1050 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1050_bind : case9MRow_1050 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1050 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1050_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1050 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1050_ok : checkLimbsB 32 4294967296 1009 1919 1050 0 (spComb 0 case9MRow_1050 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1051 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1051 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1051_bind : case9MRow_1051 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1051 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1051_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1051 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1051_ok : checkLimbsB 32 4294967296 1009 1919 1051 0 (spComb 0 case9MRow_1051 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1052 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1052 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1052_bind : case9MRow_1052 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1052 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1052_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1052 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1052_ok : checkLimbsB 32 4294967296 1009 1919 1052 0 (spComb 0 case9MRow_1052 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1053 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1053 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1053_bind : case9MRow_1053 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1053 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1053_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1053 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1053_ok : checkLimbsB 32 4294967296 1009 1919 1053 0 (spComb 0 case9MRow_1053 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1054 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1054 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1054_bind : case9MRow_1054 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1054 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1054_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1054 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1054_ok : checkLimbsB 32 4294967296 1009 1919 1054 0 (spComb 0 case9MRow_1054 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1055 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1055 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1055_bind : case9MRow_1055 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1055 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1055_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1055 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1055_ok : checkLimbsB 32 4294967296 1009 1919 1055 0 (spComb 0 case9MRow_1055 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1056 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1056 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1056_bind : case9MRow_1056 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1056 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1056_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1056 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1056_ok : checkLimbsB 32 4294967296 1009 1919 1056 0 (spComb 0 case9MRow_1056 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1057 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1057 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1057_bind : case9MRow_1057 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1057 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1057_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1057 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1057_ok : checkLimbsB 32 4294967296 1009 1919 1057 0 (spComb 0 case9MRow_1057 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1058 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1058 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1058_bind : case9MRow_1058 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1058 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1058_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1058 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1058_ok : checkLimbsB 32 4294967296 1009 1919 1058 0 (spComb 0 case9MRow_1058 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1059 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1059 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1059_bind : case9MRow_1059 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1059 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1059_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1059 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1059_ok : checkLimbsB 32 4294967296 1009 1919 1059 0 (spComb 0 case9MRow_1059 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1060 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1060 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1060_bind : case9MRow_1060 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1060 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1060_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1060 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1060_ok : checkLimbsB 32 4294967296 1009 1919 1060 0 (spComb 0 case9MRow_1060 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1061 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1061 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1061_bind : case9MRow_1061 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1061 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1061_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1061 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1061_ok : checkLimbsB 32 4294967296 1009 1919 1061 0 (spComb 0 case9MRow_1061 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1062 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1062 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1062_bind : case9MRow_1062 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1062 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1062_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1062 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1062_ok : checkLimbsB 32 4294967296 1009 1919 1062 0 (spComb 0 case9MRow_1062 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1063 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1063 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1063_bind : case9MRow_1063 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1063 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1063_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1063 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1063_ok : checkLimbsB 32 4294967296 1009 1919 1063 0 (spComb 0 case9MRow_1063 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1064 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1064 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1064_bind : case9MRow_1064 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1064 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1064_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1064 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1064_ok : checkLimbsB 32 4294967296 1009 1919 1064 0 (spComb 0 case9MRow_1064 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1065 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1065 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1065_bind : case9MRow_1065 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1065 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1065_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1065 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1065_ok : checkLimbsB 32 4294967296 1009 1919 1065 0 (spComb 0 case9MRow_1065 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1066 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1066 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1066_bind : case9MRow_1066 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1066 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1066_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1066 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1066_ok : checkLimbsB 32 4294967296 1009 1919 1066 0 (spComb 0 case9MRow_1066 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1067 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1067 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1067_bind : case9MRow_1067 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1067 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1067_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1067 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1067_ok : checkLimbsB 32 4294967296 1009 1919 1067 0 (spComb 0 case9MRow_1067 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1068 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1068 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1068_bind : case9MRow_1068 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1068 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1068_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1068 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1068_ok : checkLimbsB 32 4294967296 1009 1919 1068 0 (spComb 0 case9MRow_1068 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1069 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1069 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1069_bind : case9MRow_1069 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1069 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1069_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1069 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1069_ok : checkLimbsB 32 4294967296 1009 1919 1069 0 (spComb 0 case9MRow_1069 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1070 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1070 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1070_bind : case9MRow_1070 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1070 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1070_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1070 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1070_ok : checkLimbsB 32 4294967296 1009 1919 1070 0 (spComb 0 case9MRow_1070 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1071 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1071 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1071_bind : case9MRow_1071 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1071 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1071_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1071 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1071_ok : checkLimbsB 32 4294967296 1009 1919 1071 0 (spComb 0 case9MRow_1071 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1072 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1072 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1072_bind : case9MRow_1072 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1072 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1072_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1072 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1072_ok : checkLimbsB 32 4294967296 1009 1919 1072 0 (spComb 0 case9MRow_1072 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1073 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1073 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1073_bind : case9MRow_1073 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1073 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1073_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1073 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1073_ok : checkLimbsB 32 4294967296 1009 1919 1073 0 (spComb 0 case9MRow_1073 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1074 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1074 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1074_bind : case9MRow_1074 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1074 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1074_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1074 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1074_ok : checkLimbsB 32 4294967296 1009 1919 1074 0 (spComb 0 case9MRow_1074 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
