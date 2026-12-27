module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case8.FiveThreeCase8NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case8MRow_1081 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1081 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1081_bind : case8MRow_1081 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1081 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1081_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1081 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1081_ok : checkLimbsB 32 4294967296 1009 1286 1081 0 (spComb 0 case8MRow_1081 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1082 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1082 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1082_bind : case8MRow_1082 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1082 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1082_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1082 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1082_ok : checkLimbsB 32 4294967296 1009 1286 1082 0 (spComb 0 case8MRow_1082 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1083 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1083 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1083_bind : case8MRow_1083 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1083 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1083_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1083 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1083_ok : checkLimbsB 32 4294967296 1009 1286 1083 0 (spComb 0 case8MRow_1083 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1084 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1084 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1084_bind : case8MRow_1084 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1084 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1084_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1084 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1084_ok : checkLimbsB 32 4294967296 1009 1286 1084 0 (spComb 0 case8MRow_1084 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1085 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1085 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1085_bind : case8MRow_1085 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1085 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1085_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1085 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1085_ok : checkLimbsB 32 4294967296 1009 1286 1085 0 (spComb 0 case8MRow_1085 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1086 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1086 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1086_bind : case8MRow_1086 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1086 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1086_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1086 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1086_ok : checkLimbsB 32 4294967296 1009 1286 1086 0 (spComb 0 case8MRow_1086 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1087 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1087 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1087_bind : case8MRow_1087 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1087 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1087_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1087 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1087_ok : checkLimbsB 32 4294967296 1009 1286 1087 0 (spComb 0 case8MRow_1087 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1088 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1088 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1088_bind : case8MRow_1088 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1088 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1088_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1088 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1088_ok : checkLimbsB 32 4294967296 1009 1286 1088 0 (spComb 0 case8MRow_1088 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1089 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1089 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1089_bind : case8MRow_1089 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1089 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1089_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1089 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1089_ok : checkLimbsB 32 4294967296 1009 1286 1089 0 (spComb 0 case8MRow_1089 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1090 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1090 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1090_bind : case8MRow_1090 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1090 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1090_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1090 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1090_ok : checkLimbsB 32 4294967296 1009 1286 1090 0 (spComb 0 case8MRow_1090 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1091 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1091 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1091_bind : case8MRow_1091 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1091 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1091_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1091 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1091_ok : checkLimbsB 32 4294967296 1009 1286 1091 0 (spComb 0 case8MRow_1091 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1092 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1092 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1092_bind : case8MRow_1092 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1092 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1092_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1092 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1092_ok : checkLimbsB 32 4294967296 1009 1286 1092 0 (spComb 0 case8MRow_1092 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1093 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1093 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1093_bind : case8MRow_1093 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1093 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1093_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1093 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1093_ok : checkLimbsB 32 4294967296 1009 1286 1093 0 (spComb 0 case8MRow_1093 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1094 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1094 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1094_bind : case8MRow_1094 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1094 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1094_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1094 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1094_ok : checkLimbsB 32 4294967296 1009 1286 1094 0 (spComb 0 case8MRow_1094 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1095 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1095 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1095_bind : case8MRow_1095 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1095 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1095_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1095 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1095_ok : checkLimbsB 32 4294967296 1009 1286 1095 0 (spComb 0 case8MRow_1095 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1096 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1096 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1096_bind : case8MRow_1096 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1096 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1096_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1096 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1096_ok : checkLimbsB 32 4294967296 1009 1286 1096 0 (spComb 0 case8MRow_1096 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1097 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1097 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1097_bind : case8MRow_1097 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1097 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1097_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1097 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1097_ok : checkLimbsB 32 4294967296 1009 1286 1097 0 (spComb 0 case8MRow_1097 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1098 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1098 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1098_bind : case8MRow_1098 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1098 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1098_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1098 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1098_ok : checkLimbsB 32 4294967296 1009 1286 1098 0 (spComb 0 case8MRow_1098 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1099 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1099 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1099_bind : case8MRow_1099 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1099 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1099_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1099 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1099_ok : checkLimbsB 32 4294967296 1009 1286 1099 0 (spComb 0 case8MRow_1099 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1100 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1100_bind : case8MRow_1100 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1100_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1100 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1100_ok : checkLimbsB 32 4294967296 1009 1286 1100 0 (spComb 0 case8MRow_1100 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1101 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1101_bind : case8MRow_1101 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1101_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1101 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1101_ok : checkLimbsB 32 4294967296 1009 1286 1101 0 (spComb 0 case8MRow_1101 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1102 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1102_bind : case8MRow_1102 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1102_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1102 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1102_ok : checkLimbsB 32 4294967296 1009 1286 1102 0 (spComb 0 case8MRow_1102 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1103 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1103_bind : case8MRow_1103 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1103_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1103 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1103_ok : checkLimbsB 32 4294967296 1009 1286 1103 0 (spComb 0 case8MRow_1103 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1104 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1104_bind : case8MRow_1104 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1104_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1104 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1104_ok : checkLimbsB 32 4294967296 1009 1286 1104 0 (spComb 0 case8MRow_1104 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1105 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1105_bind : case8MRow_1105 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1105_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1105 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1105_ok : checkLimbsB 32 4294967296 1009 1286 1105 0 (spComb 0 case8MRow_1105 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1106 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1106_bind : case8MRow_1106 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1106_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1106 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1106_ok : checkLimbsB 32 4294967296 1009 1286 1106 0 (spComb 0 case8MRow_1106 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1107 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1107_bind : case8MRow_1107 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1107_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1107 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1107_ok : checkLimbsB 32 4294967296 1009 1286 1107 0 (spComb 0 case8MRow_1107 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1108 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1108_bind : case8MRow_1108 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1108_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1108 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1108_ok : checkLimbsB 32 4294967296 1009 1286 1108 0 (spComb 0 case8MRow_1108 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1109 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1109_bind : case8MRow_1109 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1109_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1109 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1109_ok : checkLimbsB 32 4294967296 1009 1286 1109 0 (spComb 0 case8MRow_1109 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1110 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1110_bind : case8MRow_1110 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1110_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1110 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1110_ok : checkLimbsB 32 4294967296 1009 1286 1110 0 (spComb 0 case8MRow_1110 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1111 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1111_bind : case8MRow_1111 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1111_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1111 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1111_ok : checkLimbsB 32 4294967296 1009 1286 1111 0 (spComb 0 case8MRow_1111 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1112 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1112_bind : case8MRow_1112 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1112_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1112 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1112_ok : checkLimbsB 32 4294967296 1009 1286 1112 0 (spComb 0 case8MRow_1112 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1113 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1113_bind : case8MRow_1113 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1113_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1113 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1113_ok : checkLimbsB 32 4294967296 1009 1286 1113 0 (spComb 0 case8MRow_1113 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1114 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1114_bind : case8MRow_1114 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1114_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1114 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1114_ok : checkLimbsB 32 4294967296 1009 1286 1114 0 (spComb 0 case8MRow_1114 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1115 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1115_bind : case8MRow_1115 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1115_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1115 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1115_ok : checkLimbsB 32 4294967296 1009 1286 1115 0 (spComb 0 case8MRow_1115 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1116 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1116_bind : case8MRow_1116 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1116_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1116 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1116_ok : checkLimbsB 32 4294967296 1009 1286 1116 0 (spComb 0 case8MRow_1116 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1117 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1117_bind : case8MRow_1117 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1117_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1117 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1117_ok : checkLimbsB 32 4294967296 1009 1286 1117 0 (spComb 0 case8MRow_1117 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1118 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1118_bind : case8MRow_1118 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1118_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1118 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1118_ok : checkLimbsB 32 4294967296 1009 1286 1118 0 (spComb 0 case8MRow_1118 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1119 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1119_bind : case8MRow_1119 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1119_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1119 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1119_ok : checkLimbsB 32 4294967296 1009 1286 1119 0 (spComb 0 case8MRow_1119 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1120 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1120_bind : case8MRow_1120 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1120_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1120 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1120_ok : checkLimbsB 32 4294967296 1009 1286 1120 0 (spComb 0 case8MRow_1120 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1121 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1121_bind : case8MRow_1121 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1121_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1121 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1121_ok : checkLimbsB 32 4294967296 1009 1286 1121 0 (spComb 0 case8MRow_1121 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1122 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1122_bind : case8MRow_1122 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1122_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1122 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1122_ok : checkLimbsB 32 4294967296 1009 1286 1122 0 (spComb 0 case8MRow_1122 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1123 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1123_bind : case8MRow_1123 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1123_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1123 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1123_ok : checkLimbsB 32 4294967296 1009 1286 1123 0 (spComb 0 case8MRow_1123 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1124 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1124_bind : case8MRow_1124 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1124_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1124 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1124_ok : checkLimbsB 32 4294967296 1009 1286 1124 0 (spComb 0 case8MRow_1124 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1125 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1125_bind : case8MRow_1125 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1125_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1125 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1125_ok : checkLimbsB 32 4294967296 1009 1286 1125 0 (spComb 0 case8MRow_1125 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1126 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1126_bind : case8MRow_1126 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1126_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1126 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1126_ok : checkLimbsB 32 4294967296 1009 1286 1126 0 (spComb 0 case8MRow_1126 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1127 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1127_bind : case8MRow_1127 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1127_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1127 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1127_ok : checkLimbsB 32 4294967296 1009 1286 1127 0 (spComb 0 case8MRow_1127 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1128 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1128_bind : case8MRow_1128 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1128_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1128 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1128_ok : checkLimbsB 32 4294967296 1009 1286 1128 0 (spComb 0 case8MRow_1128 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRows_23 : List (List ℕ) := [
  case8MRow_1081, case8MRow_1082, case8MRow_1083, case8MRow_1084, case8MRow_1085, case8MRow_1086, case8MRow_1087, case8MRow_1088,
  case8MRow_1089, case8MRow_1090, case8MRow_1091, case8MRow_1092, case8MRow_1093, case8MRow_1094, case8MRow_1095, case8MRow_1096,
  case8MRow_1097, case8MRow_1098, case8MRow_1099, case8MRow_1100, case8MRow_1101, case8MRow_1102, case8MRow_1103, case8MRow_1104,
  case8MRow_1105, case8MRow_1106, case8MRow_1107, case8MRow_1108, case8MRow_1109, case8MRow_1110, case8MRow_1111, case8MRow_1112,
  case8MRow_1113, case8MRow_1114, case8MRow_1115, case8MRow_1116, case8MRow_1117, case8MRow_1118, case8MRow_1119, case8MRow_1120,
  case8MRow_1121, case8MRow_1122, case8MRow_1123, case8MRow_1124, case8MRow_1125, case8MRow_1126, case8MRow_1127, case8MRow_1128
]
theorem case8MRows_23_len : case8MRows_23.length = 48 := by simp only [case8MRows_23, List.length_cons, List.length_nil]

theorem case8NBound_c23 (i : ℕ) (h1 : 1081 ≤ i) (h2 : i < 1129) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1105
    (Packed53.rangeSplit 1093
      (Packed53.rangeSplit 1087
        (Packed53.rangeSplit 1084
          (Packed53.rangeSplit 1082
            (Packed53.rangeOne case8NBound_1081_ok)
            (Packed53.rangeSplit 1083
              (Packed53.rangeOne case8NBound_1082_ok)
              (Packed53.rangeOne case8NBound_1083_ok)))
          (Packed53.rangeSplit 1085
            (Packed53.rangeOne case8NBound_1084_ok)
            (Packed53.rangeSplit 1086
              (Packed53.rangeOne case8NBound_1085_ok)
              (Packed53.rangeOne case8NBound_1086_ok))))
        (Packed53.rangeSplit 1090
          (Packed53.rangeSplit 1088
            (Packed53.rangeOne case8NBound_1087_ok)
            (Packed53.rangeSplit 1089
              (Packed53.rangeOne case8NBound_1088_ok)
              (Packed53.rangeOne case8NBound_1089_ok)))
          (Packed53.rangeSplit 1091
            (Packed53.rangeOne case8NBound_1090_ok)
            (Packed53.rangeSplit 1092
              (Packed53.rangeOne case8NBound_1091_ok)
              (Packed53.rangeOne case8NBound_1092_ok)))))
      (Packed53.rangeSplit 1099
        (Packed53.rangeSplit 1096
          (Packed53.rangeSplit 1094
            (Packed53.rangeOne case8NBound_1093_ok)
            (Packed53.rangeSplit 1095
              (Packed53.rangeOne case8NBound_1094_ok)
              (Packed53.rangeOne case8NBound_1095_ok)))
          (Packed53.rangeSplit 1097
            (Packed53.rangeOne case8NBound_1096_ok)
            (Packed53.rangeSplit 1098
              (Packed53.rangeOne case8NBound_1097_ok)
              (Packed53.rangeOne case8NBound_1098_ok))))
        (Packed53.rangeSplit 1102
          (Packed53.rangeSplit 1100
            (Packed53.rangeOne case8NBound_1099_ok)
            (Packed53.rangeSplit 1101
              (Packed53.rangeOne case8NBound_1100_ok)
              (Packed53.rangeOne case8NBound_1101_ok)))
          (Packed53.rangeSplit 1103
            (Packed53.rangeOne case8NBound_1102_ok)
            (Packed53.rangeSplit 1104
              (Packed53.rangeOne case8NBound_1103_ok)
              (Packed53.rangeOne case8NBound_1104_ok))))))
    (Packed53.rangeSplit 1117
      (Packed53.rangeSplit 1111
        (Packed53.rangeSplit 1108
          (Packed53.rangeSplit 1106
            (Packed53.rangeOne case8NBound_1105_ok)
            (Packed53.rangeSplit 1107
              (Packed53.rangeOne case8NBound_1106_ok)
              (Packed53.rangeOne case8NBound_1107_ok)))
          (Packed53.rangeSplit 1109
            (Packed53.rangeOne case8NBound_1108_ok)
            (Packed53.rangeSplit 1110
              (Packed53.rangeOne case8NBound_1109_ok)
              (Packed53.rangeOne case8NBound_1110_ok))))
        (Packed53.rangeSplit 1114
          (Packed53.rangeSplit 1112
            (Packed53.rangeOne case8NBound_1111_ok)
            (Packed53.rangeSplit 1113
              (Packed53.rangeOne case8NBound_1112_ok)
              (Packed53.rangeOne case8NBound_1113_ok)))
          (Packed53.rangeSplit 1115
            (Packed53.rangeOne case8NBound_1114_ok)
            (Packed53.rangeSplit 1116
              (Packed53.rangeOne case8NBound_1115_ok)
              (Packed53.rangeOne case8NBound_1116_ok)))))
      (Packed53.rangeSplit 1123
        (Packed53.rangeSplit 1120
          (Packed53.rangeSplit 1118
            (Packed53.rangeOne case8NBound_1117_ok)
            (Packed53.rangeSplit 1119
              (Packed53.rangeOne case8NBound_1118_ok)
              (Packed53.rangeOne case8NBound_1119_ok)))
          (Packed53.rangeSplit 1121
            (Packed53.rangeOne case8NBound_1120_ok)
            (Packed53.rangeSplit 1122
              (Packed53.rangeOne case8NBound_1121_ok)
              (Packed53.rangeOne case8NBound_1122_ok))))
        (Packed53.rangeSplit 1126
          (Packed53.rangeSplit 1124
            (Packed53.rangeOne case8NBound_1123_ok)
            (Packed53.rangeSplit 1125
              (Packed53.rangeOne case8NBound_1124_ok)
              (Packed53.rangeOne case8NBound_1125_ok)))
          (Packed53.rangeSplit 1127
            (Packed53.rangeOne case8NBound_1126_ok)
            (Packed53.rangeSplit 1128
              (Packed53.rangeOne case8NBound_1127_ok)
              (Packed53.rangeOne case8NBound_1128_ok)))))))

theorem case8MRow_bind_c23 (i : ℕ) (h1 : 1081 ≤ i) (h2 : i < 1129) :
    case8MRows_23.getD (i - 1081) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1105
    (Packed53.rangeSplit 1093
      (Packed53.rangeSplit 1087
        (Packed53.rangeSplit 1084
          (Packed53.rangeSplit 1082
            (Packed53.rangeOne case8MRow_1081_bind)
            (Packed53.rangeSplit 1083
              (Packed53.rangeOne case8MRow_1082_bind)
              (Packed53.rangeOne case8MRow_1083_bind)))
          (Packed53.rangeSplit 1085
            (Packed53.rangeOne case8MRow_1084_bind)
            (Packed53.rangeSplit 1086
              (Packed53.rangeOne case8MRow_1085_bind)
              (Packed53.rangeOne case8MRow_1086_bind))))
        (Packed53.rangeSplit 1090
          (Packed53.rangeSplit 1088
            (Packed53.rangeOne case8MRow_1087_bind)
            (Packed53.rangeSplit 1089
              (Packed53.rangeOne case8MRow_1088_bind)
              (Packed53.rangeOne case8MRow_1089_bind)))
          (Packed53.rangeSplit 1091
            (Packed53.rangeOne case8MRow_1090_bind)
            (Packed53.rangeSplit 1092
              (Packed53.rangeOne case8MRow_1091_bind)
              (Packed53.rangeOne case8MRow_1092_bind)))))
      (Packed53.rangeSplit 1099
        (Packed53.rangeSplit 1096
          (Packed53.rangeSplit 1094
            (Packed53.rangeOne case8MRow_1093_bind)
            (Packed53.rangeSplit 1095
              (Packed53.rangeOne case8MRow_1094_bind)
              (Packed53.rangeOne case8MRow_1095_bind)))
          (Packed53.rangeSplit 1097
            (Packed53.rangeOne case8MRow_1096_bind)
            (Packed53.rangeSplit 1098
              (Packed53.rangeOne case8MRow_1097_bind)
              (Packed53.rangeOne case8MRow_1098_bind))))
        (Packed53.rangeSplit 1102
          (Packed53.rangeSplit 1100
            (Packed53.rangeOne case8MRow_1099_bind)
            (Packed53.rangeSplit 1101
              (Packed53.rangeOne case8MRow_1100_bind)
              (Packed53.rangeOne case8MRow_1101_bind)))
          (Packed53.rangeSplit 1103
            (Packed53.rangeOne case8MRow_1102_bind)
            (Packed53.rangeSplit 1104
              (Packed53.rangeOne case8MRow_1103_bind)
              (Packed53.rangeOne case8MRow_1104_bind))))))
    (Packed53.rangeSplit 1117
      (Packed53.rangeSplit 1111
        (Packed53.rangeSplit 1108
          (Packed53.rangeSplit 1106
            (Packed53.rangeOne case8MRow_1105_bind)
            (Packed53.rangeSplit 1107
              (Packed53.rangeOne case8MRow_1106_bind)
              (Packed53.rangeOne case8MRow_1107_bind)))
          (Packed53.rangeSplit 1109
            (Packed53.rangeOne case8MRow_1108_bind)
            (Packed53.rangeSplit 1110
              (Packed53.rangeOne case8MRow_1109_bind)
              (Packed53.rangeOne case8MRow_1110_bind))))
        (Packed53.rangeSplit 1114
          (Packed53.rangeSplit 1112
            (Packed53.rangeOne case8MRow_1111_bind)
            (Packed53.rangeSplit 1113
              (Packed53.rangeOne case8MRow_1112_bind)
              (Packed53.rangeOne case8MRow_1113_bind)))
          (Packed53.rangeSplit 1115
            (Packed53.rangeOne case8MRow_1114_bind)
            (Packed53.rangeSplit 1116
              (Packed53.rangeOne case8MRow_1115_bind)
              (Packed53.rangeOne case8MRow_1116_bind)))))
      (Packed53.rangeSplit 1123
        (Packed53.rangeSplit 1120
          (Packed53.rangeSplit 1118
            (Packed53.rangeOne case8MRow_1117_bind)
            (Packed53.rangeSplit 1119
              (Packed53.rangeOne case8MRow_1118_bind)
              (Packed53.rangeOne case8MRow_1119_bind)))
          (Packed53.rangeSplit 1121
            (Packed53.rangeOne case8MRow_1120_bind)
            (Packed53.rangeSplit 1122
              (Packed53.rangeOne case8MRow_1121_bind)
              (Packed53.rangeOne case8MRow_1122_bind))))
        (Packed53.rangeSplit 1126
          (Packed53.rangeSplit 1124
            (Packed53.rangeOne case8MRow_1123_bind)
            (Packed53.rangeSplit 1125
              (Packed53.rangeOne case8MRow_1124_bind)
              (Packed53.rangeOne case8MRow_1125_bind)))
          (Packed53.rangeSplit 1127
            (Packed53.rangeOne case8MRow_1126_bind)
            (Packed53.rangeSplit 1128
              (Packed53.rangeOne case8MRow_1127_bind)
              (Packed53.rangeOne case8MRow_1128_bind)))))))

theorem case8Row_ok_c23 (i : ℕ) (h1 : 1081 ≤ i) (h2 : i < 1129) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MRows_23.getD (i - 1081) []) case8NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1105
    (Packed53.rangeSplit 1093
      (Packed53.rangeSplit 1087
        (Packed53.rangeSplit 1084
          (Packed53.rangeSplit 1082
            (Packed53.rangeOne case8Row_1081_ok)
            (Packed53.rangeSplit 1083
              (Packed53.rangeOne case8Row_1082_ok)
              (Packed53.rangeOne case8Row_1083_ok)))
          (Packed53.rangeSplit 1085
            (Packed53.rangeOne case8Row_1084_ok)
            (Packed53.rangeSplit 1086
              (Packed53.rangeOne case8Row_1085_ok)
              (Packed53.rangeOne case8Row_1086_ok))))
        (Packed53.rangeSplit 1090
          (Packed53.rangeSplit 1088
            (Packed53.rangeOne case8Row_1087_ok)
            (Packed53.rangeSplit 1089
              (Packed53.rangeOne case8Row_1088_ok)
              (Packed53.rangeOne case8Row_1089_ok)))
          (Packed53.rangeSplit 1091
            (Packed53.rangeOne case8Row_1090_ok)
            (Packed53.rangeSplit 1092
              (Packed53.rangeOne case8Row_1091_ok)
              (Packed53.rangeOne case8Row_1092_ok)))))
      (Packed53.rangeSplit 1099
        (Packed53.rangeSplit 1096
          (Packed53.rangeSplit 1094
            (Packed53.rangeOne case8Row_1093_ok)
            (Packed53.rangeSplit 1095
              (Packed53.rangeOne case8Row_1094_ok)
              (Packed53.rangeOne case8Row_1095_ok)))
          (Packed53.rangeSplit 1097
            (Packed53.rangeOne case8Row_1096_ok)
            (Packed53.rangeSplit 1098
              (Packed53.rangeOne case8Row_1097_ok)
              (Packed53.rangeOne case8Row_1098_ok))))
        (Packed53.rangeSplit 1102
          (Packed53.rangeSplit 1100
            (Packed53.rangeOne case8Row_1099_ok)
            (Packed53.rangeSplit 1101
              (Packed53.rangeOne case8Row_1100_ok)
              (Packed53.rangeOne case8Row_1101_ok)))
          (Packed53.rangeSplit 1103
            (Packed53.rangeOne case8Row_1102_ok)
            (Packed53.rangeSplit 1104
              (Packed53.rangeOne case8Row_1103_ok)
              (Packed53.rangeOne case8Row_1104_ok))))))
    (Packed53.rangeSplit 1117
      (Packed53.rangeSplit 1111
        (Packed53.rangeSplit 1108
          (Packed53.rangeSplit 1106
            (Packed53.rangeOne case8Row_1105_ok)
            (Packed53.rangeSplit 1107
              (Packed53.rangeOne case8Row_1106_ok)
              (Packed53.rangeOne case8Row_1107_ok)))
          (Packed53.rangeSplit 1109
            (Packed53.rangeOne case8Row_1108_ok)
            (Packed53.rangeSplit 1110
              (Packed53.rangeOne case8Row_1109_ok)
              (Packed53.rangeOne case8Row_1110_ok))))
        (Packed53.rangeSplit 1114
          (Packed53.rangeSplit 1112
            (Packed53.rangeOne case8Row_1111_ok)
            (Packed53.rangeSplit 1113
              (Packed53.rangeOne case8Row_1112_ok)
              (Packed53.rangeOne case8Row_1113_ok)))
          (Packed53.rangeSplit 1115
            (Packed53.rangeOne case8Row_1114_ok)
            (Packed53.rangeSplit 1116
              (Packed53.rangeOne case8Row_1115_ok)
              (Packed53.rangeOne case8Row_1116_ok)))))
      (Packed53.rangeSplit 1123
        (Packed53.rangeSplit 1120
          (Packed53.rangeSplit 1118
            (Packed53.rangeOne case8Row_1117_ok)
            (Packed53.rangeSplit 1119
              (Packed53.rangeOne case8Row_1118_ok)
              (Packed53.rangeOne case8Row_1119_ok)))
          (Packed53.rangeSplit 1121
            (Packed53.rangeOne case8Row_1120_ok)
            (Packed53.rangeSplit 1122
              (Packed53.rangeOne case8Row_1121_ok)
              (Packed53.rangeOne case8Row_1122_ok))))
        (Packed53.rangeSplit 1126
          (Packed53.rangeSplit 1124
            (Packed53.rangeOne case8Row_1123_ok)
            (Packed53.rangeSplit 1125
              (Packed53.rangeOne case8Row_1124_ok)
              (Packed53.rangeOne case8Row_1125_ok)))
          (Packed53.rangeSplit 1127
            (Packed53.rangeOne case8Row_1126_ok)
            (Packed53.rangeSplit 1128
              (Packed53.rangeOne case8Row_1127_ok)
              (Packed53.rangeOne case8Row_1128_ok)))))))

end Conjectures.Erdos.P931
