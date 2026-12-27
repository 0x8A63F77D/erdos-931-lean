module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1075 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1075 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1075_bind : case9MRow_1075 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1075 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1075_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1075 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1075_ok : checkLimbsB 32 4294967296 1009 1919 1075 0 (spComb 0 case9MRow_1075 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1076 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1076 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1076_bind : case9MRow_1076 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1076 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1076_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1076 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1076_ok : checkLimbsB 32 4294967296 1009 1919 1076 0 (spComb 0 case9MRow_1076 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1077 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1077 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1077_bind : case9MRow_1077 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1077 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1077_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1077 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1077_ok : checkLimbsB 32 4294967296 1009 1919 1077 0 (spComb 0 case9MRow_1077 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1078 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1078 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1078_bind : case9MRow_1078 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1078 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1078_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1078 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1078_ok : checkLimbsB 32 4294967296 1009 1919 1078 0 (spComb 0 case9MRow_1078 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1079 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1079 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1079_bind : case9MRow_1079 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1079 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1079_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1079 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1079_ok : checkLimbsB 32 4294967296 1009 1919 1079 0 (spComb 0 case9MRow_1079 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1080 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1080 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1080_bind : case9MRow_1080 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1080 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1080_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1080 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1080_ok : checkLimbsB 32 4294967296 1009 1919 1080 0 (spComb 0 case9MRow_1080 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1081 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1081 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1081_bind : case9MRow_1081 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1081 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1081_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1081 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1081_ok : checkLimbsB 32 4294967296 1009 1919 1081 0 (spComb 0 case9MRow_1081 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1082 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1082 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1082_bind : case9MRow_1082 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1082 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1082_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1082 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1082_ok : checkLimbsB 32 4294967296 1009 1919 1082 0 (spComb 0 case9MRow_1082 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1083 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1083 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1083_bind : case9MRow_1083 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1083 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1083_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1083 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1083_ok : checkLimbsB 32 4294967296 1009 1919 1083 0 (spComb 0 case9MRow_1083 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1084 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1084 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1084_bind : case9MRow_1084 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1084 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1084_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1084 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1084_ok : checkLimbsB 32 4294967296 1009 1919 1084 0 (spComb 0 case9MRow_1084 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1085 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1085 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1085_bind : case9MRow_1085 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1085 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1085_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1085 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1085_ok : checkLimbsB 32 4294967296 1009 1919 1085 0 (spComb 0 case9MRow_1085 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1086 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1086 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1086_bind : case9MRow_1086 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1086 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1086_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1086 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1086_ok : checkLimbsB 32 4294967296 1009 1919 1086 0 (spComb 0 case9MRow_1086 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1087 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1087 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1087_bind : case9MRow_1087 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1087 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1087_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1087 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1087_ok : checkLimbsB 32 4294967296 1009 1919 1087 0 (spComb 0 case9MRow_1087 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1088 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1088 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1088_bind : case9MRow_1088 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1088 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1088_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1088 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1088_ok : checkLimbsB 32 4294967296 1009 1919 1088 0 (spComb 0 case9MRow_1088 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1089 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1089 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1089_bind : case9MRow_1089 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1089 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1089_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1089 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1089_ok : checkLimbsB 32 4294967296 1009 1919 1089 0 (spComb 0 case9MRow_1089 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1090 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1090 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1090_bind : case9MRow_1090 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1090 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1090_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1090 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1090_ok : checkLimbsB 32 4294967296 1009 1919 1090 0 (spComb 0 case9MRow_1090 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1091 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1091 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1091_bind : case9MRow_1091 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1091 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1091_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1091 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1091_ok : checkLimbsB 32 4294967296 1009 1919 1091 0 (spComb 0 case9MRow_1091 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1092 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1092 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1092_bind : case9MRow_1092 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1092 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1092_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1092 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1092_ok : checkLimbsB 32 4294967296 1009 1919 1092 0 (spComb 0 case9MRow_1092 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1093 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1093 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1093_bind : case9MRow_1093 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1093 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1093_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1093 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1093_ok : checkLimbsB 32 4294967296 1009 1919 1093 0 (spComb 0 case9MRow_1093 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1094 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1094 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1094_bind : case9MRow_1094 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1094 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1094_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1094 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1094_ok : checkLimbsB 32 4294967296 1009 1919 1094 0 (spComb 0 case9MRow_1094 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1095 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1095 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1095_bind : case9MRow_1095 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1095 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1095_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1095 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1095_ok : checkLimbsB 32 4294967296 1009 1919 1095 0 (spComb 0 case9MRow_1095 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1096 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1096 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1096_bind : case9MRow_1096 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1096 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1096_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1096 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1096_ok : checkLimbsB 32 4294967296 1009 1919 1096 0 (spComb 0 case9MRow_1096 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1097 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1097 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1097_bind : case9MRow_1097 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1097 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1097_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1097 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1097_ok : checkLimbsB 32 4294967296 1009 1919 1097 0 (spComb 0 case9MRow_1097 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1098 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1098 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1098_bind : case9MRow_1098 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1098 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1098_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1098 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1098_ok : checkLimbsB 32 4294967296 1009 1919 1098 0 (spComb 0 case9MRow_1098 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
