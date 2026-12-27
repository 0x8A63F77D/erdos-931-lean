module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_1087 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1087 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1087_bind : case5MRow_1087 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1087 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1087_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1087 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1087_ok : checkLimbsB 32 4294967296 1009 1397 1087 0 (spComb 0 case5MRow_1087 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1088 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1088 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1088_bind : case5MRow_1088 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1088 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1088_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1088 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1088_ok : checkLimbsB 32 4294967296 1009 1397 1088 0 (spComb 0 case5MRow_1088 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1089 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1089 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1089_bind : case5MRow_1089 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1089 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1089_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1089 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1089_ok : checkLimbsB 32 4294967296 1009 1397 1089 0 (spComb 0 case5MRow_1089 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1090 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1090 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1090_bind : case5MRow_1090 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1090 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1090_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1090 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1090_ok : checkLimbsB 32 4294967296 1009 1397 1090 0 (spComb 0 case5MRow_1090 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1091 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1091 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1091_bind : case5MRow_1091 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1091 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1091_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1091 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1091_ok : checkLimbsB 32 4294967296 1009 1397 1091 0 (spComb 0 case5MRow_1091 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1092 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1092 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1092_bind : case5MRow_1092 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1092 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1092_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1092 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1092_ok : checkLimbsB 32 4294967296 1009 1397 1092 0 (spComb 0 case5MRow_1092 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1093 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1093 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1093_bind : case5MRow_1093 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1093 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1093_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1093 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1093_ok : checkLimbsB 32 4294967296 1009 1397 1093 0 (spComb 0 case5MRow_1093 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1094 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1094 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1094_bind : case5MRow_1094 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1094 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1094_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1094 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1094_ok : checkLimbsB 32 4294967296 1009 1397 1094 0 (spComb 0 case5MRow_1094 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1095 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1095 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1095_bind : case5MRow_1095 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1095 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1095_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1095 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1095_ok : checkLimbsB 32 4294967296 1009 1397 1095 0 (spComb 0 case5MRow_1095 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1096 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1096 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1096_bind : case5MRow_1096 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1096 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1096_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1096 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1096_ok : checkLimbsB 32 4294967296 1009 1397 1096 0 (spComb 0 case5MRow_1096 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1097 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1097 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1097_bind : case5MRow_1097 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1097 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1097_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1097 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1097_ok : checkLimbsB 32 4294967296 1009 1397 1097 0 (spComb 0 case5MRow_1097 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1098 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1098 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1098_bind : case5MRow_1098 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1098 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1098_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1098 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1098_ok : checkLimbsB 32 4294967296 1009 1397 1098 0 (spComb 0 case5MRow_1098 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1099 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1099 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1099_bind : case5MRow_1099 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1099 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1099_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1099 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1099_ok : checkLimbsB 32 4294967296 1009 1397 1099 0 (spComb 0 case5MRow_1099 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1100 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1100_bind : case5MRow_1100 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1100_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1100 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1100_ok : checkLimbsB 32 4294967296 1009 1397 1100 0 (spComb 0 case5MRow_1100 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1101 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1101_bind : case5MRow_1101 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1101_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1101 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1101_ok : checkLimbsB 32 4294967296 1009 1397 1101 0 (spComb 0 case5MRow_1101 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1102 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1102_bind : case5MRow_1102 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1102_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1102 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1102_ok : checkLimbsB 32 4294967296 1009 1397 1102 0 (spComb 0 case5MRow_1102 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1103 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1103_bind : case5MRow_1103 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1103_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1103 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1103_ok : checkLimbsB 32 4294967296 1009 1397 1103 0 (spComb 0 case5MRow_1103 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1104 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1104_bind : case5MRow_1104 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1104_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1104 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1104_ok : checkLimbsB 32 4294967296 1009 1397 1104 0 (spComb 0 case5MRow_1104 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1105 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1105_bind : case5MRow_1105 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1105_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1105 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1105_ok : checkLimbsB 32 4294967296 1009 1397 1105 0 (spComb 0 case5MRow_1105 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1106 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1106_bind : case5MRow_1106 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1106_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1106 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1106_ok : checkLimbsB 32 4294967296 1009 1397 1106 0 (spComb 0 case5MRow_1106 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1107 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1107_bind : case5MRow_1107 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1107_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1107 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1107_ok : checkLimbsB 32 4294967296 1009 1397 1107 0 (spComb 0 case5MRow_1107 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1108 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1108_bind : case5MRow_1108 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1108_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1108 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1108_ok : checkLimbsB 32 4294967296 1009 1397 1108 0 (spComb 0 case5MRow_1108 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1109 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1109_bind : case5MRow_1109 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1109_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1109 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1109_ok : checkLimbsB 32 4294967296 1009 1397 1109 0 (spComb 0 case5MRow_1109 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1110 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1110_bind : case5MRow_1110 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1110_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1110 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1110_ok : checkLimbsB 32 4294967296 1009 1397 1110 0 (spComb 0 case5MRow_1110 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1111 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1111_bind : case5MRow_1111 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1111_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1111 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1111_ok : checkLimbsB 32 4294967296 1009 1397 1111 0 (spComb 0 case5MRow_1111 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1112 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1112_bind : case5MRow_1112 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1112_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1112 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1112_ok : checkLimbsB 32 4294967296 1009 1397 1112 0 (spComb 0 case5MRow_1112 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1113 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1113_bind : case5MRow_1113 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1113_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1113 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1113_ok : checkLimbsB 32 4294967296 1009 1397 1113 0 (spComb 0 case5MRow_1113 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1114 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1114_bind : case5MRow_1114 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1114_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1114 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1114_ok : checkLimbsB 32 4294967296 1009 1397 1114 0 (spComb 0 case5MRow_1114 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1115 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1115_bind : case5MRow_1115 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1115_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1115 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1115_ok : checkLimbsB 32 4294967296 1009 1397 1115 0 (spComb 0 case5MRow_1115 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1116 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1116_bind : case5MRow_1116 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1116_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1116 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1116_ok : checkLimbsB 32 4294967296 1009 1397 1116 0 (spComb 0 case5MRow_1116 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1117 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1117_bind : case5MRow_1117 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1117_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1117 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1117_ok : checkLimbsB 32 4294967296 1009 1397 1117 0 (spComb 0 case5MRow_1117 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1118 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1118_bind : case5MRow_1118 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1118_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1118 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1118_ok : checkLimbsB 32 4294967296 1009 1397 1118 0 (spComb 0 case5MRow_1118 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1119 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1119_bind : case5MRow_1119 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1119_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1119 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1119_ok : checkLimbsB 32 4294967296 1009 1397 1119 0 (spComb 0 case5MRow_1119 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1120 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1120_bind : case5MRow_1120 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1120_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1120 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1120_ok : checkLimbsB 32 4294967296 1009 1397 1120 0 (spComb 0 case5MRow_1120 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1121 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1121_bind : case5MRow_1121 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1121_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1121 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1121_ok : checkLimbsB 32 4294967296 1009 1397 1121 0 (spComb 0 case5MRow_1121 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1122 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1122_bind : case5MRow_1122 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1122_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1122 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1122_ok : checkLimbsB 32 4294967296 1009 1397 1122 0 (spComb 0 case5MRow_1122 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1123 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1123_bind : case5MRow_1123 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1123_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1123 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1123_ok : checkLimbsB 32 4294967296 1009 1397 1123 0 (spComb 0 case5MRow_1123 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1124 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1124_bind : case5MRow_1124 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1124_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1124 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1124_ok : checkLimbsB 32 4294967296 1009 1397 1124 0 (spComb 0 case5MRow_1124 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1125 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1125_bind : case5MRow_1125 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1125_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1125 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1125_ok : checkLimbsB 32 4294967296 1009 1397 1125 0 (spComb 0 case5MRow_1125 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1126 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1126_bind : case5MRow_1126 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1126_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1126 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1126_ok : checkLimbsB 32 4294967296 1009 1397 1126 0 (spComb 0 case5MRow_1126 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1127 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1127_bind : case5MRow_1127 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1127_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1127 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1127_ok : checkLimbsB 32 4294967296 1009 1397 1127 0 (spComb 0 case5MRow_1127 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1128 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1128_bind : case5MRow_1128 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1128_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1128 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1128_ok : checkLimbsB 32 4294967296 1009 1397 1128 0 (spComb 0 case5MRow_1128 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1129 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1129 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1129_bind : case5MRow_1129 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1129 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1129_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1129 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1129_ok : checkLimbsB 32 4294967296 1009 1397 1129 0 (spComb 0 case5MRow_1129 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1130 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1130 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1130_bind : case5MRow_1130 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1130 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1130_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1130 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1130_ok : checkLimbsB 32 4294967296 1009 1397 1130 0 (spComb 0 case5MRow_1130 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1131 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1131 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1131_bind : case5MRow_1131 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1131 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1131_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1131 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1131_ok : checkLimbsB 32 4294967296 1009 1397 1131 0 (spComb 0 case5MRow_1131 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1132 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1132 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1132_bind : case5MRow_1132 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1132 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1132_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1132 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1132_ok : checkLimbsB 32 4294967296 1009 1397 1132 0 (spComb 0 case5MRow_1132 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1133 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1133 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1133_bind : case5MRow_1133 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1133 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1133_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1133 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1133_ok : checkLimbsB 32 4294967296 1009 1397 1133 0 (spComb 0 case5MRow_1133 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1134 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1134 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1134_bind : case5MRow_1134 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1134 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1134_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1134 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1134_ok : checkLimbsB 32 4294967296 1009 1397 1134 0 (spComb 0 case5MRow_1134 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1135 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1135_bind : case5MRow_1135 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1135_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1135 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1135_ok : checkLimbsB 32 4294967296 1009 1397 1135 0 (spComb 0 case5MRow_1135 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_24 : List (List ℕ) := [
  case5MRow_1087, case5MRow_1088, case5MRow_1089, case5MRow_1090, case5MRow_1091, case5MRow_1092, case5MRow_1093, case5MRow_1094,
  case5MRow_1095, case5MRow_1096, case5MRow_1097, case5MRow_1098, case5MRow_1099, case5MRow_1100, case5MRow_1101, case5MRow_1102,
  case5MRow_1103, case5MRow_1104, case5MRow_1105, case5MRow_1106, case5MRow_1107, case5MRow_1108, case5MRow_1109, case5MRow_1110,
  case5MRow_1111, case5MRow_1112, case5MRow_1113, case5MRow_1114, case5MRow_1115, case5MRow_1116, case5MRow_1117, case5MRow_1118,
  case5MRow_1119, case5MRow_1120, case5MRow_1121, case5MRow_1122, case5MRow_1123, case5MRow_1124, case5MRow_1125, case5MRow_1126,
  case5MRow_1127, case5MRow_1128, case5MRow_1129, case5MRow_1130, case5MRow_1131, case5MRow_1132, case5MRow_1133, case5MRow_1134,
  case5MRow_1135
]
theorem case5MRows_24_len : case5MRows_24.length = 49 := by simp only [case5MRows_24, List.length_cons, List.length_nil]

theorem case5NBound_c24 (i : ℕ) (h1 : 1087 ≤ i) (h2 : i < 1136) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1111
    (Packed53.rangeSplit 1099
      (Packed53.rangeSplit 1093
        (Packed53.rangeSplit 1090
          (Packed53.rangeSplit 1088
            (Packed53.rangeOne case5NBound_1087_ok)
            (Packed53.rangeSplit 1089
              (Packed53.rangeOne case5NBound_1088_ok)
              (Packed53.rangeOne case5NBound_1089_ok)))
          (Packed53.rangeSplit 1091
            (Packed53.rangeOne case5NBound_1090_ok)
            (Packed53.rangeSplit 1092
              (Packed53.rangeOne case5NBound_1091_ok)
              (Packed53.rangeOne case5NBound_1092_ok))))
        (Packed53.rangeSplit 1096
          (Packed53.rangeSplit 1094
            (Packed53.rangeOne case5NBound_1093_ok)
            (Packed53.rangeSplit 1095
              (Packed53.rangeOne case5NBound_1094_ok)
              (Packed53.rangeOne case5NBound_1095_ok)))
          (Packed53.rangeSplit 1097
            (Packed53.rangeOne case5NBound_1096_ok)
            (Packed53.rangeSplit 1098
              (Packed53.rangeOne case5NBound_1097_ok)
              (Packed53.rangeOne case5NBound_1098_ok)))))
      (Packed53.rangeSplit 1105
        (Packed53.rangeSplit 1102
          (Packed53.rangeSplit 1100
            (Packed53.rangeOne case5NBound_1099_ok)
            (Packed53.rangeSplit 1101
              (Packed53.rangeOne case5NBound_1100_ok)
              (Packed53.rangeOne case5NBound_1101_ok)))
          (Packed53.rangeSplit 1103
            (Packed53.rangeOne case5NBound_1102_ok)
            (Packed53.rangeSplit 1104
              (Packed53.rangeOne case5NBound_1103_ok)
              (Packed53.rangeOne case5NBound_1104_ok))))
        (Packed53.rangeSplit 1108
          (Packed53.rangeSplit 1106
            (Packed53.rangeOne case5NBound_1105_ok)
            (Packed53.rangeSplit 1107
              (Packed53.rangeOne case5NBound_1106_ok)
              (Packed53.rangeOne case5NBound_1107_ok)))
          (Packed53.rangeSplit 1109
            (Packed53.rangeOne case5NBound_1108_ok)
            (Packed53.rangeSplit 1110
              (Packed53.rangeOne case5NBound_1109_ok)
              (Packed53.rangeOne case5NBound_1110_ok))))))
    (Packed53.rangeSplit 1123
      (Packed53.rangeSplit 1117
        (Packed53.rangeSplit 1114
          (Packed53.rangeSplit 1112
            (Packed53.rangeOne case5NBound_1111_ok)
            (Packed53.rangeSplit 1113
              (Packed53.rangeOne case5NBound_1112_ok)
              (Packed53.rangeOne case5NBound_1113_ok)))
          (Packed53.rangeSplit 1115
            (Packed53.rangeOne case5NBound_1114_ok)
            (Packed53.rangeSplit 1116
              (Packed53.rangeOne case5NBound_1115_ok)
              (Packed53.rangeOne case5NBound_1116_ok))))
        (Packed53.rangeSplit 1120
          (Packed53.rangeSplit 1118
            (Packed53.rangeOne case5NBound_1117_ok)
            (Packed53.rangeSplit 1119
              (Packed53.rangeOne case5NBound_1118_ok)
              (Packed53.rangeOne case5NBound_1119_ok)))
          (Packed53.rangeSplit 1121
            (Packed53.rangeOne case5NBound_1120_ok)
            (Packed53.rangeSplit 1122
              (Packed53.rangeOne case5NBound_1121_ok)
              (Packed53.rangeOne case5NBound_1122_ok)))))
      (Packed53.rangeSplit 1129
        (Packed53.rangeSplit 1126
          (Packed53.rangeSplit 1124
            (Packed53.rangeOne case5NBound_1123_ok)
            (Packed53.rangeSplit 1125
              (Packed53.rangeOne case5NBound_1124_ok)
              (Packed53.rangeOne case5NBound_1125_ok)))
          (Packed53.rangeSplit 1127
            (Packed53.rangeOne case5NBound_1126_ok)
            (Packed53.rangeSplit 1128
              (Packed53.rangeOne case5NBound_1127_ok)
              (Packed53.rangeOne case5NBound_1128_ok))))
        (Packed53.rangeSplit 1132
          (Packed53.rangeSplit 1130
            (Packed53.rangeOne case5NBound_1129_ok)
            (Packed53.rangeSplit 1131
              (Packed53.rangeOne case5NBound_1130_ok)
              (Packed53.rangeOne case5NBound_1131_ok)))
          (Packed53.rangeSplit 1134
            (Packed53.rangeSplit 1133
              (Packed53.rangeOne case5NBound_1132_ok)
              (Packed53.rangeOne case5NBound_1133_ok))
            (Packed53.rangeSplit 1135
              (Packed53.rangeOne case5NBound_1134_ok)
              (Packed53.rangeOne case5NBound_1135_ok)))))))

theorem case5MRow_bind_c24 (i : ℕ) (h1 : 1087 ≤ i) (h2 : i < 1136) :
    case5MRows_24.getD (i - 1087) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1111
    (Packed53.rangeSplit 1099
      (Packed53.rangeSplit 1093
        (Packed53.rangeSplit 1090
          (Packed53.rangeSplit 1088
            (Packed53.rangeOne case5MRow_1087_bind)
            (Packed53.rangeSplit 1089
              (Packed53.rangeOne case5MRow_1088_bind)
              (Packed53.rangeOne case5MRow_1089_bind)))
          (Packed53.rangeSplit 1091
            (Packed53.rangeOne case5MRow_1090_bind)
            (Packed53.rangeSplit 1092
              (Packed53.rangeOne case5MRow_1091_bind)
              (Packed53.rangeOne case5MRow_1092_bind))))
        (Packed53.rangeSplit 1096
          (Packed53.rangeSplit 1094
            (Packed53.rangeOne case5MRow_1093_bind)
            (Packed53.rangeSplit 1095
              (Packed53.rangeOne case5MRow_1094_bind)
              (Packed53.rangeOne case5MRow_1095_bind)))
          (Packed53.rangeSplit 1097
            (Packed53.rangeOne case5MRow_1096_bind)
            (Packed53.rangeSplit 1098
              (Packed53.rangeOne case5MRow_1097_bind)
              (Packed53.rangeOne case5MRow_1098_bind)))))
      (Packed53.rangeSplit 1105
        (Packed53.rangeSplit 1102
          (Packed53.rangeSplit 1100
            (Packed53.rangeOne case5MRow_1099_bind)
            (Packed53.rangeSplit 1101
              (Packed53.rangeOne case5MRow_1100_bind)
              (Packed53.rangeOne case5MRow_1101_bind)))
          (Packed53.rangeSplit 1103
            (Packed53.rangeOne case5MRow_1102_bind)
            (Packed53.rangeSplit 1104
              (Packed53.rangeOne case5MRow_1103_bind)
              (Packed53.rangeOne case5MRow_1104_bind))))
        (Packed53.rangeSplit 1108
          (Packed53.rangeSplit 1106
            (Packed53.rangeOne case5MRow_1105_bind)
            (Packed53.rangeSplit 1107
              (Packed53.rangeOne case5MRow_1106_bind)
              (Packed53.rangeOne case5MRow_1107_bind)))
          (Packed53.rangeSplit 1109
            (Packed53.rangeOne case5MRow_1108_bind)
            (Packed53.rangeSplit 1110
              (Packed53.rangeOne case5MRow_1109_bind)
              (Packed53.rangeOne case5MRow_1110_bind))))))
    (Packed53.rangeSplit 1123
      (Packed53.rangeSplit 1117
        (Packed53.rangeSplit 1114
          (Packed53.rangeSplit 1112
            (Packed53.rangeOne case5MRow_1111_bind)
            (Packed53.rangeSplit 1113
              (Packed53.rangeOne case5MRow_1112_bind)
              (Packed53.rangeOne case5MRow_1113_bind)))
          (Packed53.rangeSplit 1115
            (Packed53.rangeOne case5MRow_1114_bind)
            (Packed53.rangeSplit 1116
              (Packed53.rangeOne case5MRow_1115_bind)
              (Packed53.rangeOne case5MRow_1116_bind))))
        (Packed53.rangeSplit 1120
          (Packed53.rangeSplit 1118
            (Packed53.rangeOne case5MRow_1117_bind)
            (Packed53.rangeSplit 1119
              (Packed53.rangeOne case5MRow_1118_bind)
              (Packed53.rangeOne case5MRow_1119_bind)))
          (Packed53.rangeSplit 1121
            (Packed53.rangeOne case5MRow_1120_bind)
            (Packed53.rangeSplit 1122
              (Packed53.rangeOne case5MRow_1121_bind)
              (Packed53.rangeOne case5MRow_1122_bind)))))
      (Packed53.rangeSplit 1129
        (Packed53.rangeSplit 1126
          (Packed53.rangeSplit 1124
            (Packed53.rangeOne case5MRow_1123_bind)
            (Packed53.rangeSplit 1125
              (Packed53.rangeOne case5MRow_1124_bind)
              (Packed53.rangeOne case5MRow_1125_bind)))
          (Packed53.rangeSplit 1127
            (Packed53.rangeOne case5MRow_1126_bind)
            (Packed53.rangeSplit 1128
              (Packed53.rangeOne case5MRow_1127_bind)
              (Packed53.rangeOne case5MRow_1128_bind))))
        (Packed53.rangeSplit 1132
          (Packed53.rangeSplit 1130
            (Packed53.rangeOne case5MRow_1129_bind)
            (Packed53.rangeSplit 1131
              (Packed53.rangeOne case5MRow_1130_bind)
              (Packed53.rangeOne case5MRow_1131_bind)))
          (Packed53.rangeSplit 1134
            (Packed53.rangeSplit 1133
              (Packed53.rangeOne case5MRow_1132_bind)
              (Packed53.rangeOne case5MRow_1133_bind))
            (Packed53.rangeSplit 1135
              (Packed53.rangeOne case5MRow_1134_bind)
              (Packed53.rangeOne case5MRow_1135_bind)))))))

theorem case5Row_ok_c24 (i : ℕ) (h1 : 1087 ≤ i) (h2 : i < 1136) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_24.getD (i - 1087) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1111
    (Packed53.rangeSplit 1099
      (Packed53.rangeSplit 1093
        (Packed53.rangeSplit 1090
          (Packed53.rangeSplit 1088
            (Packed53.rangeOne case5Row_1087_ok)
            (Packed53.rangeSplit 1089
              (Packed53.rangeOne case5Row_1088_ok)
              (Packed53.rangeOne case5Row_1089_ok)))
          (Packed53.rangeSplit 1091
            (Packed53.rangeOne case5Row_1090_ok)
            (Packed53.rangeSplit 1092
              (Packed53.rangeOne case5Row_1091_ok)
              (Packed53.rangeOne case5Row_1092_ok))))
        (Packed53.rangeSplit 1096
          (Packed53.rangeSplit 1094
            (Packed53.rangeOne case5Row_1093_ok)
            (Packed53.rangeSplit 1095
              (Packed53.rangeOne case5Row_1094_ok)
              (Packed53.rangeOne case5Row_1095_ok)))
          (Packed53.rangeSplit 1097
            (Packed53.rangeOne case5Row_1096_ok)
            (Packed53.rangeSplit 1098
              (Packed53.rangeOne case5Row_1097_ok)
              (Packed53.rangeOne case5Row_1098_ok)))))
      (Packed53.rangeSplit 1105
        (Packed53.rangeSplit 1102
          (Packed53.rangeSplit 1100
            (Packed53.rangeOne case5Row_1099_ok)
            (Packed53.rangeSplit 1101
              (Packed53.rangeOne case5Row_1100_ok)
              (Packed53.rangeOne case5Row_1101_ok)))
          (Packed53.rangeSplit 1103
            (Packed53.rangeOne case5Row_1102_ok)
            (Packed53.rangeSplit 1104
              (Packed53.rangeOne case5Row_1103_ok)
              (Packed53.rangeOne case5Row_1104_ok))))
        (Packed53.rangeSplit 1108
          (Packed53.rangeSplit 1106
            (Packed53.rangeOne case5Row_1105_ok)
            (Packed53.rangeSplit 1107
              (Packed53.rangeOne case5Row_1106_ok)
              (Packed53.rangeOne case5Row_1107_ok)))
          (Packed53.rangeSplit 1109
            (Packed53.rangeOne case5Row_1108_ok)
            (Packed53.rangeSplit 1110
              (Packed53.rangeOne case5Row_1109_ok)
              (Packed53.rangeOne case5Row_1110_ok))))))
    (Packed53.rangeSplit 1123
      (Packed53.rangeSplit 1117
        (Packed53.rangeSplit 1114
          (Packed53.rangeSplit 1112
            (Packed53.rangeOne case5Row_1111_ok)
            (Packed53.rangeSplit 1113
              (Packed53.rangeOne case5Row_1112_ok)
              (Packed53.rangeOne case5Row_1113_ok)))
          (Packed53.rangeSplit 1115
            (Packed53.rangeOne case5Row_1114_ok)
            (Packed53.rangeSplit 1116
              (Packed53.rangeOne case5Row_1115_ok)
              (Packed53.rangeOne case5Row_1116_ok))))
        (Packed53.rangeSplit 1120
          (Packed53.rangeSplit 1118
            (Packed53.rangeOne case5Row_1117_ok)
            (Packed53.rangeSplit 1119
              (Packed53.rangeOne case5Row_1118_ok)
              (Packed53.rangeOne case5Row_1119_ok)))
          (Packed53.rangeSplit 1121
            (Packed53.rangeOne case5Row_1120_ok)
            (Packed53.rangeSplit 1122
              (Packed53.rangeOne case5Row_1121_ok)
              (Packed53.rangeOne case5Row_1122_ok)))))
      (Packed53.rangeSplit 1129
        (Packed53.rangeSplit 1126
          (Packed53.rangeSplit 1124
            (Packed53.rangeOne case5Row_1123_ok)
            (Packed53.rangeSplit 1125
              (Packed53.rangeOne case5Row_1124_ok)
              (Packed53.rangeOne case5Row_1125_ok)))
          (Packed53.rangeSplit 1127
            (Packed53.rangeOne case5Row_1126_ok)
            (Packed53.rangeSplit 1128
              (Packed53.rangeOne case5Row_1127_ok)
              (Packed53.rangeOne case5Row_1128_ok))))
        (Packed53.rangeSplit 1132
          (Packed53.rangeSplit 1130
            (Packed53.rangeOne case5Row_1129_ok)
            (Packed53.rangeSplit 1131
              (Packed53.rangeOne case5Row_1130_ok)
              (Packed53.rangeOne case5Row_1131_ok)))
          (Packed53.rangeSplit 1134
            (Packed53.rangeSplit 1133
              (Packed53.rangeOne case5Row_1132_ok)
              (Packed53.rangeOne case5Row_1133_ok))
            (Packed53.rangeSplit 1135
              (Packed53.rangeOne case5Row_1134_ok)
              (Packed53.rangeOne case5Row_1135_ok)))))))

end Conjectures.Erdos.P931
