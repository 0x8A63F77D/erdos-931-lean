module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1099 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1099 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1099_bind : case9MRow_1099 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1099 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1099_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1099 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1099_ok : checkLimbsB 32 4294967296 1009 1919 1099 0 (spComb 0 case9MRow_1099 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1100 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1100_bind : case9MRow_1100 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1100_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1100 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1100_ok : checkLimbsB 32 4294967296 1009 1919 1100 0 (spComb 0 case9MRow_1100 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1101 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1101_bind : case9MRow_1101 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1101_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1101 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1101_ok : checkLimbsB 32 4294967296 1009 1919 1101 0 (spComb 0 case9MRow_1101 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1102 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1102_bind : case9MRow_1102 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1102_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1102 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1102_ok : checkLimbsB 32 4294967296 1009 1919 1102 0 (spComb 0 case9MRow_1102 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1103 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1103_bind : case9MRow_1103 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1103_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1103 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1103_ok : checkLimbsB 32 4294967296 1009 1919 1103 0 (spComb 0 case9MRow_1103 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1104 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1104_bind : case9MRow_1104 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1104_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1104 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1104_ok : checkLimbsB 32 4294967296 1009 1919 1104 0 (spComb 0 case9MRow_1104 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1105 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1105_bind : case9MRow_1105 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1105_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1105 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1105_ok : checkLimbsB 32 4294967296 1009 1919 1105 0 (spComb 0 case9MRow_1105 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1106 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1106_bind : case9MRow_1106 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1106_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1106 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1106_ok : checkLimbsB 32 4294967296 1009 1919 1106 0 (spComb 0 case9MRow_1106 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1107 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1107_bind : case9MRow_1107 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1107_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1107 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1107_ok : checkLimbsB 32 4294967296 1009 1919 1107 0 (spComb 0 case9MRow_1107 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1108 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1108_bind : case9MRow_1108 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1108_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1108 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1108_ok : checkLimbsB 32 4294967296 1009 1919 1108 0 (spComb 0 case9MRow_1108 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1109 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1109_bind : case9MRow_1109 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1109_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1109 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1109_ok : checkLimbsB 32 4294967296 1009 1919 1109 0 (spComb 0 case9MRow_1109 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1110 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1110_bind : case9MRow_1110 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1110_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1110 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1110_ok : checkLimbsB 32 4294967296 1009 1919 1110 0 (spComb 0 case9MRow_1110 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1111 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1111_bind : case9MRow_1111 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1111_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1111 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1111_ok : checkLimbsB 32 4294967296 1009 1919 1111 0 (spComb 0 case9MRow_1111 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1112 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1112_bind : case9MRow_1112 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1112_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1112 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1112_ok : checkLimbsB 32 4294967296 1009 1919 1112 0 (spComb 0 case9MRow_1112 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1113 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1113_bind : case9MRow_1113 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1113_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1113 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1113_ok : checkLimbsB 32 4294967296 1009 1919 1113 0 (spComb 0 case9MRow_1113 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1114 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1114_bind : case9MRow_1114 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1114_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1114 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1114_ok : checkLimbsB 32 4294967296 1009 1919 1114 0 (spComb 0 case9MRow_1114 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1115 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1115_bind : case9MRow_1115 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1115_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1115 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1115_ok : checkLimbsB 32 4294967296 1009 1919 1115 0 (spComb 0 case9MRow_1115 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1116 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1116_bind : case9MRow_1116 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1116_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1116 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1116_ok : checkLimbsB 32 4294967296 1009 1919 1116 0 (spComb 0 case9MRow_1116 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1117 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1117_bind : case9MRow_1117 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1117_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1117 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1117_ok : checkLimbsB 32 4294967296 1009 1919 1117 0 (spComb 0 case9MRow_1117 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1118 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1118_bind : case9MRow_1118 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1118_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1118 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1118_ok : checkLimbsB 32 4294967296 1009 1919 1118 0 (spComb 0 case9MRow_1118 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1119 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1119_bind : case9MRow_1119 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1119_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1119 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1119_ok : checkLimbsB 32 4294967296 1009 1919 1119 0 (spComb 0 case9MRow_1119 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1120 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1120_bind : case9MRow_1120 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1120_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1120 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1120_ok : checkLimbsB 32 4294967296 1009 1919 1120 0 (spComb 0 case9MRow_1120 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1121 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1121_bind : case9MRow_1121 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1121_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1121 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1121_ok : checkLimbsB 32 4294967296 1009 1919 1121 0 (spComb 0 case9MRow_1121 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1122 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1122_bind : case9MRow_1122 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1122_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1122 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1122_ok : checkLimbsB 32 4294967296 1009 1919 1122 0 (spComb 0 case9MRow_1122 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1123 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1123_bind : case9MRow_1123 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1123_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1123 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1123_ok : checkLimbsB 32 4294967296 1009 1919 1123 0 (spComb 0 case9MRow_1123 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1124 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1124_bind : case9MRow_1124 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1124_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1124 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1124_ok : checkLimbsB 32 4294967296 1009 1919 1124 0 (spComb 0 case9MRow_1124 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1125 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1125_bind : case9MRow_1125 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1125_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1125 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1125_ok : checkLimbsB 32 4294967296 1009 1919 1125 0 (spComb 0 case9MRow_1125 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1126 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1126_bind : case9MRow_1126 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1126_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1126 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1126_ok : checkLimbsB 32 4294967296 1009 1919 1126 0 (spComb 0 case9MRow_1126 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1127 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1127_bind : case9MRow_1127 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1127_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1127 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1127_ok : checkLimbsB 32 4294967296 1009 1919 1127 0 (spComb 0 case9MRow_1127 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1128 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1128_bind : case9MRow_1128 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1128_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1128 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1128_ok : checkLimbsB 32 4294967296 1009 1919 1128 0 (spComb 0 case9MRow_1128 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
