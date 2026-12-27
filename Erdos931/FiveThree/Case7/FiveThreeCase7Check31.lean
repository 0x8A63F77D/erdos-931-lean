module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_1100 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1100_bind : case7MRow_1100 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1100_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1100 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1100_ok : checkLimbsB 32 4294967296 1009 1601 1100 0 (spComb 0 case7MRow_1100 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1101 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1101_bind : case7MRow_1101 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1101_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1101 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1101_ok : checkLimbsB 32 4294967296 1009 1601 1101 0 (spComb 0 case7MRow_1101 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1102 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1102_bind : case7MRow_1102 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1102_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1102 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1102_ok : checkLimbsB 32 4294967296 1009 1601 1102 0 (spComb 0 case7MRow_1102 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1103 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1103_bind : case7MRow_1103 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1103_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1103 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1103_ok : checkLimbsB 32 4294967296 1009 1601 1103 0 (spComb 0 case7MRow_1103 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1104 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1104_bind : case7MRow_1104 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1104_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1104 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1104_ok : checkLimbsB 32 4294967296 1009 1601 1104 0 (spComb 0 case7MRow_1104 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1105 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1105_bind : case7MRow_1105 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1105_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1105 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1105_ok : checkLimbsB 32 4294967296 1009 1601 1105 0 (spComb 0 case7MRow_1105 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1106 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1106_bind : case7MRow_1106 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1106_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1106 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1106_ok : checkLimbsB 32 4294967296 1009 1601 1106 0 (spComb 0 case7MRow_1106 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1107 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1107_bind : case7MRow_1107 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1107_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1107 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1107_ok : checkLimbsB 32 4294967296 1009 1601 1107 0 (spComb 0 case7MRow_1107 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1108 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1108_bind : case7MRow_1108 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1108_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1108 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1108_ok : checkLimbsB 32 4294967296 1009 1601 1108 0 (spComb 0 case7MRow_1108 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1109 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1109_bind : case7MRow_1109 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1109_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1109 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1109_ok : checkLimbsB 32 4294967296 1009 1601 1109 0 (spComb 0 case7MRow_1109 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1110 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1110_bind : case7MRow_1110 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1110_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1110 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1110_ok : checkLimbsB 32 4294967296 1009 1601 1110 0 (spComb 0 case7MRow_1110 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1111 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1111_bind : case7MRow_1111 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1111_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1111 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1111_ok : checkLimbsB 32 4294967296 1009 1601 1111 0 (spComb 0 case7MRow_1111 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1112 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1112_bind : case7MRow_1112 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1112_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1112 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1112_ok : checkLimbsB 32 4294967296 1009 1601 1112 0 (spComb 0 case7MRow_1112 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1113 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1113_bind : case7MRow_1113 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1113_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1113 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1113_ok : checkLimbsB 32 4294967296 1009 1601 1113 0 (spComb 0 case7MRow_1113 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1114 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1114_bind : case7MRow_1114 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1114_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1114 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1114_ok : checkLimbsB 32 4294967296 1009 1601 1114 0 (spComb 0 case7MRow_1114 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1115 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1115_bind : case7MRow_1115 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1115_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1115 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1115_ok : checkLimbsB 32 4294967296 1009 1601 1115 0 (spComb 0 case7MRow_1115 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1116 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1116_bind : case7MRow_1116 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1116_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1116 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1116_ok : checkLimbsB 32 4294967296 1009 1601 1116 0 (spComb 0 case7MRow_1116 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1117 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1117_bind : case7MRow_1117 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1117_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1117 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1117_ok : checkLimbsB 32 4294967296 1009 1601 1117 0 (spComb 0 case7MRow_1117 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1118 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1118_bind : case7MRow_1118 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1118_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1118 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1118_ok : checkLimbsB 32 4294967296 1009 1601 1118 0 (spComb 0 case7MRow_1118 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1119 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1119_bind : case7MRow_1119 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1119_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1119 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1119_ok : checkLimbsB 32 4294967296 1009 1601 1119 0 (spComb 0 case7MRow_1119 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1120 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1120_bind : case7MRow_1120 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1120_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1120 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1120_ok : checkLimbsB 32 4294967296 1009 1601 1120 0 (spComb 0 case7MRow_1120 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1121 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1121_bind : case7MRow_1121 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1121_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1121 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1121_ok : checkLimbsB 32 4294967296 1009 1601 1121 0 (spComb 0 case7MRow_1121 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1122 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1122_bind : case7MRow_1122 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1122_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1122 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1122_ok : checkLimbsB 32 4294967296 1009 1601 1122 0 (spComb 0 case7MRow_1122 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1123 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1123_bind : case7MRow_1123 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1123_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1123 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1123_ok : checkLimbsB 32 4294967296 1009 1601 1123 0 (spComb 0 case7MRow_1123 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1124 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1124_bind : case7MRow_1124 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1124_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1124 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1124_ok : checkLimbsB 32 4294967296 1009 1601 1124 0 (spComb 0 case7MRow_1124 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1125 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1125_bind : case7MRow_1125 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1125_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1125 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1125_ok : checkLimbsB 32 4294967296 1009 1601 1125 0 (spComb 0 case7MRow_1125 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1126 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1126_bind : case7MRow_1126 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1126_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1126 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1126_ok : checkLimbsB 32 4294967296 1009 1601 1126 0 (spComb 0 case7MRow_1126 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1127 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1127_bind : case7MRow_1127 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1127_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1127 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1127_ok : checkLimbsB 32 4294967296 1009 1601 1127 0 (spComb 0 case7MRow_1127 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1128 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1128_bind : case7MRow_1128 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1128_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1128 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1128_ok : checkLimbsB 32 4294967296 1009 1601 1128 0 (spComb 0 case7MRow_1128 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1129 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1129 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1129_bind : case7MRow_1129 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1129 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1129_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1129 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1129_ok : checkLimbsB 32 4294967296 1009 1601 1129 0 (spComb 0 case7MRow_1129 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1130 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1130 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1130_bind : case7MRow_1130 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1130 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1130_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1130 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1130_ok : checkLimbsB 32 4294967296 1009 1601 1130 0 (spComb 0 case7MRow_1130 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1131 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1131 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1131_bind : case7MRow_1131 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1131 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1131_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1131 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1131_ok : checkLimbsB 32 4294967296 1009 1601 1131 0 (spComb 0 case7MRow_1131 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1132 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1132 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1132_bind : case7MRow_1132 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1132 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1132_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1132 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1132_ok : checkLimbsB 32 4294967296 1009 1601 1132 0 (spComb 0 case7MRow_1132 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1133 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1133 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1133_bind : case7MRow_1133 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1133 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1133_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1133 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1133_ok : checkLimbsB 32 4294967296 1009 1601 1133 0 (spComb 0 case7MRow_1133 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1134 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1134 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1134_bind : case7MRow_1134 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1134 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1134_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1134 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1134_ok : checkLimbsB 32 4294967296 1009 1601 1134 0 (spComb 0 case7MRow_1134 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1135 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1135_bind : case7MRow_1135 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1135_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1135 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1135_ok : checkLimbsB 32 4294967296 1009 1601 1135 0 (spComb 0 case7MRow_1135 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1136 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1136_bind : case7MRow_1136 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1136_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1136 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1136_ok : checkLimbsB 32 4294967296 1009 1601 1136 0 (spComb 0 case7MRow_1136 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1137 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1137_bind : case7MRow_1137 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1137_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1137 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1137_ok : checkLimbsB 32 4294967296 1009 1601 1137 0 (spComb 0 case7MRow_1137 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1138 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1138_bind : case7MRow_1138 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1138_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1138 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1138_ok : checkLimbsB 32 4294967296 1009 1601 1138 0 (spComb 0 case7MRow_1138 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1139 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1139_bind : case7MRow_1139 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1139_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1139 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1139_ok : checkLimbsB 32 4294967296 1009 1601 1139 0 (spComb 0 case7MRow_1139 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1140 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1140_bind : case7MRow_1140 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1140_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1140 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1140_ok : checkLimbsB 32 4294967296 1009 1601 1140 0 (spComb 0 case7MRow_1140 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1141 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1141_bind : case7MRow_1141 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1141_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1141 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1141_ok : checkLimbsB 32 4294967296 1009 1601 1141 0 (spComb 0 case7MRow_1141 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1142 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1142_bind : case7MRow_1142 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1142_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1142 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1142_ok : checkLimbsB 32 4294967296 1009 1601 1142 0 (spComb 0 case7MRow_1142 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1143 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1143_bind : case7MRow_1143 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1143_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1143 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1143_ok : checkLimbsB 32 4294967296 1009 1601 1143 0 (spComb 0 case7MRow_1143 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1144 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1144_bind : case7MRow_1144 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1144_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1144 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1144_ok : checkLimbsB 32 4294967296 1009 1601 1144 0 (spComb 0 case7MRow_1144 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_31 : List (List ℕ) := [
  case7MRow_1100, case7MRow_1101, case7MRow_1102, case7MRow_1103, case7MRow_1104, case7MRow_1105, case7MRow_1106, case7MRow_1107,
  case7MRow_1108, case7MRow_1109, case7MRow_1110, case7MRow_1111, case7MRow_1112, case7MRow_1113, case7MRow_1114, case7MRow_1115,
  case7MRow_1116, case7MRow_1117, case7MRow_1118, case7MRow_1119, case7MRow_1120, case7MRow_1121, case7MRow_1122, case7MRow_1123,
  case7MRow_1124, case7MRow_1125, case7MRow_1126, case7MRow_1127, case7MRow_1128, case7MRow_1129, case7MRow_1130, case7MRow_1131,
  case7MRow_1132, case7MRow_1133, case7MRow_1134, case7MRow_1135, case7MRow_1136, case7MRow_1137, case7MRow_1138, case7MRow_1139,
  case7MRow_1140, case7MRow_1141, case7MRow_1142, case7MRow_1143, case7MRow_1144
]
theorem case7MRows_31_len : case7MRows_31.length = 45 := by simp only [case7MRows_31, List.length_cons, List.length_nil]

theorem case7NBound_c31 (i : ℕ) (h1 : 1100 ≤ i) (h2 : i < 1145) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1122
    (Packed53.rangeSplit 1111
      (Packed53.rangeSplit 1105
        (Packed53.rangeSplit 1102
          (Packed53.rangeSplit 1101
            (Packed53.rangeOne case7NBound_1100_ok)
            (Packed53.rangeOne case7NBound_1101_ok))
          (Packed53.rangeSplit 1103
            (Packed53.rangeOne case7NBound_1102_ok)
            (Packed53.rangeSplit 1104
              (Packed53.rangeOne case7NBound_1103_ok)
              (Packed53.rangeOne case7NBound_1104_ok))))
        (Packed53.rangeSplit 1108
          (Packed53.rangeSplit 1106
            (Packed53.rangeOne case7NBound_1105_ok)
            (Packed53.rangeSplit 1107
              (Packed53.rangeOne case7NBound_1106_ok)
              (Packed53.rangeOne case7NBound_1107_ok)))
          (Packed53.rangeSplit 1109
            (Packed53.rangeOne case7NBound_1108_ok)
            (Packed53.rangeSplit 1110
              (Packed53.rangeOne case7NBound_1109_ok)
              (Packed53.rangeOne case7NBound_1110_ok)))))
      (Packed53.rangeSplit 1116
        (Packed53.rangeSplit 1113
          (Packed53.rangeSplit 1112
            (Packed53.rangeOne case7NBound_1111_ok)
            (Packed53.rangeOne case7NBound_1112_ok))
          (Packed53.rangeSplit 1114
            (Packed53.rangeOne case7NBound_1113_ok)
            (Packed53.rangeSplit 1115
              (Packed53.rangeOne case7NBound_1114_ok)
              (Packed53.rangeOne case7NBound_1115_ok))))
        (Packed53.rangeSplit 1119
          (Packed53.rangeSplit 1117
            (Packed53.rangeOne case7NBound_1116_ok)
            (Packed53.rangeSplit 1118
              (Packed53.rangeOne case7NBound_1117_ok)
              (Packed53.rangeOne case7NBound_1118_ok)))
          (Packed53.rangeSplit 1120
            (Packed53.rangeOne case7NBound_1119_ok)
            (Packed53.rangeSplit 1121
              (Packed53.rangeOne case7NBound_1120_ok)
              (Packed53.rangeOne case7NBound_1121_ok))))))
    (Packed53.rangeSplit 1133
      (Packed53.rangeSplit 1127
        (Packed53.rangeSplit 1124
          (Packed53.rangeSplit 1123
            (Packed53.rangeOne case7NBound_1122_ok)
            (Packed53.rangeOne case7NBound_1123_ok))
          (Packed53.rangeSplit 1125
            (Packed53.rangeOne case7NBound_1124_ok)
            (Packed53.rangeSplit 1126
              (Packed53.rangeOne case7NBound_1125_ok)
              (Packed53.rangeOne case7NBound_1126_ok))))
        (Packed53.rangeSplit 1130
          (Packed53.rangeSplit 1128
            (Packed53.rangeOne case7NBound_1127_ok)
            (Packed53.rangeSplit 1129
              (Packed53.rangeOne case7NBound_1128_ok)
              (Packed53.rangeOne case7NBound_1129_ok)))
          (Packed53.rangeSplit 1131
            (Packed53.rangeOne case7NBound_1130_ok)
            (Packed53.rangeSplit 1132
              (Packed53.rangeOne case7NBound_1131_ok)
              (Packed53.rangeOne case7NBound_1132_ok)))))
      (Packed53.rangeSplit 1139
        (Packed53.rangeSplit 1136
          (Packed53.rangeSplit 1134
            (Packed53.rangeOne case7NBound_1133_ok)
            (Packed53.rangeSplit 1135
              (Packed53.rangeOne case7NBound_1134_ok)
              (Packed53.rangeOne case7NBound_1135_ok)))
          (Packed53.rangeSplit 1137
            (Packed53.rangeOne case7NBound_1136_ok)
            (Packed53.rangeSplit 1138
              (Packed53.rangeOne case7NBound_1137_ok)
              (Packed53.rangeOne case7NBound_1138_ok))))
        (Packed53.rangeSplit 1142
          (Packed53.rangeSplit 1140
            (Packed53.rangeOne case7NBound_1139_ok)
            (Packed53.rangeSplit 1141
              (Packed53.rangeOne case7NBound_1140_ok)
              (Packed53.rangeOne case7NBound_1141_ok)))
          (Packed53.rangeSplit 1143
            (Packed53.rangeOne case7NBound_1142_ok)
            (Packed53.rangeSplit 1144
              (Packed53.rangeOne case7NBound_1143_ok)
              (Packed53.rangeOne case7NBound_1144_ok)))))))

theorem case7MRow_bind_c31 (i : ℕ) (h1 : 1100 ≤ i) (h2 : i < 1145) :
    case7MRows_31.getD (i - 1100) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1122
    (Packed53.rangeSplit 1111
      (Packed53.rangeSplit 1105
        (Packed53.rangeSplit 1102
          (Packed53.rangeSplit 1101
            (Packed53.rangeOne case7MRow_1100_bind)
            (Packed53.rangeOne case7MRow_1101_bind))
          (Packed53.rangeSplit 1103
            (Packed53.rangeOne case7MRow_1102_bind)
            (Packed53.rangeSplit 1104
              (Packed53.rangeOne case7MRow_1103_bind)
              (Packed53.rangeOne case7MRow_1104_bind))))
        (Packed53.rangeSplit 1108
          (Packed53.rangeSplit 1106
            (Packed53.rangeOne case7MRow_1105_bind)
            (Packed53.rangeSplit 1107
              (Packed53.rangeOne case7MRow_1106_bind)
              (Packed53.rangeOne case7MRow_1107_bind)))
          (Packed53.rangeSplit 1109
            (Packed53.rangeOne case7MRow_1108_bind)
            (Packed53.rangeSplit 1110
              (Packed53.rangeOne case7MRow_1109_bind)
              (Packed53.rangeOne case7MRow_1110_bind)))))
      (Packed53.rangeSplit 1116
        (Packed53.rangeSplit 1113
          (Packed53.rangeSplit 1112
            (Packed53.rangeOne case7MRow_1111_bind)
            (Packed53.rangeOne case7MRow_1112_bind))
          (Packed53.rangeSplit 1114
            (Packed53.rangeOne case7MRow_1113_bind)
            (Packed53.rangeSplit 1115
              (Packed53.rangeOne case7MRow_1114_bind)
              (Packed53.rangeOne case7MRow_1115_bind))))
        (Packed53.rangeSplit 1119
          (Packed53.rangeSplit 1117
            (Packed53.rangeOne case7MRow_1116_bind)
            (Packed53.rangeSplit 1118
              (Packed53.rangeOne case7MRow_1117_bind)
              (Packed53.rangeOne case7MRow_1118_bind)))
          (Packed53.rangeSplit 1120
            (Packed53.rangeOne case7MRow_1119_bind)
            (Packed53.rangeSplit 1121
              (Packed53.rangeOne case7MRow_1120_bind)
              (Packed53.rangeOne case7MRow_1121_bind))))))
    (Packed53.rangeSplit 1133
      (Packed53.rangeSplit 1127
        (Packed53.rangeSplit 1124
          (Packed53.rangeSplit 1123
            (Packed53.rangeOne case7MRow_1122_bind)
            (Packed53.rangeOne case7MRow_1123_bind))
          (Packed53.rangeSplit 1125
            (Packed53.rangeOne case7MRow_1124_bind)
            (Packed53.rangeSplit 1126
              (Packed53.rangeOne case7MRow_1125_bind)
              (Packed53.rangeOne case7MRow_1126_bind))))
        (Packed53.rangeSplit 1130
          (Packed53.rangeSplit 1128
            (Packed53.rangeOne case7MRow_1127_bind)
            (Packed53.rangeSplit 1129
              (Packed53.rangeOne case7MRow_1128_bind)
              (Packed53.rangeOne case7MRow_1129_bind)))
          (Packed53.rangeSplit 1131
            (Packed53.rangeOne case7MRow_1130_bind)
            (Packed53.rangeSplit 1132
              (Packed53.rangeOne case7MRow_1131_bind)
              (Packed53.rangeOne case7MRow_1132_bind)))))
      (Packed53.rangeSplit 1139
        (Packed53.rangeSplit 1136
          (Packed53.rangeSplit 1134
            (Packed53.rangeOne case7MRow_1133_bind)
            (Packed53.rangeSplit 1135
              (Packed53.rangeOne case7MRow_1134_bind)
              (Packed53.rangeOne case7MRow_1135_bind)))
          (Packed53.rangeSplit 1137
            (Packed53.rangeOne case7MRow_1136_bind)
            (Packed53.rangeSplit 1138
              (Packed53.rangeOne case7MRow_1137_bind)
              (Packed53.rangeOne case7MRow_1138_bind))))
        (Packed53.rangeSplit 1142
          (Packed53.rangeSplit 1140
            (Packed53.rangeOne case7MRow_1139_bind)
            (Packed53.rangeSplit 1141
              (Packed53.rangeOne case7MRow_1140_bind)
              (Packed53.rangeOne case7MRow_1141_bind)))
          (Packed53.rangeSplit 1143
            (Packed53.rangeOne case7MRow_1142_bind)
            (Packed53.rangeSplit 1144
              (Packed53.rangeOne case7MRow_1143_bind)
              (Packed53.rangeOne case7MRow_1144_bind)))))))

theorem case7Row_ok_c31 (i : ℕ) (h1 : 1100 ≤ i) (h2 : i < 1145) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_31.getD (i - 1100) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1122
    (Packed53.rangeSplit 1111
      (Packed53.rangeSplit 1105
        (Packed53.rangeSplit 1102
          (Packed53.rangeSplit 1101
            (Packed53.rangeOne case7Row_1100_ok)
            (Packed53.rangeOne case7Row_1101_ok))
          (Packed53.rangeSplit 1103
            (Packed53.rangeOne case7Row_1102_ok)
            (Packed53.rangeSplit 1104
              (Packed53.rangeOne case7Row_1103_ok)
              (Packed53.rangeOne case7Row_1104_ok))))
        (Packed53.rangeSplit 1108
          (Packed53.rangeSplit 1106
            (Packed53.rangeOne case7Row_1105_ok)
            (Packed53.rangeSplit 1107
              (Packed53.rangeOne case7Row_1106_ok)
              (Packed53.rangeOne case7Row_1107_ok)))
          (Packed53.rangeSplit 1109
            (Packed53.rangeOne case7Row_1108_ok)
            (Packed53.rangeSplit 1110
              (Packed53.rangeOne case7Row_1109_ok)
              (Packed53.rangeOne case7Row_1110_ok)))))
      (Packed53.rangeSplit 1116
        (Packed53.rangeSplit 1113
          (Packed53.rangeSplit 1112
            (Packed53.rangeOne case7Row_1111_ok)
            (Packed53.rangeOne case7Row_1112_ok))
          (Packed53.rangeSplit 1114
            (Packed53.rangeOne case7Row_1113_ok)
            (Packed53.rangeSplit 1115
              (Packed53.rangeOne case7Row_1114_ok)
              (Packed53.rangeOne case7Row_1115_ok))))
        (Packed53.rangeSplit 1119
          (Packed53.rangeSplit 1117
            (Packed53.rangeOne case7Row_1116_ok)
            (Packed53.rangeSplit 1118
              (Packed53.rangeOne case7Row_1117_ok)
              (Packed53.rangeOne case7Row_1118_ok)))
          (Packed53.rangeSplit 1120
            (Packed53.rangeOne case7Row_1119_ok)
            (Packed53.rangeSplit 1121
              (Packed53.rangeOne case7Row_1120_ok)
              (Packed53.rangeOne case7Row_1121_ok))))))
    (Packed53.rangeSplit 1133
      (Packed53.rangeSplit 1127
        (Packed53.rangeSplit 1124
          (Packed53.rangeSplit 1123
            (Packed53.rangeOne case7Row_1122_ok)
            (Packed53.rangeOne case7Row_1123_ok))
          (Packed53.rangeSplit 1125
            (Packed53.rangeOne case7Row_1124_ok)
            (Packed53.rangeSplit 1126
              (Packed53.rangeOne case7Row_1125_ok)
              (Packed53.rangeOne case7Row_1126_ok))))
        (Packed53.rangeSplit 1130
          (Packed53.rangeSplit 1128
            (Packed53.rangeOne case7Row_1127_ok)
            (Packed53.rangeSplit 1129
              (Packed53.rangeOne case7Row_1128_ok)
              (Packed53.rangeOne case7Row_1129_ok)))
          (Packed53.rangeSplit 1131
            (Packed53.rangeOne case7Row_1130_ok)
            (Packed53.rangeSplit 1132
              (Packed53.rangeOne case7Row_1131_ok)
              (Packed53.rangeOne case7Row_1132_ok)))))
      (Packed53.rangeSplit 1139
        (Packed53.rangeSplit 1136
          (Packed53.rangeSplit 1134
            (Packed53.rangeOne case7Row_1133_ok)
            (Packed53.rangeSplit 1135
              (Packed53.rangeOne case7Row_1134_ok)
              (Packed53.rangeOne case7Row_1135_ok)))
          (Packed53.rangeSplit 1137
            (Packed53.rangeOne case7Row_1136_ok)
            (Packed53.rangeSplit 1138
              (Packed53.rangeOne case7Row_1137_ok)
              (Packed53.rangeOne case7Row_1138_ok))))
        (Packed53.rangeSplit 1142
          (Packed53.rangeSplit 1140
            (Packed53.rangeOne case7Row_1139_ok)
            (Packed53.rangeSplit 1141
              (Packed53.rangeOne case7Row_1140_ok)
              (Packed53.rangeOne case7Row_1141_ok)))
          (Packed53.rangeSplit 1143
            (Packed53.rangeOne case7Row_1142_ok)
            (Packed53.rangeSplit 1144
              (Packed53.rangeOne case7Row_1143_ok)
              (Packed53.rangeOne case7Row_1144_ok)))))))

end Conjectures.Erdos.P931
