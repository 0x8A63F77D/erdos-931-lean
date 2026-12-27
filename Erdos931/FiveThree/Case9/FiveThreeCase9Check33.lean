module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1129 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1129 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1129_bind : case9MRow_1129 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1129 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1129_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1129 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1129_ok : checkLimbsB 32 4294967296 1009 1919 1129 0 (spComb 0 case9MRow_1129 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1130 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1130 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1130_bind : case9MRow_1130 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1130 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1130_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1130 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1130_ok : checkLimbsB 32 4294967296 1009 1919 1130 0 (spComb 0 case9MRow_1130 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1131 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1131 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1131_bind : case9MRow_1131 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1131 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1131_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1131 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1131_ok : checkLimbsB 32 4294967296 1009 1919 1131 0 (spComb 0 case9MRow_1131 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1132 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1132 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1132_bind : case9MRow_1132 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1132 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1132_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1132 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1132_ok : checkLimbsB 32 4294967296 1009 1919 1132 0 (spComb 0 case9MRow_1132 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1133 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1133 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1133_bind : case9MRow_1133 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1133 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1133_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1133 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1133_ok : checkLimbsB 32 4294967296 1009 1919 1133 0 (spComb 0 case9MRow_1133 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1134 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1134 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1134_bind : case9MRow_1134 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1134 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1134_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1134 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1134_ok : checkLimbsB 32 4294967296 1009 1919 1134 0 (spComb 0 case9MRow_1134 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1135 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1135_bind : case9MRow_1135 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1135_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1135 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1135_ok : checkLimbsB 32 4294967296 1009 1919 1135 0 (spComb 0 case9MRow_1135 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1136 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1136_bind : case9MRow_1136 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1136_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1136 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1136_ok : checkLimbsB 32 4294967296 1009 1919 1136 0 (spComb 0 case9MRow_1136 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1137 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1137_bind : case9MRow_1137 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1137_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1137 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1137_ok : checkLimbsB 32 4294967296 1009 1919 1137 0 (spComb 0 case9MRow_1137 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1138 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1138_bind : case9MRow_1138 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1138_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1138 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1138_ok : checkLimbsB 32 4294967296 1009 1919 1138 0 (spComb 0 case9MRow_1138 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1139 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1139_bind : case9MRow_1139 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1139_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1139 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1139_ok : checkLimbsB 32 4294967296 1009 1919 1139 0 (spComb 0 case9MRow_1139 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1140 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1140_bind : case9MRow_1140 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1140_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1140 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1140_ok : checkLimbsB 32 4294967296 1009 1919 1140 0 (spComb 0 case9MRow_1140 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1141 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1141_bind : case9MRow_1141 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1141_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1141 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1141_ok : checkLimbsB 32 4294967296 1009 1919 1141 0 (spComb 0 case9MRow_1141 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1142 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1142_bind : case9MRow_1142 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1142_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1142 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1142_ok : checkLimbsB 32 4294967296 1009 1919 1142 0 (spComb 0 case9MRow_1142 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1143 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1143_bind : case9MRow_1143 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1143_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1143 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1143_ok : checkLimbsB 32 4294967296 1009 1919 1143 0 (spComb 0 case9MRow_1143 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1144 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1144_bind : case9MRow_1144 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1144_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1144 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1144_ok : checkLimbsB 32 4294967296 1009 1919 1144 0 (spComb 0 case9MRow_1144 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1145 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1145_bind : case9MRow_1145 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1145_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1145 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1145_ok : checkLimbsB 32 4294967296 1009 1919 1145 0 (spComb 0 case9MRow_1145 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1146 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1146_bind : case9MRow_1146 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1146_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1146 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1146_ok : checkLimbsB 32 4294967296 1009 1919 1146 0 (spComb 0 case9MRow_1146 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1147 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1147_bind : case9MRow_1147 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1147_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1147 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1147_ok : checkLimbsB 32 4294967296 1009 1919 1147 0 (spComb 0 case9MRow_1147 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1148 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1148_bind : case9MRow_1148 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1148_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1148 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1148_ok : checkLimbsB 32 4294967296 1009 1919 1148 0 (spComb 0 case9MRow_1148 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1149 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1149_bind : case9MRow_1149 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1149_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1149 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1149_ok : checkLimbsB 32 4294967296 1009 1919 1149 0 (spComb 0 case9MRow_1149 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1150 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1150_bind : case9MRow_1150 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1150_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1150 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1150_ok : checkLimbsB 32 4294967296 1009 1919 1150 0 (spComb 0 case9MRow_1150 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1151 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1151_bind : case9MRow_1151 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1151_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1151 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1151_ok : checkLimbsB 32 4294967296 1009 1919 1151 0 (spComb 0 case9MRow_1151 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1152 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1152_bind : case9MRow_1152 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1152_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1152 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1152_ok : checkLimbsB 32 4294967296 1009 1919 1152 0 (spComb 0 case9MRow_1152 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1153 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1153_bind : case9MRow_1153 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1153_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1153 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1153_ok : checkLimbsB 32 4294967296 1009 1919 1153 0 (spComb 0 case9MRow_1153 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1154 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1154_bind : case9MRow_1154 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1154_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1154 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1154_ok : checkLimbsB 32 4294967296 1009 1919 1154 0 (spComb 0 case9MRow_1154 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1155 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1155_bind : case9MRow_1155 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1155_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1155 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1155_ok : checkLimbsB 32 4294967296 1009 1919 1155 0 (spComb 0 case9MRow_1155 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1156 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1156_bind : case9MRow_1156 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1156_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1156 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1156_ok : checkLimbsB 32 4294967296 1009 1919 1156 0 (spComb 0 case9MRow_1156 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1157 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1157_bind : case9MRow_1157 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1157_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1157 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1157_ok : checkLimbsB 32 4294967296 1009 1919 1157 0 (spComb 0 case9MRow_1157 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1158 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1158_bind : case9MRow_1158 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1158_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1158 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1158_ok : checkLimbsB 32 4294967296 1009 1919 1158 0 (spComb 0 case9MRow_1158 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1159 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1159_bind : case9MRow_1159 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1159_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1159 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1159_ok : checkLimbsB 32 4294967296 1009 1919 1159 0 (spComb 0 case9MRow_1159 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
