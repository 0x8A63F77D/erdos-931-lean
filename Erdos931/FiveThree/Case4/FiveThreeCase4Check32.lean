module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_1131 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1131 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1131_bind : case4MRow_1131 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1131 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1131_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1131 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1131_ok : checkLimbsB 32 4294967296 1009 1664 1131 0 (spComb 0 case4MRow_1131 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1132 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1132 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1132_bind : case4MRow_1132 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1132 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1132_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1132 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1132_ok : checkLimbsB 32 4294967296 1009 1664 1132 0 (spComb 0 case4MRow_1132 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1133 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1133 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1133_bind : case4MRow_1133 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1133 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1133_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1133 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1133_ok : checkLimbsB 32 4294967296 1009 1664 1133 0 (spComb 0 case4MRow_1133 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1134 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1134 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1134_bind : case4MRow_1134 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1134 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1134_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1134 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1134_ok : checkLimbsB 32 4294967296 1009 1664 1134 0 (spComb 0 case4MRow_1134 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1135 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1135_bind : case4MRow_1135 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1135_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1135 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1135_ok : checkLimbsB 32 4294967296 1009 1664 1135 0 (spComb 0 case4MRow_1135 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1136 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1136_bind : case4MRow_1136 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1136_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1136 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1136_ok : checkLimbsB 32 4294967296 1009 1664 1136 0 (spComb 0 case4MRow_1136 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1137 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1137_bind : case4MRow_1137 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1137_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1137 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1137_ok : checkLimbsB 32 4294967296 1009 1664 1137 0 (spComb 0 case4MRow_1137 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1138 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1138_bind : case4MRow_1138 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1138_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1138 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1138_ok : checkLimbsB 32 4294967296 1009 1664 1138 0 (spComb 0 case4MRow_1138 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1139 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1139_bind : case4MRow_1139 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1139_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1139 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1139_ok : checkLimbsB 32 4294967296 1009 1664 1139 0 (spComb 0 case4MRow_1139 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1140 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1140_bind : case4MRow_1140 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1140_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1140 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1140_ok : checkLimbsB 32 4294967296 1009 1664 1140 0 (spComb 0 case4MRow_1140 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1141 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1141_bind : case4MRow_1141 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1141_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1141 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1141_ok : checkLimbsB 32 4294967296 1009 1664 1141 0 (spComb 0 case4MRow_1141 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1142 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1142_bind : case4MRow_1142 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1142_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1142 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1142_ok : checkLimbsB 32 4294967296 1009 1664 1142 0 (spComb 0 case4MRow_1142 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1143 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1143_bind : case4MRow_1143 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1143_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1143 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1143_ok : checkLimbsB 32 4294967296 1009 1664 1143 0 (spComb 0 case4MRow_1143 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1144 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1144_bind : case4MRow_1144 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1144_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1144 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1144_ok : checkLimbsB 32 4294967296 1009 1664 1144 0 (spComb 0 case4MRow_1144 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1145 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1145_bind : case4MRow_1145 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1145_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1145 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1145_ok : checkLimbsB 32 4294967296 1009 1664 1145 0 (spComb 0 case4MRow_1145 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1146 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1146_bind : case4MRow_1146 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1146_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1146 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1146_ok : checkLimbsB 32 4294967296 1009 1664 1146 0 (spComb 0 case4MRow_1146 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1147 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1147_bind : case4MRow_1147 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1147_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1147 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1147_ok : checkLimbsB 32 4294967296 1009 1664 1147 0 (spComb 0 case4MRow_1147 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1148 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1148_bind : case4MRow_1148 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1148_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1148 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1148_ok : checkLimbsB 32 4294967296 1009 1664 1148 0 (spComb 0 case4MRow_1148 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1149 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1149_bind : case4MRow_1149 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1149_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1149 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1149_ok : checkLimbsB 32 4294967296 1009 1664 1149 0 (spComb 0 case4MRow_1149 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1150 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1150_bind : case4MRow_1150 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1150_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1150 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1150_ok : checkLimbsB 32 4294967296 1009 1664 1150 0 (spComb 0 case4MRow_1150 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1151 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1151_bind : case4MRow_1151 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1151_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1151 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1151_ok : checkLimbsB 32 4294967296 1009 1664 1151 0 (spComb 0 case4MRow_1151 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1152 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1152_bind : case4MRow_1152 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1152_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1152 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1152_ok : checkLimbsB 32 4294967296 1009 1664 1152 0 (spComb 0 case4MRow_1152 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1153 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1153_bind : case4MRow_1153 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1153_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1153 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1153_ok : checkLimbsB 32 4294967296 1009 1664 1153 0 (spComb 0 case4MRow_1153 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1154 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1154_bind : case4MRow_1154 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1154_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1154 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1154_ok : checkLimbsB 32 4294967296 1009 1664 1154 0 (spComb 0 case4MRow_1154 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1155 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1155_bind : case4MRow_1155 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1155_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1155 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1155_ok : checkLimbsB 32 4294967296 1009 1664 1155 0 (spComb 0 case4MRow_1155 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1156 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1156_bind : case4MRow_1156 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1156_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1156 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1156_ok : checkLimbsB 32 4294967296 1009 1664 1156 0 (spComb 0 case4MRow_1156 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1157 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1157_bind : case4MRow_1157 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1157_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1157 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1157_ok : checkLimbsB 32 4294967296 1009 1664 1157 0 (spComb 0 case4MRow_1157 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1158 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1158_bind : case4MRow_1158 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1158_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1158 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1158_ok : checkLimbsB 32 4294967296 1009 1664 1158 0 (spComb 0 case4MRow_1158 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1159 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1159_bind : case4MRow_1159 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1159_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1159 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1159_ok : checkLimbsB 32 4294967296 1009 1664 1159 0 (spComb 0 case4MRow_1159 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1160 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1160_bind : case4MRow_1160 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1160_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1160 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1160_ok : checkLimbsB 32 4294967296 1009 1664 1160 0 (spComb 0 case4MRow_1160 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1161 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1161_bind : case4MRow_1161 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1161_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1161 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1161_ok : checkLimbsB 32 4294967296 1009 1664 1161 0 (spComb 0 case4MRow_1161 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1162 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1162_bind : case4MRow_1162 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1162_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1162 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1162_ok : checkLimbsB 32 4294967296 1009 1664 1162 0 (spComb 0 case4MRow_1162 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1163 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1163_bind : case4MRow_1163 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1163_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1163 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1163_ok : checkLimbsB 32 4294967296 1009 1664 1163 0 (spComb 0 case4MRow_1163 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1164 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1164_bind : case4MRow_1164 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1164_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1164 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1164_ok : checkLimbsB 32 4294967296 1009 1664 1164 0 (spComb 0 case4MRow_1164 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1165 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1165_bind : case4MRow_1165 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1165_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1165 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1165_ok : checkLimbsB 32 4294967296 1009 1664 1165 0 (spComb 0 case4MRow_1165 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1166 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1166_bind : case4MRow_1166 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1166_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1166 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1166_ok : checkLimbsB 32 4294967296 1009 1664 1166 0 (spComb 0 case4MRow_1166 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1167 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1167_bind : case4MRow_1167 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1167_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1167 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1167_ok : checkLimbsB 32 4294967296 1009 1664 1167 0 (spComb 0 case4MRow_1167 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1168 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1168_bind : case4MRow_1168 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1168_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1168 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1168_ok : checkLimbsB 32 4294967296 1009 1664 1168 0 (spComb 0 case4MRow_1168 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1169 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1169_bind : case4MRow_1169 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1169_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1169 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1169_ok : checkLimbsB 32 4294967296 1009 1664 1169 0 (spComb 0 case4MRow_1169 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1170 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1170_bind : case4MRow_1170 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1170_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1170 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1170_ok : checkLimbsB 32 4294967296 1009 1664 1170 0 (spComb 0 case4MRow_1170 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1171 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1171_bind : case4MRow_1171 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1171_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1171 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1171_ok : checkLimbsB 32 4294967296 1009 1664 1171 0 (spComb 0 case4MRow_1171 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1172 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1172_bind : case4MRow_1172 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1172_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1172 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1172_ok : checkLimbsB 32 4294967296 1009 1664 1172 0 (spComb 0 case4MRow_1172 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1173 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1173_bind : case4MRow_1173 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1173_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1173 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1173_ok : checkLimbsB 32 4294967296 1009 1664 1173 0 (spComb 0 case4MRow_1173 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1174 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1174_bind : case4MRow_1174 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1174_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1174 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1174_ok : checkLimbsB 32 4294967296 1009 1664 1174 0 (spComb 0 case4MRow_1174 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1175 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1175_bind : case4MRow_1175 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1175_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1175 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1175_ok : checkLimbsB 32 4294967296 1009 1664 1175 0 (spComb 0 case4MRow_1175 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_32 : List (List ℕ) := [
  case4MRow_1131, case4MRow_1132, case4MRow_1133, case4MRow_1134, case4MRow_1135, case4MRow_1136, case4MRow_1137, case4MRow_1138,
  case4MRow_1139, case4MRow_1140, case4MRow_1141, case4MRow_1142, case4MRow_1143, case4MRow_1144, case4MRow_1145, case4MRow_1146,
  case4MRow_1147, case4MRow_1148, case4MRow_1149, case4MRow_1150, case4MRow_1151, case4MRow_1152, case4MRow_1153, case4MRow_1154,
  case4MRow_1155, case4MRow_1156, case4MRow_1157, case4MRow_1158, case4MRow_1159, case4MRow_1160, case4MRow_1161, case4MRow_1162,
  case4MRow_1163, case4MRow_1164, case4MRow_1165, case4MRow_1166, case4MRow_1167, case4MRow_1168, case4MRow_1169, case4MRow_1170,
  case4MRow_1171, case4MRow_1172, case4MRow_1173, case4MRow_1174, case4MRow_1175
]
theorem case4MRows_32_len : case4MRows_32.length = 45 := by simp only [case4MRows_32, List.length_cons, List.length_nil]

theorem case4NBound_c32 (i : ℕ) (h1 : 1131 ≤ i) (h2 : i < 1176) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1153
    (Packed53.rangeSplit 1142
      (Packed53.rangeSplit 1136
        (Packed53.rangeSplit 1133
          (Packed53.rangeSplit 1132
            (Packed53.rangeOne case4NBound_1131_ok)
            (Packed53.rangeOne case4NBound_1132_ok))
          (Packed53.rangeSplit 1134
            (Packed53.rangeOne case4NBound_1133_ok)
            (Packed53.rangeSplit 1135
              (Packed53.rangeOne case4NBound_1134_ok)
              (Packed53.rangeOne case4NBound_1135_ok))))
        (Packed53.rangeSplit 1139
          (Packed53.rangeSplit 1137
            (Packed53.rangeOne case4NBound_1136_ok)
            (Packed53.rangeSplit 1138
              (Packed53.rangeOne case4NBound_1137_ok)
              (Packed53.rangeOne case4NBound_1138_ok)))
          (Packed53.rangeSplit 1140
            (Packed53.rangeOne case4NBound_1139_ok)
            (Packed53.rangeSplit 1141
              (Packed53.rangeOne case4NBound_1140_ok)
              (Packed53.rangeOne case4NBound_1141_ok)))))
      (Packed53.rangeSplit 1147
        (Packed53.rangeSplit 1144
          (Packed53.rangeSplit 1143
            (Packed53.rangeOne case4NBound_1142_ok)
            (Packed53.rangeOne case4NBound_1143_ok))
          (Packed53.rangeSplit 1145
            (Packed53.rangeOne case4NBound_1144_ok)
            (Packed53.rangeSplit 1146
              (Packed53.rangeOne case4NBound_1145_ok)
              (Packed53.rangeOne case4NBound_1146_ok))))
        (Packed53.rangeSplit 1150
          (Packed53.rangeSplit 1148
            (Packed53.rangeOne case4NBound_1147_ok)
            (Packed53.rangeSplit 1149
              (Packed53.rangeOne case4NBound_1148_ok)
              (Packed53.rangeOne case4NBound_1149_ok)))
          (Packed53.rangeSplit 1151
            (Packed53.rangeOne case4NBound_1150_ok)
            (Packed53.rangeSplit 1152
              (Packed53.rangeOne case4NBound_1151_ok)
              (Packed53.rangeOne case4NBound_1152_ok))))))
    (Packed53.rangeSplit 1164
      (Packed53.rangeSplit 1158
        (Packed53.rangeSplit 1155
          (Packed53.rangeSplit 1154
            (Packed53.rangeOne case4NBound_1153_ok)
            (Packed53.rangeOne case4NBound_1154_ok))
          (Packed53.rangeSplit 1156
            (Packed53.rangeOne case4NBound_1155_ok)
            (Packed53.rangeSplit 1157
              (Packed53.rangeOne case4NBound_1156_ok)
              (Packed53.rangeOne case4NBound_1157_ok))))
        (Packed53.rangeSplit 1161
          (Packed53.rangeSplit 1159
            (Packed53.rangeOne case4NBound_1158_ok)
            (Packed53.rangeSplit 1160
              (Packed53.rangeOne case4NBound_1159_ok)
              (Packed53.rangeOne case4NBound_1160_ok)))
          (Packed53.rangeSplit 1162
            (Packed53.rangeOne case4NBound_1161_ok)
            (Packed53.rangeSplit 1163
              (Packed53.rangeOne case4NBound_1162_ok)
              (Packed53.rangeOne case4NBound_1163_ok)))))
      (Packed53.rangeSplit 1170
        (Packed53.rangeSplit 1167
          (Packed53.rangeSplit 1165
            (Packed53.rangeOne case4NBound_1164_ok)
            (Packed53.rangeSplit 1166
              (Packed53.rangeOne case4NBound_1165_ok)
              (Packed53.rangeOne case4NBound_1166_ok)))
          (Packed53.rangeSplit 1168
            (Packed53.rangeOne case4NBound_1167_ok)
            (Packed53.rangeSplit 1169
              (Packed53.rangeOne case4NBound_1168_ok)
              (Packed53.rangeOne case4NBound_1169_ok))))
        (Packed53.rangeSplit 1173
          (Packed53.rangeSplit 1171
            (Packed53.rangeOne case4NBound_1170_ok)
            (Packed53.rangeSplit 1172
              (Packed53.rangeOne case4NBound_1171_ok)
              (Packed53.rangeOne case4NBound_1172_ok)))
          (Packed53.rangeSplit 1174
            (Packed53.rangeOne case4NBound_1173_ok)
            (Packed53.rangeSplit 1175
              (Packed53.rangeOne case4NBound_1174_ok)
              (Packed53.rangeOne case4NBound_1175_ok)))))))

theorem case4MRow_bind_c32 (i : ℕ) (h1 : 1131 ≤ i) (h2 : i < 1176) :
    case4MRows_32.getD (i - 1131) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1153
    (Packed53.rangeSplit 1142
      (Packed53.rangeSplit 1136
        (Packed53.rangeSplit 1133
          (Packed53.rangeSplit 1132
            (Packed53.rangeOne case4MRow_1131_bind)
            (Packed53.rangeOne case4MRow_1132_bind))
          (Packed53.rangeSplit 1134
            (Packed53.rangeOne case4MRow_1133_bind)
            (Packed53.rangeSplit 1135
              (Packed53.rangeOne case4MRow_1134_bind)
              (Packed53.rangeOne case4MRow_1135_bind))))
        (Packed53.rangeSplit 1139
          (Packed53.rangeSplit 1137
            (Packed53.rangeOne case4MRow_1136_bind)
            (Packed53.rangeSplit 1138
              (Packed53.rangeOne case4MRow_1137_bind)
              (Packed53.rangeOne case4MRow_1138_bind)))
          (Packed53.rangeSplit 1140
            (Packed53.rangeOne case4MRow_1139_bind)
            (Packed53.rangeSplit 1141
              (Packed53.rangeOne case4MRow_1140_bind)
              (Packed53.rangeOne case4MRow_1141_bind)))))
      (Packed53.rangeSplit 1147
        (Packed53.rangeSplit 1144
          (Packed53.rangeSplit 1143
            (Packed53.rangeOne case4MRow_1142_bind)
            (Packed53.rangeOne case4MRow_1143_bind))
          (Packed53.rangeSplit 1145
            (Packed53.rangeOne case4MRow_1144_bind)
            (Packed53.rangeSplit 1146
              (Packed53.rangeOne case4MRow_1145_bind)
              (Packed53.rangeOne case4MRow_1146_bind))))
        (Packed53.rangeSplit 1150
          (Packed53.rangeSplit 1148
            (Packed53.rangeOne case4MRow_1147_bind)
            (Packed53.rangeSplit 1149
              (Packed53.rangeOne case4MRow_1148_bind)
              (Packed53.rangeOne case4MRow_1149_bind)))
          (Packed53.rangeSplit 1151
            (Packed53.rangeOne case4MRow_1150_bind)
            (Packed53.rangeSplit 1152
              (Packed53.rangeOne case4MRow_1151_bind)
              (Packed53.rangeOne case4MRow_1152_bind))))))
    (Packed53.rangeSplit 1164
      (Packed53.rangeSplit 1158
        (Packed53.rangeSplit 1155
          (Packed53.rangeSplit 1154
            (Packed53.rangeOne case4MRow_1153_bind)
            (Packed53.rangeOne case4MRow_1154_bind))
          (Packed53.rangeSplit 1156
            (Packed53.rangeOne case4MRow_1155_bind)
            (Packed53.rangeSplit 1157
              (Packed53.rangeOne case4MRow_1156_bind)
              (Packed53.rangeOne case4MRow_1157_bind))))
        (Packed53.rangeSplit 1161
          (Packed53.rangeSplit 1159
            (Packed53.rangeOne case4MRow_1158_bind)
            (Packed53.rangeSplit 1160
              (Packed53.rangeOne case4MRow_1159_bind)
              (Packed53.rangeOne case4MRow_1160_bind)))
          (Packed53.rangeSplit 1162
            (Packed53.rangeOne case4MRow_1161_bind)
            (Packed53.rangeSplit 1163
              (Packed53.rangeOne case4MRow_1162_bind)
              (Packed53.rangeOne case4MRow_1163_bind)))))
      (Packed53.rangeSplit 1170
        (Packed53.rangeSplit 1167
          (Packed53.rangeSplit 1165
            (Packed53.rangeOne case4MRow_1164_bind)
            (Packed53.rangeSplit 1166
              (Packed53.rangeOne case4MRow_1165_bind)
              (Packed53.rangeOne case4MRow_1166_bind)))
          (Packed53.rangeSplit 1168
            (Packed53.rangeOne case4MRow_1167_bind)
            (Packed53.rangeSplit 1169
              (Packed53.rangeOne case4MRow_1168_bind)
              (Packed53.rangeOne case4MRow_1169_bind))))
        (Packed53.rangeSplit 1173
          (Packed53.rangeSplit 1171
            (Packed53.rangeOne case4MRow_1170_bind)
            (Packed53.rangeSplit 1172
              (Packed53.rangeOne case4MRow_1171_bind)
              (Packed53.rangeOne case4MRow_1172_bind)))
          (Packed53.rangeSplit 1174
            (Packed53.rangeOne case4MRow_1173_bind)
            (Packed53.rangeSplit 1175
              (Packed53.rangeOne case4MRow_1174_bind)
              (Packed53.rangeOne case4MRow_1175_bind)))))))

theorem case4Row_ok_c32 (i : ℕ) (h1 : 1131 ≤ i) (h2 : i < 1176) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_32.getD (i - 1131) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1153
    (Packed53.rangeSplit 1142
      (Packed53.rangeSplit 1136
        (Packed53.rangeSplit 1133
          (Packed53.rangeSplit 1132
            (Packed53.rangeOne case4Row_1131_ok)
            (Packed53.rangeOne case4Row_1132_ok))
          (Packed53.rangeSplit 1134
            (Packed53.rangeOne case4Row_1133_ok)
            (Packed53.rangeSplit 1135
              (Packed53.rangeOne case4Row_1134_ok)
              (Packed53.rangeOne case4Row_1135_ok))))
        (Packed53.rangeSplit 1139
          (Packed53.rangeSplit 1137
            (Packed53.rangeOne case4Row_1136_ok)
            (Packed53.rangeSplit 1138
              (Packed53.rangeOne case4Row_1137_ok)
              (Packed53.rangeOne case4Row_1138_ok)))
          (Packed53.rangeSplit 1140
            (Packed53.rangeOne case4Row_1139_ok)
            (Packed53.rangeSplit 1141
              (Packed53.rangeOne case4Row_1140_ok)
              (Packed53.rangeOne case4Row_1141_ok)))))
      (Packed53.rangeSplit 1147
        (Packed53.rangeSplit 1144
          (Packed53.rangeSplit 1143
            (Packed53.rangeOne case4Row_1142_ok)
            (Packed53.rangeOne case4Row_1143_ok))
          (Packed53.rangeSplit 1145
            (Packed53.rangeOne case4Row_1144_ok)
            (Packed53.rangeSplit 1146
              (Packed53.rangeOne case4Row_1145_ok)
              (Packed53.rangeOne case4Row_1146_ok))))
        (Packed53.rangeSplit 1150
          (Packed53.rangeSplit 1148
            (Packed53.rangeOne case4Row_1147_ok)
            (Packed53.rangeSplit 1149
              (Packed53.rangeOne case4Row_1148_ok)
              (Packed53.rangeOne case4Row_1149_ok)))
          (Packed53.rangeSplit 1151
            (Packed53.rangeOne case4Row_1150_ok)
            (Packed53.rangeSplit 1152
              (Packed53.rangeOne case4Row_1151_ok)
              (Packed53.rangeOne case4Row_1152_ok))))))
    (Packed53.rangeSplit 1164
      (Packed53.rangeSplit 1158
        (Packed53.rangeSplit 1155
          (Packed53.rangeSplit 1154
            (Packed53.rangeOne case4Row_1153_ok)
            (Packed53.rangeOne case4Row_1154_ok))
          (Packed53.rangeSplit 1156
            (Packed53.rangeOne case4Row_1155_ok)
            (Packed53.rangeSplit 1157
              (Packed53.rangeOne case4Row_1156_ok)
              (Packed53.rangeOne case4Row_1157_ok))))
        (Packed53.rangeSplit 1161
          (Packed53.rangeSplit 1159
            (Packed53.rangeOne case4Row_1158_ok)
            (Packed53.rangeSplit 1160
              (Packed53.rangeOne case4Row_1159_ok)
              (Packed53.rangeOne case4Row_1160_ok)))
          (Packed53.rangeSplit 1162
            (Packed53.rangeOne case4Row_1161_ok)
            (Packed53.rangeSplit 1163
              (Packed53.rangeOne case4Row_1162_ok)
              (Packed53.rangeOne case4Row_1163_ok)))))
      (Packed53.rangeSplit 1170
        (Packed53.rangeSplit 1167
          (Packed53.rangeSplit 1165
            (Packed53.rangeOne case4Row_1164_ok)
            (Packed53.rangeSplit 1166
              (Packed53.rangeOne case4Row_1165_ok)
              (Packed53.rangeOne case4Row_1166_ok)))
          (Packed53.rangeSplit 1168
            (Packed53.rangeOne case4Row_1167_ok)
            (Packed53.rangeSplit 1169
              (Packed53.rangeOne case4Row_1168_ok)
              (Packed53.rangeOne case4Row_1169_ok))))
        (Packed53.rangeSplit 1173
          (Packed53.rangeSplit 1171
            (Packed53.rangeOne case4Row_1170_ok)
            (Packed53.rangeSplit 1172
              (Packed53.rangeOne case4Row_1171_ok)
              (Packed53.rangeOne case4Row_1172_ok)))
          (Packed53.rangeSplit 1174
            (Packed53.rangeOne case4Row_1173_ok)
            (Packed53.rangeSplit 1175
              (Packed53.rangeOne case4Row_1174_ok)
              (Packed53.rangeOne case4Row_1175_ok)))))))

end Conjectures.Erdos.P931
