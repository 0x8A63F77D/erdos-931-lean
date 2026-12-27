module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1160 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1160_bind : case9MRow_1160 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1160_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1160 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1160_ok : checkLimbsB 32 4294967296 1009 1919 1160 0 (spComb 0 case9MRow_1160 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1161 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1161_bind : case9MRow_1161 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1161_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1161 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1161_ok : checkLimbsB 32 4294967296 1009 1919 1161 0 (spComb 0 case9MRow_1161 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1162 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1162_bind : case9MRow_1162 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1162_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1162 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1162_ok : checkLimbsB 32 4294967296 1009 1919 1162 0 (spComb 0 case9MRow_1162 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1163 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1163_bind : case9MRow_1163 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1163_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1163 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1163_ok : checkLimbsB 32 4294967296 1009 1919 1163 0 (spComb 0 case9MRow_1163 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1164 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1164_bind : case9MRow_1164 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1164_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1164 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1164_ok : checkLimbsB 32 4294967296 1009 1919 1164 0 (spComb 0 case9MRow_1164 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1165 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1165_bind : case9MRow_1165 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1165_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1165 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1165_ok : checkLimbsB 32 4294967296 1009 1919 1165 0 (spComb 0 case9MRow_1165 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1166 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1166_bind : case9MRow_1166 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1166_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1166 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1166_ok : checkLimbsB 32 4294967296 1009 1919 1166 0 (spComb 0 case9MRow_1166 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1167 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1167_bind : case9MRow_1167 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1167_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1167 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1167_ok : checkLimbsB 32 4294967296 1009 1919 1167 0 (spComb 0 case9MRow_1167 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1168 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1168_bind : case9MRow_1168 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1168_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1168 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1168_ok : checkLimbsB 32 4294967296 1009 1919 1168 0 (spComb 0 case9MRow_1168 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1169 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1169_bind : case9MRow_1169 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1169_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1169 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1169_ok : checkLimbsB 32 4294967296 1009 1919 1169 0 (spComb 0 case9MRow_1169 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1170 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1170_bind : case9MRow_1170 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1170_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1170 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1170_ok : checkLimbsB 32 4294967296 1009 1919 1170 0 (spComb 0 case9MRow_1170 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1171 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1171_bind : case9MRow_1171 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1171_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1171 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1171_ok : checkLimbsB 32 4294967296 1009 1919 1171 0 (spComb 0 case9MRow_1171 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1172 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1172_bind : case9MRow_1172 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1172_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1172 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1172_ok : checkLimbsB 32 4294967296 1009 1919 1172 0 (spComb 0 case9MRow_1172 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1173 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1173_bind : case9MRow_1173 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1173_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1173 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1173_ok : checkLimbsB 32 4294967296 1009 1919 1173 0 (spComb 0 case9MRow_1173 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1174 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1174_bind : case9MRow_1174 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1174_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1174 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1174_ok : checkLimbsB 32 4294967296 1009 1919 1174 0 (spComb 0 case9MRow_1174 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1175 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1175_bind : case9MRow_1175 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1175_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1175 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1175_ok : checkLimbsB 32 4294967296 1009 1919 1175 0 (spComb 0 case9MRow_1175 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1176 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1176_bind : case9MRow_1176 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1176_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1176 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1176_ok : checkLimbsB 32 4294967296 1009 1919 1176 0 (spComb 0 case9MRow_1176 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1177 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1177_bind : case9MRow_1177 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1177_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1177 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1177_ok : checkLimbsB 32 4294967296 1009 1919 1177 0 (spComb 0 case9MRow_1177 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1178 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1178_bind : case9MRow_1178 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1178_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1178 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1178_ok : checkLimbsB 32 4294967296 1009 1919 1178 0 (spComb 0 case9MRow_1178 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1179 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1179_bind : case9MRow_1179 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1179_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1179 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1179_ok : checkLimbsB 32 4294967296 1009 1919 1179 0 (spComb 0 case9MRow_1179 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1180 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1180_bind : case9MRow_1180 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1180_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1180 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1180_ok : checkLimbsB 32 4294967296 1009 1919 1180 0 (spComb 0 case9MRow_1180 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1181 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1181_bind : case9MRow_1181 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1181_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1181 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1181_ok : checkLimbsB 32 4294967296 1009 1919 1181 0 (spComb 0 case9MRow_1181 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1182 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1182_bind : case9MRow_1182 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1182_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1182 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1182_ok : checkLimbsB 32 4294967296 1009 1919 1182 0 (spComb 0 case9MRow_1182 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1183 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1183_bind : case9MRow_1183 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1183_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1183 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1183_ok : checkLimbsB 32 4294967296 1009 1919 1183 0 (spComb 0 case9MRow_1183 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1184 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1184_bind : case9MRow_1184 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1184_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1184 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1184_ok : checkLimbsB 32 4294967296 1009 1919 1184 0 (spComb 0 case9MRow_1184 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1185 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1185_bind : case9MRow_1185 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1185_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1185 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1185_ok : checkLimbsB 32 4294967296 1009 1919 1185 0 (spComb 0 case9MRow_1185 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1186 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1186_bind : case9MRow_1186 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1186_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1186 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1186_ok : checkLimbsB 32 4294967296 1009 1919 1186 0 (spComb 0 case9MRow_1186 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1187 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1187_bind : case9MRow_1187 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1187_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1187 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1187_ok : checkLimbsB 32 4294967296 1009 1919 1187 0 (spComb 0 case9MRow_1187 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1188 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1188_bind : case9MRow_1188 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1188_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1188 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1188_ok : checkLimbsB 32 4294967296 1009 1919 1188 0 (spComb 0 case9MRow_1188 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1189 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1189_bind : case9MRow_1189 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1189_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1189 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1189_ok : checkLimbsB 32 4294967296 1009 1919 1189 0 (spComb 0 case9MRow_1189 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1190 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1190_bind : case9MRow_1190 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1190_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1190 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1190_ok : checkLimbsB 32 4294967296 1009 1919 1190 0 (spComb 0 case9MRow_1190 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1191 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1191_bind : case9MRow_1191 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1191_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1191 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1191_ok : checkLimbsB 32 4294967296 1009 1919 1191 0 (spComb 0 case9MRow_1191 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1192 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1192_bind : case9MRow_1192 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1192_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1192 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1192_ok : checkLimbsB 32 4294967296 1009 1919 1192 0 (spComb 0 case9MRow_1192 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1193 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1193_bind : case9MRow_1193 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1193_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1193 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1193_ok : checkLimbsB 32 4294967296 1009 1919 1193 0 (spComb 0 case9MRow_1193 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1194 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1194_bind : case9MRow_1194 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1194_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1194 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1194_ok : checkLimbsB 32 4294967296 1009 1919 1194 0 (spComb 0 case9MRow_1194 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1195 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1195_bind : case9MRow_1195 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1195_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1195 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1195_ok : checkLimbsB 32 4294967296 1009 1919 1195 0 (spComb 0 case9MRow_1195 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1196 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1196_bind : case9MRow_1196 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1196_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1196 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1196_ok : checkLimbsB 32 4294967296 1009 1919 1196 0 (spComb 0 case9MRow_1196 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1197 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1197_bind : case9MRow_1197 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1197_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1197 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1197_ok : checkLimbsB 32 4294967296 1009 1919 1197 0 (spComb 0 case9MRow_1197 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1198 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1198_bind : case9MRow_1198 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1198_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1198 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1198_ok : checkLimbsB 32 4294967296 1009 1919 1198 0 (spComb 0 case9MRow_1198 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1199 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1199_bind : case9MRow_1199 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1199_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1199 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1199_ok : checkLimbsB 32 4294967296 1009 1919 1199 0 (spComb 0 case9MRow_1199 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1200 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1200 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1200_bind : case9MRow_1200 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1200 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1200_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1200 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1200_ok : checkLimbsB 32 4294967296 1009 1919 1200 0 (spComb 0 case9MRow_1200 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1201 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1201 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1201_bind : case9MRow_1201 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1201 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1201_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1201 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1201_ok : checkLimbsB 32 4294967296 1009 1919 1201 0 (spComb 0 case9MRow_1201 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1202 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1202 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1202_bind : case9MRow_1202 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1202 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1202_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1202 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1202_ok : checkLimbsB 32 4294967296 1009 1919 1202 0 (spComb 0 case9MRow_1202 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1203 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1203 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1203_bind : case9MRow_1203 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1203 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1203_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1203 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1203_ok : checkLimbsB 32 4294967296 1009 1919 1203 0 (spComb 0 case9MRow_1203 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1204 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1204 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1204_bind : case9MRow_1204 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1204 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1204_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1204 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1204_ok : checkLimbsB 32 4294967296 1009 1919 1204 0 (spComb 0 case9MRow_1204 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
