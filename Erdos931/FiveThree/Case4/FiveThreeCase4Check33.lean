module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_1176 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1176_bind : case4MRow_1176 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1176_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1176 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1176_ok : checkLimbsB 32 4294967296 1009 1664 1176 0 (spComb 0 case4MRow_1176 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1177 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1177_bind : case4MRow_1177 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1177_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1177 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1177_ok : checkLimbsB 32 4294967296 1009 1664 1177 0 (spComb 0 case4MRow_1177 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1178 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1178_bind : case4MRow_1178 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1178_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1178 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1178_ok : checkLimbsB 32 4294967296 1009 1664 1178 0 (spComb 0 case4MRow_1178 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1179 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1179_bind : case4MRow_1179 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1179_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1179 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1179_ok : checkLimbsB 32 4294967296 1009 1664 1179 0 (spComb 0 case4MRow_1179 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1180 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1180_bind : case4MRow_1180 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1180_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1180 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1180_ok : checkLimbsB 32 4294967296 1009 1664 1180 0 (spComb 0 case4MRow_1180 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1181 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1181_bind : case4MRow_1181 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1181_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1181 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1181_ok : checkLimbsB 32 4294967296 1009 1664 1181 0 (spComb 0 case4MRow_1181 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1182 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1182_bind : case4MRow_1182 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1182_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1182 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1182_ok : checkLimbsB 32 4294967296 1009 1664 1182 0 (spComb 0 case4MRow_1182 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1183 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1183_bind : case4MRow_1183 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1183_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1183 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1183_ok : checkLimbsB 32 4294967296 1009 1664 1183 0 (spComb 0 case4MRow_1183 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1184 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1184_bind : case4MRow_1184 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1184_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1184 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1184_ok : checkLimbsB 32 4294967296 1009 1664 1184 0 (spComb 0 case4MRow_1184 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1185 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1185_bind : case4MRow_1185 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1185_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1185 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1185_ok : checkLimbsB 32 4294967296 1009 1664 1185 0 (spComb 0 case4MRow_1185 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1186 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1186_bind : case4MRow_1186 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1186_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1186 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1186_ok : checkLimbsB 32 4294967296 1009 1664 1186 0 (spComb 0 case4MRow_1186 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1187 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1187_bind : case4MRow_1187 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1187_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1187 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1187_ok : checkLimbsB 32 4294967296 1009 1664 1187 0 (spComb 0 case4MRow_1187 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1188 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1188_bind : case4MRow_1188 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1188_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1188 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1188_ok : checkLimbsB 32 4294967296 1009 1664 1188 0 (spComb 0 case4MRow_1188 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1189 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1189_bind : case4MRow_1189 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1189_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1189 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1189_ok : checkLimbsB 32 4294967296 1009 1664 1189 0 (spComb 0 case4MRow_1189 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1190 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1190_bind : case4MRow_1190 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1190_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1190 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1190_ok : checkLimbsB 32 4294967296 1009 1664 1190 0 (spComb 0 case4MRow_1190 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1191 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1191_bind : case4MRow_1191 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1191_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1191 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1191_ok : checkLimbsB 32 4294967296 1009 1664 1191 0 (spComb 0 case4MRow_1191 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1192 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1192_bind : case4MRow_1192 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1192_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1192 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1192_ok : checkLimbsB 32 4294967296 1009 1664 1192 0 (spComb 0 case4MRow_1192 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1193 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1193_bind : case4MRow_1193 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1193_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1193 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1193_ok : checkLimbsB 32 4294967296 1009 1664 1193 0 (spComb 0 case4MRow_1193 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1194 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1194_bind : case4MRow_1194 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1194_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1194 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1194_ok : checkLimbsB 32 4294967296 1009 1664 1194 0 (spComb 0 case4MRow_1194 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1195 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1195_bind : case4MRow_1195 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1195_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1195 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1195_ok : checkLimbsB 32 4294967296 1009 1664 1195 0 (spComb 0 case4MRow_1195 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1196 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1196_bind : case4MRow_1196 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1196_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1196 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1196_ok : checkLimbsB 32 4294967296 1009 1664 1196 0 (spComb 0 case4MRow_1196 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1197 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1197_bind : case4MRow_1197 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1197_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1197 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1197_ok : checkLimbsB 32 4294967296 1009 1664 1197 0 (spComb 0 case4MRow_1197 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1198 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1198_bind : case4MRow_1198 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1198_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1198 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1198_ok : checkLimbsB 32 4294967296 1009 1664 1198 0 (spComb 0 case4MRow_1198 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1199 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1199_bind : case4MRow_1199 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1199_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1199 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1199_ok : checkLimbsB 32 4294967296 1009 1664 1199 0 (spComb 0 case4MRow_1199 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1200 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1200 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1200_bind : case4MRow_1200 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1200 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1200_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1200 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1200_ok : checkLimbsB 32 4294967296 1009 1664 1200 0 (spComb 0 case4MRow_1200 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1201 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1201 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1201_bind : case4MRow_1201 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1201 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1201_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1201 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1201_ok : checkLimbsB 32 4294967296 1009 1664 1201 0 (spComb 0 case4MRow_1201 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1202 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1202 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1202_bind : case4MRow_1202 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1202 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1202_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1202 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1202_ok : checkLimbsB 32 4294967296 1009 1664 1202 0 (spComb 0 case4MRow_1202 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1203 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1203 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1203_bind : case4MRow_1203 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1203 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1203_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1203 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1203_ok : checkLimbsB 32 4294967296 1009 1664 1203 0 (spComb 0 case4MRow_1203 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1204 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1204 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1204_bind : case4MRow_1204 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1204 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1204_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1204 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1204_ok : checkLimbsB 32 4294967296 1009 1664 1204 0 (spComb 0 case4MRow_1204 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1205 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1205 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1205_bind : case4MRow_1205 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1205 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1205_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1205 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1205_ok : checkLimbsB 32 4294967296 1009 1664 1205 0 (spComb 0 case4MRow_1205 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1206 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1206 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1206_bind : case4MRow_1206 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1206 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1206_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1206 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1206_ok : checkLimbsB 32 4294967296 1009 1664 1206 0 (spComb 0 case4MRow_1206 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1207 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1207 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1207_bind : case4MRow_1207 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1207 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1207_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1207 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1207_ok : checkLimbsB 32 4294967296 1009 1664 1207 0 (spComb 0 case4MRow_1207 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1208 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1208 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1208_bind : case4MRow_1208 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1208 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1208_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1208 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1208_ok : checkLimbsB 32 4294967296 1009 1664 1208 0 (spComb 0 case4MRow_1208 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1209 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1209 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1209_bind : case4MRow_1209 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1209 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1209_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1209 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1209_ok : checkLimbsB 32 4294967296 1009 1664 1209 0 (spComb 0 case4MRow_1209 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1210 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1210 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1210_bind : case4MRow_1210 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1210 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1210_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1210 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1210_ok : checkLimbsB 32 4294967296 1009 1664 1210 0 (spComb 0 case4MRow_1210 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1211 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1211 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1211_bind : case4MRow_1211 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1211 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1211_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1211 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1211_ok : checkLimbsB 32 4294967296 1009 1664 1211 0 (spComb 0 case4MRow_1211 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1212 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1212 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1212_bind : case4MRow_1212 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1212 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1212_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1212 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1212_ok : checkLimbsB 32 4294967296 1009 1664 1212 0 (spComb 0 case4MRow_1212 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1213 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1213 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1213_bind : case4MRow_1213 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1213 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1213_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1213 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1213_ok : checkLimbsB 32 4294967296 1009 1664 1213 0 (spComb 0 case4MRow_1213 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1214 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1214 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1214_bind : case4MRow_1214 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1214 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1214_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1214 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1214_ok : checkLimbsB 32 4294967296 1009 1664 1214 0 (spComb 0 case4MRow_1214 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1215 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1215 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1215_bind : case4MRow_1215 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1215 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1215_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1215 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1215_ok : checkLimbsB 32 4294967296 1009 1664 1215 0 (spComb 0 case4MRow_1215 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1216 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1216 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1216_bind : case4MRow_1216 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1216 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1216_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1216 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1216_ok : checkLimbsB 32 4294967296 1009 1664 1216 0 (spComb 0 case4MRow_1216 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1217 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1217 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1217_bind : case4MRow_1217 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1217 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1217_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1217 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1217_ok : checkLimbsB 32 4294967296 1009 1664 1217 0 (spComb 0 case4MRow_1217 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1218 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1218 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1218_bind : case4MRow_1218 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1218 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1218_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1218 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1218_ok : checkLimbsB 32 4294967296 1009 1664 1218 0 (spComb 0 case4MRow_1218 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1219 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1219 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1219_bind : case4MRow_1219 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1219 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1219_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1219 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1219_ok : checkLimbsB 32 4294967296 1009 1664 1219 0 (spComb 0 case4MRow_1219 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1220 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1220 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1220_bind : case4MRow_1220 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1220 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1220_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1220 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1220_ok : checkLimbsB 32 4294967296 1009 1664 1220 0 (spComb 0 case4MRow_1220 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_33 : List (List ℕ) := [
  case4MRow_1176, case4MRow_1177, case4MRow_1178, case4MRow_1179, case4MRow_1180, case4MRow_1181, case4MRow_1182, case4MRow_1183,
  case4MRow_1184, case4MRow_1185, case4MRow_1186, case4MRow_1187, case4MRow_1188, case4MRow_1189, case4MRow_1190, case4MRow_1191,
  case4MRow_1192, case4MRow_1193, case4MRow_1194, case4MRow_1195, case4MRow_1196, case4MRow_1197, case4MRow_1198, case4MRow_1199,
  case4MRow_1200, case4MRow_1201, case4MRow_1202, case4MRow_1203, case4MRow_1204, case4MRow_1205, case4MRow_1206, case4MRow_1207,
  case4MRow_1208, case4MRow_1209, case4MRow_1210, case4MRow_1211, case4MRow_1212, case4MRow_1213, case4MRow_1214, case4MRow_1215,
  case4MRow_1216, case4MRow_1217, case4MRow_1218, case4MRow_1219, case4MRow_1220
]
theorem case4MRows_33_len : case4MRows_33.length = 45 := by simp only [case4MRows_33, List.length_cons, List.length_nil]

theorem case4NBound_c33 (i : ℕ) (h1 : 1176 ≤ i) (h2 : i < 1221) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1198
    (Packed53.rangeSplit 1187
      (Packed53.rangeSplit 1181
        (Packed53.rangeSplit 1178
          (Packed53.rangeSplit 1177
            (Packed53.rangeOne case4NBound_1176_ok)
            (Packed53.rangeOne case4NBound_1177_ok))
          (Packed53.rangeSplit 1179
            (Packed53.rangeOne case4NBound_1178_ok)
            (Packed53.rangeSplit 1180
              (Packed53.rangeOne case4NBound_1179_ok)
              (Packed53.rangeOne case4NBound_1180_ok))))
        (Packed53.rangeSplit 1184
          (Packed53.rangeSplit 1182
            (Packed53.rangeOne case4NBound_1181_ok)
            (Packed53.rangeSplit 1183
              (Packed53.rangeOne case4NBound_1182_ok)
              (Packed53.rangeOne case4NBound_1183_ok)))
          (Packed53.rangeSplit 1185
            (Packed53.rangeOne case4NBound_1184_ok)
            (Packed53.rangeSplit 1186
              (Packed53.rangeOne case4NBound_1185_ok)
              (Packed53.rangeOne case4NBound_1186_ok)))))
      (Packed53.rangeSplit 1192
        (Packed53.rangeSplit 1189
          (Packed53.rangeSplit 1188
            (Packed53.rangeOne case4NBound_1187_ok)
            (Packed53.rangeOne case4NBound_1188_ok))
          (Packed53.rangeSplit 1190
            (Packed53.rangeOne case4NBound_1189_ok)
            (Packed53.rangeSplit 1191
              (Packed53.rangeOne case4NBound_1190_ok)
              (Packed53.rangeOne case4NBound_1191_ok))))
        (Packed53.rangeSplit 1195
          (Packed53.rangeSplit 1193
            (Packed53.rangeOne case4NBound_1192_ok)
            (Packed53.rangeSplit 1194
              (Packed53.rangeOne case4NBound_1193_ok)
              (Packed53.rangeOne case4NBound_1194_ok)))
          (Packed53.rangeSplit 1196
            (Packed53.rangeOne case4NBound_1195_ok)
            (Packed53.rangeSplit 1197
              (Packed53.rangeOne case4NBound_1196_ok)
              (Packed53.rangeOne case4NBound_1197_ok))))))
    (Packed53.rangeSplit 1209
      (Packed53.rangeSplit 1203
        (Packed53.rangeSplit 1200
          (Packed53.rangeSplit 1199
            (Packed53.rangeOne case4NBound_1198_ok)
            (Packed53.rangeOne case4NBound_1199_ok))
          (Packed53.rangeSplit 1201
            (Packed53.rangeOne case4NBound_1200_ok)
            (Packed53.rangeSplit 1202
              (Packed53.rangeOne case4NBound_1201_ok)
              (Packed53.rangeOne case4NBound_1202_ok))))
        (Packed53.rangeSplit 1206
          (Packed53.rangeSplit 1204
            (Packed53.rangeOne case4NBound_1203_ok)
            (Packed53.rangeSplit 1205
              (Packed53.rangeOne case4NBound_1204_ok)
              (Packed53.rangeOne case4NBound_1205_ok)))
          (Packed53.rangeSplit 1207
            (Packed53.rangeOne case4NBound_1206_ok)
            (Packed53.rangeSplit 1208
              (Packed53.rangeOne case4NBound_1207_ok)
              (Packed53.rangeOne case4NBound_1208_ok)))))
      (Packed53.rangeSplit 1215
        (Packed53.rangeSplit 1212
          (Packed53.rangeSplit 1210
            (Packed53.rangeOne case4NBound_1209_ok)
            (Packed53.rangeSplit 1211
              (Packed53.rangeOne case4NBound_1210_ok)
              (Packed53.rangeOne case4NBound_1211_ok)))
          (Packed53.rangeSplit 1213
            (Packed53.rangeOne case4NBound_1212_ok)
            (Packed53.rangeSplit 1214
              (Packed53.rangeOne case4NBound_1213_ok)
              (Packed53.rangeOne case4NBound_1214_ok))))
        (Packed53.rangeSplit 1218
          (Packed53.rangeSplit 1216
            (Packed53.rangeOne case4NBound_1215_ok)
            (Packed53.rangeSplit 1217
              (Packed53.rangeOne case4NBound_1216_ok)
              (Packed53.rangeOne case4NBound_1217_ok)))
          (Packed53.rangeSplit 1219
            (Packed53.rangeOne case4NBound_1218_ok)
            (Packed53.rangeSplit 1220
              (Packed53.rangeOne case4NBound_1219_ok)
              (Packed53.rangeOne case4NBound_1220_ok)))))))

theorem case4MRow_bind_c33 (i : ℕ) (h1 : 1176 ≤ i) (h2 : i < 1221) :
    case4MRows_33.getD (i - 1176) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1198
    (Packed53.rangeSplit 1187
      (Packed53.rangeSplit 1181
        (Packed53.rangeSplit 1178
          (Packed53.rangeSplit 1177
            (Packed53.rangeOne case4MRow_1176_bind)
            (Packed53.rangeOne case4MRow_1177_bind))
          (Packed53.rangeSplit 1179
            (Packed53.rangeOne case4MRow_1178_bind)
            (Packed53.rangeSplit 1180
              (Packed53.rangeOne case4MRow_1179_bind)
              (Packed53.rangeOne case4MRow_1180_bind))))
        (Packed53.rangeSplit 1184
          (Packed53.rangeSplit 1182
            (Packed53.rangeOne case4MRow_1181_bind)
            (Packed53.rangeSplit 1183
              (Packed53.rangeOne case4MRow_1182_bind)
              (Packed53.rangeOne case4MRow_1183_bind)))
          (Packed53.rangeSplit 1185
            (Packed53.rangeOne case4MRow_1184_bind)
            (Packed53.rangeSplit 1186
              (Packed53.rangeOne case4MRow_1185_bind)
              (Packed53.rangeOne case4MRow_1186_bind)))))
      (Packed53.rangeSplit 1192
        (Packed53.rangeSplit 1189
          (Packed53.rangeSplit 1188
            (Packed53.rangeOne case4MRow_1187_bind)
            (Packed53.rangeOne case4MRow_1188_bind))
          (Packed53.rangeSplit 1190
            (Packed53.rangeOne case4MRow_1189_bind)
            (Packed53.rangeSplit 1191
              (Packed53.rangeOne case4MRow_1190_bind)
              (Packed53.rangeOne case4MRow_1191_bind))))
        (Packed53.rangeSplit 1195
          (Packed53.rangeSplit 1193
            (Packed53.rangeOne case4MRow_1192_bind)
            (Packed53.rangeSplit 1194
              (Packed53.rangeOne case4MRow_1193_bind)
              (Packed53.rangeOne case4MRow_1194_bind)))
          (Packed53.rangeSplit 1196
            (Packed53.rangeOne case4MRow_1195_bind)
            (Packed53.rangeSplit 1197
              (Packed53.rangeOne case4MRow_1196_bind)
              (Packed53.rangeOne case4MRow_1197_bind))))))
    (Packed53.rangeSplit 1209
      (Packed53.rangeSplit 1203
        (Packed53.rangeSplit 1200
          (Packed53.rangeSplit 1199
            (Packed53.rangeOne case4MRow_1198_bind)
            (Packed53.rangeOne case4MRow_1199_bind))
          (Packed53.rangeSplit 1201
            (Packed53.rangeOne case4MRow_1200_bind)
            (Packed53.rangeSplit 1202
              (Packed53.rangeOne case4MRow_1201_bind)
              (Packed53.rangeOne case4MRow_1202_bind))))
        (Packed53.rangeSplit 1206
          (Packed53.rangeSplit 1204
            (Packed53.rangeOne case4MRow_1203_bind)
            (Packed53.rangeSplit 1205
              (Packed53.rangeOne case4MRow_1204_bind)
              (Packed53.rangeOne case4MRow_1205_bind)))
          (Packed53.rangeSplit 1207
            (Packed53.rangeOne case4MRow_1206_bind)
            (Packed53.rangeSplit 1208
              (Packed53.rangeOne case4MRow_1207_bind)
              (Packed53.rangeOne case4MRow_1208_bind)))))
      (Packed53.rangeSplit 1215
        (Packed53.rangeSplit 1212
          (Packed53.rangeSplit 1210
            (Packed53.rangeOne case4MRow_1209_bind)
            (Packed53.rangeSplit 1211
              (Packed53.rangeOne case4MRow_1210_bind)
              (Packed53.rangeOne case4MRow_1211_bind)))
          (Packed53.rangeSplit 1213
            (Packed53.rangeOne case4MRow_1212_bind)
            (Packed53.rangeSplit 1214
              (Packed53.rangeOne case4MRow_1213_bind)
              (Packed53.rangeOne case4MRow_1214_bind))))
        (Packed53.rangeSplit 1218
          (Packed53.rangeSplit 1216
            (Packed53.rangeOne case4MRow_1215_bind)
            (Packed53.rangeSplit 1217
              (Packed53.rangeOne case4MRow_1216_bind)
              (Packed53.rangeOne case4MRow_1217_bind)))
          (Packed53.rangeSplit 1219
            (Packed53.rangeOne case4MRow_1218_bind)
            (Packed53.rangeSplit 1220
              (Packed53.rangeOne case4MRow_1219_bind)
              (Packed53.rangeOne case4MRow_1220_bind)))))))

theorem case4Row_ok_c33 (i : ℕ) (h1 : 1176 ≤ i) (h2 : i < 1221) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_33.getD (i - 1176) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1198
    (Packed53.rangeSplit 1187
      (Packed53.rangeSplit 1181
        (Packed53.rangeSplit 1178
          (Packed53.rangeSplit 1177
            (Packed53.rangeOne case4Row_1176_ok)
            (Packed53.rangeOne case4Row_1177_ok))
          (Packed53.rangeSplit 1179
            (Packed53.rangeOne case4Row_1178_ok)
            (Packed53.rangeSplit 1180
              (Packed53.rangeOne case4Row_1179_ok)
              (Packed53.rangeOne case4Row_1180_ok))))
        (Packed53.rangeSplit 1184
          (Packed53.rangeSplit 1182
            (Packed53.rangeOne case4Row_1181_ok)
            (Packed53.rangeSplit 1183
              (Packed53.rangeOne case4Row_1182_ok)
              (Packed53.rangeOne case4Row_1183_ok)))
          (Packed53.rangeSplit 1185
            (Packed53.rangeOne case4Row_1184_ok)
            (Packed53.rangeSplit 1186
              (Packed53.rangeOne case4Row_1185_ok)
              (Packed53.rangeOne case4Row_1186_ok)))))
      (Packed53.rangeSplit 1192
        (Packed53.rangeSplit 1189
          (Packed53.rangeSplit 1188
            (Packed53.rangeOne case4Row_1187_ok)
            (Packed53.rangeOne case4Row_1188_ok))
          (Packed53.rangeSplit 1190
            (Packed53.rangeOne case4Row_1189_ok)
            (Packed53.rangeSplit 1191
              (Packed53.rangeOne case4Row_1190_ok)
              (Packed53.rangeOne case4Row_1191_ok))))
        (Packed53.rangeSplit 1195
          (Packed53.rangeSplit 1193
            (Packed53.rangeOne case4Row_1192_ok)
            (Packed53.rangeSplit 1194
              (Packed53.rangeOne case4Row_1193_ok)
              (Packed53.rangeOne case4Row_1194_ok)))
          (Packed53.rangeSplit 1196
            (Packed53.rangeOne case4Row_1195_ok)
            (Packed53.rangeSplit 1197
              (Packed53.rangeOne case4Row_1196_ok)
              (Packed53.rangeOne case4Row_1197_ok))))))
    (Packed53.rangeSplit 1209
      (Packed53.rangeSplit 1203
        (Packed53.rangeSplit 1200
          (Packed53.rangeSplit 1199
            (Packed53.rangeOne case4Row_1198_ok)
            (Packed53.rangeOne case4Row_1199_ok))
          (Packed53.rangeSplit 1201
            (Packed53.rangeOne case4Row_1200_ok)
            (Packed53.rangeSplit 1202
              (Packed53.rangeOne case4Row_1201_ok)
              (Packed53.rangeOne case4Row_1202_ok))))
        (Packed53.rangeSplit 1206
          (Packed53.rangeSplit 1204
            (Packed53.rangeOne case4Row_1203_ok)
            (Packed53.rangeSplit 1205
              (Packed53.rangeOne case4Row_1204_ok)
              (Packed53.rangeOne case4Row_1205_ok)))
          (Packed53.rangeSplit 1207
            (Packed53.rangeOne case4Row_1206_ok)
            (Packed53.rangeSplit 1208
              (Packed53.rangeOne case4Row_1207_ok)
              (Packed53.rangeOne case4Row_1208_ok)))))
      (Packed53.rangeSplit 1215
        (Packed53.rangeSplit 1212
          (Packed53.rangeSplit 1210
            (Packed53.rangeOne case4Row_1209_ok)
            (Packed53.rangeSplit 1211
              (Packed53.rangeOne case4Row_1210_ok)
              (Packed53.rangeOne case4Row_1211_ok)))
          (Packed53.rangeSplit 1213
            (Packed53.rangeOne case4Row_1212_ok)
            (Packed53.rangeSplit 1214
              (Packed53.rangeOne case4Row_1213_ok)
              (Packed53.rangeOne case4Row_1214_ok))))
        (Packed53.rangeSplit 1218
          (Packed53.rangeSplit 1216
            (Packed53.rangeOne case4Row_1215_ok)
            (Packed53.rangeSplit 1217
              (Packed53.rangeOne case4Row_1216_ok)
              (Packed53.rangeOne case4Row_1217_ok)))
          (Packed53.rangeSplit 1219
            (Packed53.rangeOne case4Row_1218_ok)
            (Packed53.rangeSplit 1220
              (Packed53.rangeOne case4Row_1219_ok)
              (Packed53.rangeOne case4Row_1220_ok)))))))

end Conjectures.Erdos.P931
