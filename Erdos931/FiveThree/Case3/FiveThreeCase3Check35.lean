module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_1183 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1183_bind : case3MRow_1183 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1183_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1183 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1183_ok : checkLimbsB 32 4294967296 1009 1649 1183 0 (spComb 0 case3MRow_1183 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1184 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1184_bind : case3MRow_1184 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1184_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1184 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1184_ok : checkLimbsB 32 4294967296 1009 1649 1184 0 (spComb 0 case3MRow_1184 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1185 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1185_bind : case3MRow_1185 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1185_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1185 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1185_ok : checkLimbsB 32 4294967296 1009 1649 1185 0 (spComb 0 case3MRow_1185 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1186 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1186_bind : case3MRow_1186 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1186_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1186 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1186_ok : checkLimbsB 32 4294967296 1009 1649 1186 0 (spComb 0 case3MRow_1186 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1187 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1187_bind : case3MRow_1187 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1187_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1187 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1187_ok : checkLimbsB 32 4294967296 1009 1649 1187 0 (spComb 0 case3MRow_1187 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1188 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1188_bind : case3MRow_1188 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1188_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1188 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1188_ok : checkLimbsB 32 4294967296 1009 1649 1188 0 (spComb 0 case3MRow_1188 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1189 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1189_bind : case3MRow_1189 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1189_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1189 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1189_ok : checkLimbsB 32 4294967296 1009 1649 1189 0 (spComb 0 case3MRow_1189 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1190 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1190_bind : case3MRow_1190 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1190_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1190 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1190_ok : checkLimbsB 32 4294967296 1009 1649 1190 0 (spComb 0 case3MRow_1190 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1191 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1191_bind : case3MRow_1191 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1191_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1191 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1191_ok : checkLimbsB 32 4294967296 1009 1649 1191 0 (spComb 0 case3MRow_1191 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1192 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1192_bind : case3MRow_1192 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1192_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1192 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1192_ok : checkLimbsB 32 4294967296 1009 1649 1192 0 (spComb 0 case3MRow_1192 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1193 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1193_bind : case3MRow_1193 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1193_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1193 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1193_ok : checkLimbsB 32 4294967296 1009 1649 1193 0 (spComb 0 case3MRow_1193 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1194 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1194_bind : case3MRow_1194 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1194_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1194 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1194_ok : checkLimbsB 32 4294967296 1009 1649 1194 0 (spComb 0 case3MRow_1194 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1195 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1195_bind : case3MRow_1195 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1195_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1195 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1195_ok : checkLimbsB 32 4294967296 1009 1649 1195 0 (spComb 0 case3MRow_1195 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1196 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1196_bind : case3MRow_1196 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1196_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1196 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1196_ok : checkLimbsB 32 4294967296 1009 1649 1196 0 (spComb 0 case3MRow_1196 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1197 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1197_bind : case3MRow_1197 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1197_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1197 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1197_ok : checkLimbsB 32 4294967296 1009 1649 1197 0 (spComb 0 case3MRow_1197 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1198 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1198_bind : case3MRow_1198 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1198_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1198 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1198_ok : checkLimbsB 32 4294967296 1009 1649 1198 0 (spComb 0 case3MRow_1198 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1199 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1199_bind : case3MRow_1199 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1199_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1199 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1199_ok : checkLimbsB 32 4294967296 1009 1649 1199 0 (spComb 0 case3MRow_1199 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1200 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1200 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1200_bind : case3MRow_1200 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1200 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1200_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1200 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1200_ok : checkLimbsB 32 4294967296 1009 1649 1200 0 (spComb 0 case3MRow_1200 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1201 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1201 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1201_bind : case3MRow_1201 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1201 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1201_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1201 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1201_ok : checkLimbsB 32 4294967296 1009 1649 1201 0 (spComb 0 case3MRow_1201 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1202 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1202 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1202_bind : case3MRow_1202 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1202 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1202_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1202 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1202_ok : checkLimbsB 32 4294967296 1009 1649 1202 0 (spComb 0 case3MRow_1202 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1203 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1203 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1203_bind : case3MRow_1203 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1203 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1203_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1203 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1203_ok : checkLimbsB 32 4294967296 1009 1649 1203 0 (spComb 0 case3MRow_1203 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1204 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1204 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1204_bind : case3MRow_1204 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1204 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1204_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1204 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1204_ok : checkLimbsB 32 4294967296 1009 1649 1204 0 (spComb 0 case3MRow_1204 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1205 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1205 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1205_bind : case3MRow_1205 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1205 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1205_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1205 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1205_ok : checkLimbsB 32 4294967296 1009 1649 1205 0 (spComb 0 case3MRow_1205 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1206 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1206 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1206_bind : case3MRow_1206 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1206 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1206_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1206 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1206_ok : checkLimbsB 32 4294967296 1009 1649 1206 0 (spComb 0 case3MRow_1206 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1207 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1207 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1207_bind : case3MRow_1207 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1207 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1207_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1207 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1207_ok : checkLimbsB 32 4294967296 1009 1649 1207 0 (spComb 0 case3MRow_1207 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1208 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1208 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1208_bind : case3MRow_1208 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1208 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1208_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1208 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1208_ok : checkLimbsB 32 4294967296 1009 1649 1208 0 (spComb 0 case3MRow_1208 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1209 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1209 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1209_bind : case3MRow_1209 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1209 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1209_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1209 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1209_ok : checkLimbsB 32 4294967296 1009 1649 1209 0 (spComb 0 case3MRow_1209 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1210 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1210 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1210_bind : case3MRow_1210 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1210 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1210_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1210 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1210_ok : checkLimbsB 32 4294967296 1009 1649 1210 0 (spComb 0 case3MRow_1210 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_35 : List (List ℕ) := [
  case3MRow_1183, case3MRow_1184, case3MRow_1185, case3MRow_1186, case3MRow_1187, case3MRow_1188, case3MRow_1189, case3MRow_1190,
  case3MRow_1191, case3MRow_1192, case3MRow_1193, case3MRow_1194, case3MRow_1195, case3MRow_1196, case3MRow_1197, case3MRow_1198,
  case3MRow_1199, case3MRow_1200, case3MRow_1201, case3MRow_1202, case3MRow_1203, case3MRow_1204, case3MRow_1205, case3MRow_1206,
  case3MRow_1207, case3MRow_1208, case3MRow_1209, case3MRow_1210
]
theorem case3MRows_35_len : case3MRows_35.length = 28 := by simp only [case3MRows_35, List.length_cons, List.length_nil]

theorem case3NBound_c35 (i : ℕ) (h1 : 1183 ≤ i) (h2 : i < 1211) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1197
    (Packed53.rangeSplit 1190
      (Packed53.rangeSplit 1186
        (Packed53.rangeSplit 1184
          (Packed53.rangeOne case3NBound_1183_ok)
          (Packed53.rangeSplit 1185
            (Packed53.rangeOne case3NBound_1184_ok)
            (Packed53.rangeOne case3NBound_1185_ok)))
        (Packed53.rangeSplit 1188
          (Packed53.rangeSplit 1187
            (Packed53.rangeOne case3NBound_1186_ok)
            (Packed53.rangeOne case3NBound_1187_ok))
          (Packed53.rangeSplit 1189
            (Packed53.rangeOne case3NBound_1188_ok)
            (Packed53.rangeOne case3NBound_1189_ok))))
      (Packed53.rangeSplit 1193
        (Packed53.rangeSplit 1191
          (Packed53.rangeOne case3NBound_1190_ok)
          (Packed53.rangeSplit 1192
            (Packed53.rangeOne case3NBound_1191_ok)
            (Packed53.rangeOne case3NBound_1192_ok)))
        (Packed53.rangeSplit 1195
          (Packed53.rangeSplit 1194
            (Packed53.rangeOne case3NBound_1193_ok)
            (Packed53.rangeOne case3NBound_1194_ok))
          (Packed53.rangeSplit 1196
            (Packed53.rangeOne case3NBound_1195_ok)
            (Packed53.rangeOne case3NBound_1196_ok)))))
    (Packed53.rangeSplit 1204
      (Packed53.rangeSplit 1200
        (Packed53.rangeSplit 1198
          (Packed53.rangeOne case3NBound_1197_ok)
          (Packed53.rangeSplit 1199
            (Packed53.rangeOne case3NBound_1198_ok)
            (Packed53.rangeOne case3NBound_1199_ok)))
        (Packed53.rangeSplit 1202
          (Packed53.rangeSplit 1201
            (Packed53.rangeOne case3NBound_1200_ok)
            (Packed53.rangeOne case3NBound_1201_ok))
          (Packed53.rangeSplit 1203
            (Packed53.rangeOne case3NBound_1202_ok)
            (Packed53.rangeOne case3NBound_1203_ok))))
      (Packed53.rangeSplit 1207
        (Packed53.rangeSplit 1205
          (Packed53.rangeOne case3NBound_1204_ok)
          (Packed53.rangeSplit 1206
            (Packed53.rangeOne case3NBound_1205_ok)
            (Packed53.rangeOne case3NBound_1206_ok)))
        (Packed53.rangeSplit 1209
          (Packed53.rangeSplit 1208
            (Packed53.rangeOne case3NBound_1207_ok)
            (Packed53.rangeOne case3NBound_1208_ok))
          (Packed53.rangeSplit 1210
            (Packed53.rangeOne case3NBound_1209_ok)
            (Packed53.rangeOne case3NBound_1210_ok))))))

theorem case3MRow_bind_c35 (i : ℕ) (h1 : 1183 ≤ i) (h2 : i < 1211) :
    case3MRows_35.getD (i - 1183) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1197
    (Packed53.rangeSplit 1190
      (Packed53.rangeSplit 1186
        (Packed53.rangeSplit 1184
          (Packed53.rangeOne case3MRow_1183_bind)
          (Packed53.rangeSplit 1185
            (Packed53.rangeOne case3MRow_1184_bind)
            (Packed53.rangeOne case3MRow_1185_bind)))
        (Packed53.rangeSplit 1188
          (Packed53.rangeSplit 1187
            (Packed53.rangeOne case3MRow_1186_bind)
            (Packed53.rangeOne case3MRow_1187_bind))
          (Packed53.rangeSplit 1189
            (Packed53.rangeOne case3MRow_1188_bind)
            (Packed53.rangeOne case3MRow_1189_bind))))
      (Packed53.rangeSplit 1193
        (Packed53.rangeSplit 1191
          (Packed53.rangeOne case3MRow_1190_bind)
          (Packed53.rangeSplit 1192
            (Packed53.rangeOne case3MRow_1191_bind)
            (Packed53.rangeOne case3MRow_1192_bind)))
        (Packed53.rangeSplit 1195
          (Packed53.rangeSplit 1194
            (Packed53.rangeOne case3MRow_1193_bind)
            (Packed53.rangeOne case3MRow_1194_bind))
          (Packed53.rangeSplit 1196
            (Packed53.rangeOne case3MRow_1195_bind)
            (Packed53.rangeOne case3MRow_1196_bind)))))
    (Packed53.rangeSplit 1204
      (Packed53.rangeSplit 1200
        (Packed53.rangeSplit 1198
          (Packed53.rangeOne case3MRow_1197_bind)
          (Packed53.rangeSplit 1199
            (Packed53.rangeOne case3MRow_1198_bind)
            (Packed53.rangeOne case3MRow_1199_bind)))
        (Packed53.rangeSplit 1202
          (Packed53.rangeSplit 1201
            (Packed53.rangeOne case3MRow_1200_bind)
            (Packed53.rangeOne case3MRow_1201_bind))
          (Packed53.rangeSplit 1203
            (Packed53.rangeOne case3MRow_1202_bind)
            (Packed53.rangeOne case3MRow_1203_bind))))
      (Packed53.rangeSplit 1207
        (Packed53.rangeSplit 1205
          (Packed53.rangeOne case3MRow_1204_bind)
          (Packed53.rangeSplit 1206
            (Packed53.rangeOne case3MRow_1205_bind)
            (Packed53.rangeOne case3MRow_1206_bind)))
        (Packed53.rangeSplit 1209
          (Packed53.rangeSplit 1208
            (Packed53.rangeOne case3MRow_1207_bind)
            (Packed53.rangeOne case3MRow_1208_bind))
          (Packed53.rangeSplit 1210
            (Packed53.rangeOne case3MRow_1209_bind)
            (Packed53.rangeOne case3MRow_1210_bind))))))

theorem case3Row_ok_c35 (i : ℕ) (h1 : 1183 ≤ i) (h2 : i < 1211) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_35.getD (i - 1183) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1197
    (Packed53.rangeSplit 1190
      (Packed53.rangeSplit 1186
        (Packed53.rangeSplit 1184
          (Packed53.rangeOne case3Row_1183_ok)
          (Packed53.rangeSplit 1185
            (Packed53.rangeOne case3Row_1184_ok)
            (Packed53.rangeOne case3Row_1185_ok)))
        (Packed53.rangeSplit 1188
          (Packed53.rangeSplit 1187
            (Packed53.rangeOne case3Row_1186_ok)
            (Packed53.rangeOne case3Row_1187_ok))
          (Packed53.rangeSplit 1189
            (Packed53.rangeOne case3Row_1188_ok)
            (Packed53.rangeOne case3Row_1189_ok))))
      (Packed53.rangeSplit 1193
        (Packed53.rangeSplit 1191
          (Packed53.rangeOne case3Row_1190_ok)
          (Packed53.rangeSplit 1192
            (Packed53.rangeOne case3Row_1191_ok)
            (Packed53.rangeOne case3Row_1192_ok)))
        (Packed53.rangeSplit 1195
          (Packed53.rangeSplit 1194
            (Packed53.rangeOne case3Row_1193_ok)
            (Packed53.rangeOne case3Row_1194_ok))
          (Packed53.rangeSplit 1196
            (Packed53.rangeOne case3Row_1195_ok)
            (Packed53.rangeOne case3Row_1196_ok)))))
    (Packed53.rangeSplit 1204
      (Packed53.rangeSplit 1200
        (Packed53.rangeSplit 1198
          (Packed53.rangeOne case3Row_1197_ok)
          (Packed53.rangeSplit 1199
            (Packed53.rangeOne case3Row_1198_ok)
            (Packed53.rangeOne case3Row_1199_ok)))
        (Packed53.rangeSplit 1202
          (Packed53.rangeSplit 1201
            (Packed53.rangeOne case3Row_1200_ok)
            (Packed53.rangeOne case3Row_1201_ok))
          (Packed53.rangeSplit 1203
            (Packed53.rangeOne case3Row_1202_ok)
            (Packed53.rangeOne case3Row_1203_ok))))
      (Packed53.rangeSplit 1207
        (Packed53.rangeSplit 1205
          (Packed53.rangeOne case3Row_1204_ok)
          (Packed53.rangeSplit 1206
            (Packed53.rangeOne case3Row_1205_ok)
            (Packed53.rangeOne case3Row_1206_ok)))
        (Packed53.rangeSplit 1209
          (Packed53.rangeSplit 1208
            (Packed53.rangeOne case3Row_1207_ok)
            (Packed53.rangeOne case3Row_1208_ok))
          (Packed53.rangeSplit 1210
            (Packed53.rangeOne case3Row_1209_ok)
            (Packed53.rangeOne case3Row_1210_ok))))))

end Conjectures.Erdos.P931
