module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_1251 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1251_bind : case3MRow_1251 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1251_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1251 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1251_ok : checkLimbsB 32 4294967296 1009 1649 1251 0 (spComb 0 case3MRow_1251 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1252 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1252_bind : case3MRow_1252 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1252_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1252 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1252_ok : checkLimbsB 32 4294967296 1009 1649 1252 0 (spComb 0 case3MRow_1252 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1253 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1253_bind : case3MRow_1253 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1253_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1253 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1253_ok : checkLimbsB 32 4294967296 1009 1649 1253 0 (spComb 0 case3MRow_1253 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1254 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1254_bind : case3MRow_1254 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1254_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1254 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1254_ok : checkLimbsB 32 4294967296 1009 1649 1254 0 (spComb 0 case3MRow_1254 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1255 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1255_bind : case3MRow_1255 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1255_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1255 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1255_ok : checkLimbsB 32 4294967296 1009 1649 1255 0 (spComb 0 case3MRow_1255 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1256 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1256_bind : case3MRow_1256 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1256_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1256 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1256_ok : checkLimbsB 32 4294967296 1009 1649 1256 0 (spComb 0 case3MRow_1256 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1257 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1257_bind : case3MRow_1257 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1257_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1257 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1257_ok : checkLimbsB 32 4294967296 1009 1649 1257 0 (spComb 0 case3MRow_1257 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1258 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1258_bind : case3MRow_1258 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1258_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1258 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1258_ok : checkLimbsB 32 4294967296 1009 1649 1258 0 (spComb 0 case3MRow_1258 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1259 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1259_bind : case3MRow_1259 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1259_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1259 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1259_ok : checkLimbsB 32 4294967296 1009 1649 1259 0 (spComb 0 case3MRow_1259 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1260 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1260_bind : case3MRow_1260 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1260_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1260 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1260_ok : checkLimbsB 32 4294967296 1009 1649 1260 0 (spComb 0 case3MRow_1260 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1261 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1261_bind : case3MRow_1261 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1261_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1261 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1261_ok : checkLimbsB 32 4294967296 1009 1649 1261 0 (spComb 0 case3MRow_1261 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1262 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1262_bind : case3MRow_1262 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1262_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1262 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1262_ok : checkLimbsB 32 4294967296 1009 1649 1262 0 (spComb 0 case3MRow_1262 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1263 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1263_bind : case3MRow_1263 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1263_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1263 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1263_ok : checkLimbsB 32 4294967296 1009 1649 1263 0 (spComb 0 case3MRow_1263 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1264 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1264_bind : case3MRow_1264 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1264_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1264 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1264_ok : checkLimbsB 32 4294967296 1009 1649 1264 0 (spComb 0 case3MRow_1264 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1265 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1265_bind : case3MRow_1265 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1265_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1265 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1265_ok : checkLimbsB 32 4294967296 1009 1649 1265 0 (spComb 0 case3MRow_1265 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1266 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1266_bind : case3MRow_1266 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1266_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1266 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1266_ok : checkLimbsB 32 4294967296 1009 1649 1266 0 (spComb 0 case3MRow_1266 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1267 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1267_bind : case3MRow_1267 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1267_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1267 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1267_ok : checkLimbsB 32 4294967296 1009 1649 1267 0 (spComb 0 case3MRow_1267 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1268 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1268_bind : case3MRow_1268 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1268_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1268 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1268_ok : checkLimbsB 32 4294967296 1009 1649 1268 0 (spComb 0 case3MRow_1268 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1269 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1269_bind : case3MRow_1269 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1269_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1269 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1269_ok : checkLimbsB 32 4294967296 1009 1649 1269 0 (spComb 0 case3MRow_1269 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1270 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1270_bind : case3MRow_1270 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1270_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1270 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1270_ok : checkLimbsB 32 4294967296 1009 1649 1270 0 (spComb 0 case3MRow_1270 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1271 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1271_bind : case3MRow_1271 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1271_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1271 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1271_ok : checkLimbsB 32 4294967296 1009 1649 1271 0 (spComb 0 case3MRow_1271 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1272 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1272_bind : case3MRow_1272 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1272_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1272 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1272_ok : checkLimbsB 32 4294967296 1009 1649 1272 0 (spComb 0 case3MRow_1272 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1273 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1273_bind : case3MRow_1273 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1273_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1273 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1273_ok : checkLimbsB 32 4294967296 1009 1649 1273 0 (spComb 0 case3MRow_1273 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1274 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1274_bind : case3MRow_1274 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1274_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1274 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1274_ok : checkLimbsB 32 4294967296 1009 1649 1274 0 (spComb 0 case3MRow_1274 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1275 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1275_bind : case3MRow_1275 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1275_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1275 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1275_ok : checkLimbsB 32 4294967296 1009 1649 1275 0 (spComb 0 case3MRow_1275 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1276 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1276_bind : case3MRow_1276 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1276_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1276 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1276_ok : checkLimbsB 32 4294967296 1009 1649 1276 0 (spComb 0 case3MRow_1276 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1277 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1277_bind : case3MRow_1277 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1277_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1277 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1277_ok : checkLimbsB 32 4294967296 1009 1649 1277 0 (spComb 0 case3MRow_1277 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1278 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1278_bind : case3MRow_1278 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1278_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1278 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1278_ok : checkLimbsB 32 4294967296 1009 1649 1278 0 (spComb 0 case3MRow_1278 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1279 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1279_bind : case3MRow_1279 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1279_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1279 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1279_ok : checkLimbsB 32 4294967296 1009 1649 1279 0 (spComb 0 case3MRow_1279 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1280 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1280_bind : case3MRow_1280 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1280_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1280 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1280_ok : checkLimbsB 32 4294967296 1009 1649 1280 0 (spComb 0 case3MRow_1280 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1281 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1281_bind : case3MRow_1281 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1281_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1281 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1281_ok : checkLimbsB 32 4294967296 1009 1649 1281 0 (spComb 0 case3MRow_1281 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1282 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1282_bind : case3MRow_1282 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1282_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1282 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1282_ok : checkLimbsB 32 4294967296 1009 1649 1282 0 (spComb 0 case3MRow_1282 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1283 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1283_bind : case3MRow_1283 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1283_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1283 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1283_ok : checkLimbsB 32 4294967296 1009 1649 1283 0 (spComb 0 case3MRow_1283 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1284 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1284_bind : case3MRow_1284 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1284_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1284 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1284_ok : checkLimbsB 32 4294967296 1009 1649 1284 0 (spComb 0 case3MRow_1284 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1285 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1285_bind : case3MRow_1285 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1285_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1285 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1285_ok : checkLimbsB 32 4294967296 1009 1649 1285 0 (spComb 0 case3MRow_1285 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1286 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1286_bind : case3MRow_1286 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1286_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1286 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1286_ok : checkLimbsB 32 4294967296 1009 1649 1286 0 (spComb 0 case3MRow_1286 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1287 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1287_bind : case3MRow_1287 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1287_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1287 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1287_ok : checkLimbsB 32 4294967296 1009 1649 1287 0 (spComb 0 case3MRow_1287 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1288 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1288_bind : case3MRow_1288 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1288_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1288 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1288_ok : checkLimbsB 32 4294967296 1009 1649 1288 0 (spComb 0 case3MRow_1288 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1289 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1289_bind : case3MRow_1289 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1289_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1289 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1289_ok : checkLimbsB 32 4294967296 1009 1649 1289 0 (spComb 0 case3MRow_1289 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1290 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1290_bind : case3MRow_1290 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1290_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1290 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1290_ok : checkLimbsB 32 4294967296 1009 1649 1290 0 (spComb 0 case3MRow_1290 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1291 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1291_bind : case3MRow_1291 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1291_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1291 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1291_ok : checkLimbsB 32 4294967296 1009 1649 1291 0 (spComb 0 case3MRow_1291 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1292 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1292_bind : case3MRow_1292 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1292_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1292 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1292_ok : checkLimbsB 32 4294967296 1009 1649 1292 0 (spComb 0 case3MRow_1292 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1293 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1293_bind : case3MRow_1293 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1293_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1293 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1293_ok : checkLimbsB 32 4294967296 1009 1649 1293 0 (spComb 0 case3MRow_1293 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1294 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1294_bind : case3MRow_1294 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1294_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1294 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1294_ok : checkLimbsB 32 4294967296 1009 1649 1294 0 (spComb 0 case3MRow_1294 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1295 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1295_bind : case3MRow_1295 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1295_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1295 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1295_ok : checkLimbsB 32 4294967296 1009 1649 1295 0 (spComb 0 case3MRow_1295 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_38 : List (List ℕ) := [
  case3MRow_1251, case3MRow_1252, case3MRow_1253, case3MRow_1254, case3MRow_1255, case3MRow_1256, case3MRow_1257, case3MRow_1258,
  case3MRow_1259, case3MRow_1260, case3MRow_1261, case3MRow_1262, case3MRow_1263, case3MRow_1264, case3MRow_1265, case3MRow_1266,
  case3MRow_1267, case3MRow_1268, case3MRow_1269, case3MRow_1270, case3MRow_1271, case3MRow_1272, case3MRow_1273, case3MRow_1274,
  case3MRow_1275, case3MRow_1276, case3MRow_1277, case3MRow_1278, case3MRow_1279, case3MRow_1280, case3MRow_1281, case3MRow_1282,
  case3MRow_1283, case3MRow_1284, case3MRow_1285, case3MRow_1286, case3MRow_1287, case3MRow_1288, case3MRow_1289, case3MRow_1290,
  case3MRow_1291, case3MRow_1292, case3MRow_1293, case3MRow_1294, case3MRow_1295
]
theorem case3MRows_38_len : case3MRows_38.length = 45 := by simp only [case3MRows_38, List.length_cons, List.length_nil]

theorem case3NBound_c38 (i : ℕ) (h1 : 1251 ≤ i) (h2 : i < 1296) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1273
    (Packed53.rangeSplit 1262
      (Packed53.rangeSplit 1256
        (Packed53.rangeSplit 1253
          (Packed53.rangeSplit 1252
            (Packed53.rangeOne case3NBound_1251_ok)
            (Packed53.rangeOne case3NBound_1252_ok))
          (Packed53.rangeSplit 1254
            (Packed53.rangeOne case3NBound_1253_ok)
            (Packed53.rangeSplit 1255
              (Packed53.rangeOne case3NBound_1254_ok)
              (Packed53.rangeOne case3NBound_1255_ok))))
        (Packed53.rangeSplit 1259
          (Packed53.rangeSplit 1257
            (Packed53.rangeOne case3NBound_1256_ok)
            (Packed53.rangeSplit 1258
              (Packed53.rangeOne case3NBound_1257_ok)
              (Packed53.rangeOne case3NBound_1258_ok)))
          (Packed53.rangeSplit 1260
            (Packed53.rangeOne case3NBound_1259_ok)
            (Packed53.rangeSplit 1261
              (Packed53.rangeOne case3NBound_1260_ok)
              (Packed53.rangeOne case3NBound_1261_ok)))))
      (Packed53.rangeSplit 1267
        (Packed53.rangeSplit 1264
          (Packed53.rangeSplit 1263
            (Packed53.rangeOne case3NBound_1262_ok)
            (Packed53.rangeOne case3NBound_1263_ok))
          (Packed53.rangeSplit 1265
            (Packed53.rangeOne case3NBound_1264_ok)
            (Packed53.rangeSplit 1266
              (Packed53.rangeOne case3NBound_1265_ok)
              (Packed53.rangeOne case3NBound_1266_ok))))
        (Packed53.rangeSplit 1270
          (Packed53.rangeSplit 1268
            (Packed53.rangeOne case3NBound_1267_ok)
            (Packed53.rangeSplit 1269
              (Packed53.rangeOne case3NBound_1268_ok)
              (Packed53.rangeOne case3NBound_1269_ok)))
          (Packed53.rangeSplit 1271
            (Packed53.rangeOne case3NBound_1270_ok)
            (Packed53.rangeSplit 1272
              (Packed53.rangeOne case3NBound_1271_ok)
              (Packed53.rangeOne case3NBound_1272_ok))))))
    (Packed53.rangeSplit 1284
      (Packed53.rangeSplit 1278
        (Packed53.rangeSplit 1275
          (Packed53.rangeSplit 1274
            (Packed53.rangeOne case3NBound_1273_ok)
            (Packed53.rangeOne case3NBound_1274_ok))
          (Packed53.rangeSplit 1276
            (Packed53.rangeOne case3NBound_1275_ok)
            (Packed53.rangeSplit 1277
              (Packed53.rangeOne case3NBound_1276_ok)
              (Packed53.rangeOne case3NBound_1277_ok))))
        (Packed53.rangeSplit 1281
          (Packed53.rangeSplit 1279
            (Packed53.rangeOne case3NBound_1278_ok)
            (Packed53.rangeSplit 1280
              (Packed53.rangeOne case3NBound_1279_ok)
              (Packed53.rangeOne case3NBound_1280_ok)))
          (Packed53.rangeSplit 1282
            (Packed53.rangeOne case3NBound_1281_ok)
            (Packed53.rangeSplit 1283
              (Packed53.rangeOne case3NBound_1282_ok)
              (Packed53.rangeOne case3NBound_1283_ok)))))
      (Packed53.rangeSplit 1290
        (Packed53.rangeSplit 1287
          (Packed53.rangeSplit 1285
            (Packed53.rangeOne case3NBound_1284_ok)
            (Packed53.rangeSplit 1286
              (Packed53.rangeOne case3NBound_1285_ok)
              (Packed53.rangeOne case3NBound_1286_ok)))
          (Packed53.rangeSplit 1288
            (Packed53.rangeOne case3NBound_1287_ok)
            (Packed53.rangeSplit 1289
              (Packed53.rangeOne case3NBound_1288_ok)
              (Packed53.rangeOne case3NBound_1289_ok))))
        (Packed53.rangeSplit 1293
          (Packed53.rangeSplit 1291
            (Packed53.rangeOne case3NBound_1290_ok)
            (Packed53.rangeSplit 1292
              (Packed53.rangeOne case3NBound_1291_ok)
              (Packed53.rangeOne case3NBound_1292_ok)))
          (Packed53.rangeSplit 1294
            (Packed53.rangeOne case3NBound_1293_ok)
            (Packed53.rangeSplit 1295
              (Packed53.rangeOne case3NBound_1294_ok)
              (Packed53.rangeOne case3NBound_1295_ok)))))))

theorem case3MRow_bind_c38 (i : ℕ) (h1 : 1251 ≤ i) (h2 : i < 1296) :
    case3MRows_38.getD (i - 1251) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1273
    (Packed53.rangeSplit 1262
      (Packed53.rangeSplit 1256
        (Packed53.rangeSplit 1253
          (Packed53.rangeSplit 1252
            (Packed53.rangeOne case3MRow_1251_bind)
            (Packed53.rangeOne case3MRow_1252_bind))
          (Packed53.rangeSplit 1254
            (Packed53.rangeOne case3MRow_1253_bind)
            (Packed53.rangeSplit 1255
              (Packed53.rangeOne case3MRow_1254_bind)
              (Packed53.rangeOne case3MRow_1255_bind))))
        (Packed53.rangeSplit 1259
          (Packed53.rangeSplit 1257
            (Packed53.rangeOne case3MRow_1256_bind)
            (Packed53.rangeSplit 1258
              (Packed53.rangeOne case3MRow_1257_bind)
              (Packed53.rangeOne case3MRow_1258_bind)))
          (Packed53.rangeSplit 1260
            (Packed53.rangeOne case3MRow_1259_bind)
            (Packed53.rangeSplit 1261
              (Packed53.rangeOne case3MRow_1260_bind)
              (Packed53.rangeOne case3MRow_1261_bind)))))
      (Packed53.rangeSplit 1267
        (Packed53.rangeSplit 1264
          (Packed53.rangeSplit 1263
            (Packed53.rangeOne case3MRow_1262_bind)
            (Packed53.rangeOne case3MRow_1263_bind))
          (Packed53.rangeSplit 1265
            (Packed53.rangeOne case3MRow_1264_bind)
            (Packed53.rangeSplit 1266
              (Packed53.rangeOne case3MRow_1265_bind)
              (Packed53.rangeOne case3MRow_1266_bind))))
        (Packed53.rangeSplit 1270
          (Packed53.rangeSplit 1268
            (Packed53.rangeOne case3MRow_1267_bind)
            (Packed53.rangeSplit 1269
              (Packed53.rangeOne case3MRow_1268_bind)
              (Packed53.rangeOne case3MRow_1269_bind)))
          (Packed53.rangeSplit 1271
            (Packed53.rangeOne case3MRow_1270_bind)
            (Packed53.rangeSplit 1272
              (Packed53.rangeOne case3MRow_1271_bind)
              (Packed53.rangeOne case3MRow_1272_bind))))))
    (Packed53.rangeSplit 1284
      (Packed53.rangeSplit 1278
        (Packed53.rangeSplit 1275
          (Packed53.rangeSplit 1274
            (Packed53.rangeOne case3MRow_1273_bind)
            (Packed53.rangeOne case3MRow_1274_bind))
          (Packed53.rangeSplit 1276
            (Packed53.rangeOne case3MRow_1275_bind)
            (Packed53.rangeSplit 1277
              (Packed53.rangeOne case3MRow_1276_bind)
              (Packed53.rangeOne case3MRow_1277_bind))))
        (Packed53.rangeSplit 1281
          (Packed53.rangeSplit 1279
            (Packed53.rangeOne case3MRow_1278_bind)
            (Packed53.rangeSplit 1280
              (Packed53.rangeOne case3MRow_1279_bind)
              (Packed53.rangeOne case3MRow_1280_bind)))
          (Packed53.rangeSplit 1282
            (Packed53.rangeOne case3MRow_1281_bind)
            (Packed53.rangeSplit 1283
              (Packed53.rangeOne case3MRow_1282_bind)
              (Packed53.rangeOne case3MRow_1283_bind)))))
      (Packed53.rangeSplit 1290
        (Packed53.rangeSplit 1287
          (Packed53.rangeSplit 1285
            (Packed53.rangeOne case3MRow_1284_bind)
            (Packed53.rangeSplit 1286
              (Packed53.rangeOne case3MRow_1285_bind)
              (Packed53.rangeOne case3MRow_1286_bind)))
          (Packed53.rangeSplit 1288
            (Packed53.rangeOne case3MRow_1287_bind)
            (Packed53.rangeSplit 1289
              (Packed53.rangeOne case3MRow_1288_bind)
              (Packed53.rangeOne case3MRow_1289_bind))))
        (Packed53.rangeSplit 1293
          (Packed53.rangeSplit 1291
            (Packed53.rangeOne case3MRow_1290_bind)
            (Packed53.rangeSplit 1292
              (Packed53.rangeOne case3MRow_1291_bind)
              (Packed53.rangeOne case3MRow_1292_bind)))
          (Packed53.rangeSplit 1294
            (Packed53.rangeOne case3MRow_1293_bind)
            (Packed53.rangeSplit 1295
              (Packed53.rangeOne case3MRow_1294_bind)
              (Packed53.rangeOne case3MRow_1295_bind)))))))

theorem case3Row_ok_c38 (i : ℕ) (h1 : 1251 ≤ i) (h2 : i < 1296) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_38.getD (i - 1251) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1273
    (Packed53.rangeSplit 1262
      (Packed53.rangeSplit 1256
        (Packed53.rangeSplit 1253
          (Packed53.rangeSplit 1252
            (Packed53.rangeOne case3Row_1251_ok)
            (Packed53.rangeOne case3Row_1252_ok))
          (Packed53.rangeSplit 1254
            (Packed53.rangeOne case3Row_1253_ok)
            (Packed53.rangeSplit 1255
              (Packed53.rangeOne case3Row_1254_ok)
              (Packed53.rangeOne case3Row_1255_ok))))
        (Packed53.rangeSplit 1259
          (Packed53.rangeSplit 1257
            (Packed53.rangeOne case3Row_1256_ok)
            (Packed53.rangeSplit 1258
              (Packed53.rangeOne case3Row_1257_ok)
              (Packed53.rangeOne case3Row_1258_ok)))
          (Packed53.rangeSplit 1260
            (Packed53.rangeOne case3Row_1259_ok)
            (Packed53.rangeSplit 1261
              (Packed53.rangeOne case3Row_1260_ok)
              (Packed53.rangeOne case3Row_1261_ok)))))
      (Packed53.rangeSplit 1267
        (Packed53.rangeSplit 1264
          (Packed53.rangeSplit 1263
            (Packed53.rangeOne case3Row_1262_ok)
            (Packed53.rangeOne case3Row_1263_ok))
          (Packed53.rangeSplit 1265
            (Packed53.rangeOne case3Row_1264_ok)
            (Packed53.rangeSplit 1266
              (Packed53.rangeOne case3Row_1265_ok)
              (Packed53.rangeOne case3Row_1266_ok))))
        (Packed53.rangeSplit 1270
          (Packed53.rangeSplit 1268
            (Packed53.rangeOne case3Row_1267_ok)
            (Packed53.rangeSplit 1269
              (Packed53.rangeOne case3Row_1268_ok)
              (Packed53.rangeOne case3Row_1269_ok)))
          (Packed53.rangeSplit 1271
            (Packed53.rangeOne case3Row_1270_ok)
            (Packed53.rangeSplit 1272
              (Packed53.rangeOne case3Row_1271_ok)
              (Packed53.rangeOne case3Row_1272_ok))))))
    (Packed53.rangeSplit 1284
      (Packed53.rangeSplit 1278
        (Packed53.rangeSplit 1275
          (Packed53.rangeSplit 1274
            (Packed53.rangeOne case3Row_1273_ok)
            (Packed53.rangeOne case3Row_1274_ok))
          (Packed53.rangeSplit 1276
            (Packed53.rangeOne case3Row_1275_ok)
            (Packed53.rangeSplit 1277
              (Packed53.rangeOne case3Row_1276_ok)
              (Packed53.rangeOne case3Row_1277_ok))))
        (Packed53.rangeSplit 1281
          (Packed53.rangeSplit 1279
            (Packed53.rangeOne case3Row_1278_ok)
            (Packed53.rangeSplit 1280
              (Packed53.rangeOne case3Row_1279_ok)
              (Packed53.rangeOne case3Row_1280_ok)))
          (Packed53.rangeSplit 1282
            (Packed53.rangeOne case3Row_1281_ok)
            (Packed53.rangeSplit 1283
              (Packed53.rangeOne case3Row_1282_ok)
              (Packed53.rangeOne case3Row_1283_ok)))))
      (Packed53.rangeSplit 1290
        (Packed53.rangeSplit 1287
          (Packed53.rangeSplit 1285
            (Packed53.rangeOne case3Row_1284_ok)
            (Packed53.rangeSplit 1286
              (Packed53.rangeOne case3Row_1285_ok)
              (Packed53.rangeOne case3Row_1286_ok)))
          (Packed53.rangeSplit 1288
            (Packed53.rangeOne case3Row_1287_ok)
            (Packed53.rangeSplit 1289
              (Packed53.rangeOne case3Row_1288_ok)
              (Packed53.rangeOne case3Row_1289_ok))))
        (Packed53.rangeSplit 1293
          (Packed53.rangeSplit 1291
            (Packed53.rangeOne case3Row_1290_ok)
            (Packed53.rangeSplit 1292
              (Packed53.rangeOne case3Row_1291_ok)
              (Packed53.rangeOne case3Row_1292_ok)))
          (Packed53.rangeSplit 1294
            (Packed53.rangeOne case3Row_1293_ok)
            (Packed53.rangeSplit 1295
              (Packed53.rangeOne case3Row_1294_ok)
              (Packed53.rangeOne case3Row_1295_ok)))))))

end Conjectures.Erdos.P931
