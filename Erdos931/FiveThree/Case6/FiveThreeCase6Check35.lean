module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_1239 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1239_bind : case6MRow_1239 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1239_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1239 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1239_ok : checkLimbsB 32 4294967296 1009 1601 1239 0 (spComb 0 case6MRow_1239 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1240 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1240_bind : case6MRow_1240 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1240_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1240 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1240_ok : checkLimbsB 32 4294967296 1009 1601 1240 0 (spComb 0 case6MRow_1240 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1241 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1241_bind : case6MRow_1241 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1241_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1241 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1241_ok : checkLimbsB 32 4294967296 1009 1601 1241 0 (spComb 0 case6MRow_1241 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1242 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1242_bind : case6MRow_1242 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1242_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1242 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1242_ok : checkLimbsB 32 4294967296 1009 1601 1242 0 (spComb 0 case6MRow_1242 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1243 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1243_bind : case6MRow_1243 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1243_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1243 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1243_ok : checkLimbsB 32 4294967296 1009 1601 1243 0 (spComb 0 case6MRow_1243 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1244 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1244_bind : case6MRow_1244 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1244_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1244 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1244_ok : checkLimbsB 32 4294967296 1009 1601 1244 0 (spComb 0 case6MRow_1244 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1245 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1245_bind : case6MRow_1245 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1245_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1245 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1245_ok : checkLimbsB 32 4294967296 1009 1601 1245 0 (spComb 0 case6MRow_1245 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1246 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1246_bind : case6MRow_1246 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1246_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1246 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1246_ok : checkLimbsB 32 4294967296 1009 1601 1246 0 (spComb 0 case6MRow_1246 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1247 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1247_bind : case6MRow_1247 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1247_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1247 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1247_ok : checkLimbsB 32 4294967296 1009 1601 1247 0 (spComb 0 case6MRow_1247 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1248 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1248_bind : case6MRow_1248 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1248_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1248 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1248_ok : checkLimbsB 32 4294967296 1009 1601 1248 0 (spComb 0 case6MRow_1248 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1249 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1249_bind : case6MRow_1249 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1249_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1249 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1249_ok : checkLimbsB 32 4294967296 1009 1601 1249 0 (spComb 0 case6MRow_1249 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1250 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1250_bind : case6MRow_1250 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1250_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1250 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1250_ok : checkLimbsB 32 4294967296 1009 1601 1250 0 (spComb 0 case6MRow_1250 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1251 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1251_bind : case6MRow_1251 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1251_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1251 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1251_ok : checkLimbsB 32 4294967296 1009 1601 1251 0 (spComb 0 case6MRow_1251 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1252 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1252_bind : case6MRow_1252 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1252_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1252 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1252_ok : checkLimbsB 32 4294967296 1009 1601 1252 0 (spComb 0 case6MRow_1252 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1253 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1253_bind : case6MRow_1253 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1253_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1253 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1253_ok : checkLimbsB 32 4294967296 1009 1601 1253 0 (spComb 0 case6MRow_1253 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1254 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1254_bind : case6MRow_1254 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1254_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1254 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1254_ok : checkLimbsB 32 4294967296 1009 1601 1254 0 (spComb 0 case6MRow_1254 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1255 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1255_bind : case6MRow_1255 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1255_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1255 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1255_ok : checkLimbsB 32 4294967296 1009 1601 1255 0 (spComb 0 case6MRow_1255 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1256 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1256_bind : case6MRow_1256 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1256_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1256 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1256_ok : checkLimbsB 32 4294967296 1009 1601 1256 0 (spComb 0 case6MRow_1256 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1257 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1257_bind : case6MRow_1257 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1257_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1257 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1257_ok : checkLimbsB 32 4294967296 1009 1601 1257 0 (spComb 0 case6MRow_1257 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1258 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1258_bind : case6MRow_1258 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1258_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1258 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1258_ok : checkLimbsB 32 4294967296 1009 1601 1258 0 (spComb 0 case6MRow_1258 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1259 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1259_bind : case6MRow_1259 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1259_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1259 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1259_ok : checkLimbsB 32 4294967296 1009 1601 1259 0 (spComb 0 case6MRow_1259 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1260 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1260_bind : case6MRow_1260 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1260_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1260 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1260_ok : checkLimbsB 32 4294967296 1009 1601 1260 0 (spComb 0 case6MRow_1260 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1261 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1261_bind : case6MRow_1261 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1261_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1261 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1261_ok : checkLimbsB 32 4294967296 1009 1601 1261 0 (spComb 0 case6MRow_1261 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1262 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1262_bind : case6MRow_1262 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1262_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1262 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1262_ok : checkLimbsB 32 4294967296 1009 1601 1262 0 (spComb 0 case6MRow_1262 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1263 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1263_bind : case6MRow_1263 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1263_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1263 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1263_ok : checkLimbsB 32 4294967296 1009 1601 1263 0 (spComb 0 case6MRow_1263 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1264 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1264_bind : case6MRow_1264 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1264_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1264 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1264_ok : checkLimbsB 32 4294967296 1009 1601 1264 0 (spComb 0 case6MRow_1264 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1265 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1265_bind : case6MRow_1265 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1265_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1265 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1265_ok : checkLimbsB 32 4294967296 1009 1601 1265 0 (spComb 0 case6MRow_1265 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1266 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1266_bind : case6MRow_1266 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1266_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1266 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1266_ok : checkLimbsB 32 4294967296 1009 1601 1266 0 (spComb 0 case6MRow_1266 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1267 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1267_bind : case6MRow_1267 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1267_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1267 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1267_ok : checkLimbsB 32 4294967296 1009 1601 1267 0 (spComb 0 case6MRow_1267 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1268 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1268_bind : case6MRow_1268 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1268_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1268 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1268_ok : checkLimbsB 32 4294967296 1009 1601 1268 0 (spComb 0 case6MRow_1268 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1269 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1269_bind : case6MRow_1269 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1269_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1269 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1269_ok : checkLimbsB 32 4294967296 1009 1601 1269 0 (spComb 0 case6MRow_1269 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1270 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1270_bind : case6MRow_1270 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1270_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1270 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1270_ok : checkLimbsB 32 4294967296 1009 1601 1270 0 (spComb 0 case6MRow_1270 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1271 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1271_bind : case6MRow_1271 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1271_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1271 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1271_ok : checkLimbsB 32 4294967296 1009 1601 1271 0 (spComb 0 case6MRow_1271 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1272 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1272_bind : case6MRow_1272 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1272_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1272 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1272_ok : checkLimbsB 32 4294967296 1009 1601 1272 0 (spComb 0 case6MRow_1272 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1273 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1273_bind : case6MRow_1273 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1273_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1273 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1273_ok : checkLimbsB 32 4294967296 1009 1601 1273 0 (spComb 0 case6MRow_1273 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1274 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1274_bind : case6MRow_1274 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1274_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1274 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1274_ok : checkLimbsB 32 4294967296 1009 1601 1274 0 (spComb 0 case6MRow_1274 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1275 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1275_bind : case6MRow_1275 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1275_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1275 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1275_ok : checkLimbsB 32 4294967296 1009 1601 1275 0 (spComb 0 case6MRow_1275 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1276 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1276_bind : case6MRow_1276 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1276_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1276 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1276_ok : checkLimbsB 32 4294967296 1009 1601 1276 0 (spComb 0 case6MRow_1276 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1277 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1277_bind : case6MRow_1277 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1277_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1277 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1277_ok : checkLimbsB 32 4294967296 1009 1601 1277 0 (spComb 0 case6MRow_1277 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1278 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1278_bind : case6MRow_1278 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1278_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1278 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1278_ok : checkLimbsB 32 4294967296 1009 1601 1278 0 (spComb 0 case6MRow_1278 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1279 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1279_bind : case6MRow_1279 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1279_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1279 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1279_ok : checkLimbsB 32 4294967296 1009 1601 1279 0 (spComb 0 case6MRow_1279 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1280 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1280_bind : case6MRow_1280 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1280_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1280 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1280_ok : checkLimbsB 32 4294967296 1009 1601 1280 0 (spComb 0 case6MRow_1280 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1281 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1281_bind : case6MRow_1281 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1281_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1281 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1281_ok : checkLimbsB 32 4294967296 1009 1601 1281 0 (spComb 0 case6MRow_1281 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1282 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1282_bind : case6MRow_1282 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1282_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1282 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1282_ok : checkLimbsB 32 4294967296 1009 1601 1282 0 (spComb 0 case6MRow_1282 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_35 : List (List ℕ) := [
  case6MRow_1239, case6MRow_1240, case6MRow_1241, case6MRow_1242, case6MRow_1243, case6MRow_1244, case6MRow_1245, case6MRow_1246,
  case6MRow_1247, case6MRow_1248, case6MRow_1249, case6MRow_1250, case6MRow_1251, case6MRow_1252, case6MRow_1253, case6MRow_1254,
  case6MRow_1255, case6MRow_1256, case6MRow_1257, case6MRow_1258, case6MRow_1259, case6MRow_1260, case6MRow_1261, case6MRow_1262,
  case6MRow_1263, case6MRow_1264, case6MRow_1265, case6MRow_1266, case6MRow_1267, case6MRow_1268, case6MRow_1269, case6MRow_1270,
  case6MRow_1271, case6MRow_1272, case6MRow_1273, case6MRow_1274, case6MRow_1275, case6MRow_1276, case6MRow_1277, case6MRow_1278,
  case6MRow_1279, case6MRow_1280, case6MRow_1281, case6MRow_1282
]
theorem case6MRows_35_len : case6MRows_35.length = 44 := by simp only [case6MRows_35, List.length_cons, List.length_nil]

theorem case6NBound_c35 (i : ℕ) (h1 : 1239 ≤ i) (h2 : i < 1283) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1261
    (Packed53.rangeSplit 1250
      (Packed53.rangeSplit 1244
        (Packed53.rangeSplit 1241
          (Packed53.rangeSplit 1240
            (Packed53.rangeOne case6NBound_1239_ok)
            (Packed53.rangeOne case6NBound_1240_ok))
          (Packed53.rangeSplit 1242
            (Packed53.rangeOne case6NBound_1241_ok)
            (Packed53.rangeSplit 1243
              (Packed53.rangeOne case6NBound_1242_ok)
              (Packed53.rangeOne case6NBound_1243_ok))))
        (Packed53.rangeSplit 1247
          (Packed53.rangeSplit 1245
            (Packed53.rangeOne case6NBound_1244_ok)
            (Packed53.rangeSplit 1246
              (Packed53.rangeOne case6NBound_1245_ok)
              (Packed53.rangeOne case6NBound_1246_ok)))
          (Packed53.rangeSplit 1248
            (Packed53.rangeOne case6NBound_1247_ok)
            (Packed53.rangeSplit 1249
              (Packed53.rangeOne case6NBound_1248_ok)
              (Packed53.rangeOne case6NBound_1249_ok)))))
      (Packed53.rangeSplit 1255
        (Packed53.rangeSplit 1252
          (Packed53.rangeSplit 1251
            (Packed53.rangeOne case6NBound_1250_ok)
            (Packed53.rangeOne case6NBound_1251_ok))
          (Packed53.rangeSplit 1253
            (Packed53.rangeOne case6NBound_1252_ok)
            (Packed53.rangeSplit 1254
              (Packed53.rangeOne case6NBound_1253_ok)
              (Packed53.rangeOne case6NBound_1254_ok))))
        (Packed53.rangeSplit 1258
          (Packed53.rangeSplit 1256
            (Packed53.rangeOne case6NBound_1255_ok)
            (Packed53.rangeSplit 1257
              (Packed53.rangeOne case6NBound_1256_ok)
              (Packed53.rangeOne case6NBound_1257_ok)))
          (Packed53.rangeSplit 1259
            (Packed53.rangeOne case6NBound_1258_ok)
            (Packed53.rangeSplit 1260
              (Packed53.rangeOne case6NBound_1259_ok)
              (Packed53.rangeOne case6NBound_1260_ok))))))
    (Packed53.rangeSplit 1272
      (Packed53.rangeSplit 1266
        (Packed53.rangeSplit 1263
          (Packed53.rangeSplit 1262
            (Packed53.rangeOne case6NBound_1261_ok)
            (Packed53.rangeOne case6NBound_1262_ok))
          (Packed53.rangeSplit 1264
            (Packed53.rangeOne case6NBound_1263_ok)
            (Packed53.rangeSplit 1265
              (Packed53.rangeOne case6NBound_1264_ok)
              (Packed53.rangeOne case6NBound_1265_ok))))
        (Packed53.rangeSplit 1269
          (Packed53.rangeSplit 1267
            (Packed53.rangeOne case6NBound_1266_ok)
            (Packed53.rangeSplit 1268
              (Packed53.rangeOne case6NBound_1267_ok)
              (Packed53.rangeOne case6NBound_1268_ok)))
          (Packed53.rangeSplit 1270
            (Packed53.rangeOne case6NBound_1269_ok)
            (Packed53.rangeSplit 1271
              (Packed53.rangeOne case6NBound_1270_ok)
              (Packed53.rangeOne case6NBound_1271_ok)))))
      (Packed53.rangeSplit 1277
        (Packed53.rangeSplit 1274
          (Packed53.rangeSplit 1273
            (Packed53.rangeOne case6NBound_1272_ok)
            (Packed53.rangeOne case6NBound_1273_ok))
          (Packed53.rangeSplit 1275
            (Packed53.rangeOne case6NBound_1274_ok)
            (Packed53.rangeSplit 1276
              (Packed53.rangeOne case6NBound_1275_ok)
              (Packed53.rangeOne case6NBound_1276_ok))))
        (Packed53.rangeSplit 1280
          (Packed53.rangeSplit 1278
            (Packed53.rangeOne case6NBound_1277_ok)
            (Packed53.rangeSplit 1279
              (Packed53.rangeOne case6NBound_1278_ok)
              (Packed53.rangeOne case6NBound_1279_ok)))
          (Packed53.rangeSplit 1281
            (Packed53.rangeOne case6NBound_1280_ok)
            (Packed53.rangeSplit 1282
              (Packed53.rangeOne case6NBound_1281_ok)
              (Packed53.rangeOne case6NBound_1282_ok)))))))

theorem case6MRow_bind_c35 (i : ℕ) (h1 : 1239 ≤ i) (h2 : i < 1283) :
    case6MRows_35.getD (i - 1239) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1261
    (Packed53.rangeSplit 1250
      (Packed53.rangeSplit 1244
        (Packed53.rangeSplit 1241
          (Packed53.rangeSplit 1240
            (Packed53.rangeOne case6MRow_1239_bind)
            (Packed53.rangeOne case6MRow_1240_bind))
          (Packed53.rangeSplit 1242
            (Packed53.rangeOne case6MRow_1241_bind)
            (Packed53.rangeSplit 1243
              (Packed53.rangeOne case6MRow_1242_bind)
              (Packed53.rangeOne case6MRow_1243_bind))))
        (Packed53.rangeSplit 1247
          (Packed53.rangeSplit 1245
            (Packed53.rangeOne case6MRow_1244_bind)
            (Packed53.rangeSplit 1246
              (Packed53.rangeOne case6MRow_1245_bind)
              (Packed53.rangeOne case6MRow_1246_bind)))
          (Packed53.rangeSplit 1248
            (Packed53.rangeOne case6MRow_1247_bind)
            (Packed53.rangeSplit 1249
              (Packed53.rangeOne case6MRow_1248_bind)
              (Packed53.rangeOne case6MRow_1249_bind)))))
      (Packed53.rangeSplit 1255
        (Packed53.rangeSplit 1252
          (Packed53.rangeSplit 1251
            (Packed53.rangeOne case6MRow_1250_bind)
            (Packed53.rangeOne case6MRow_1251_bind))
          (Packed53.rangeSplit 1253
            (Packed53.rangeOne case6MRow_1252_bind)
            (Packed53.rangeSplit 1254
              (Packed53.rangeOne case6MRow_1253_bind)
              (Packed53.rangeOne case6MRow_1254_bind))))
        (Packed53.rangeSplit 1258
          (Packed53.rangeSplit 1256
            (Packed53.rangeOne case6MRow_1255_bind)
            (Packed53.rangeSplit 1257
              (Packed53.rangeOne case6MRow_1256_bind)
              (Packed53.rangeOne case6MRow_1257_bind)))
          (Packed53.rangeSplit 1259
            (Packed53.rangeOne case6MRow_1258_bind)
            (Packed53.rangeSplit 1260
              (Packed53.rangeOne case6MRow_1259_bind)
              (Packed53.rangeOne case6MRow_1260_bind))))))
    (Packed53.rangeSplit 1272
      (Packed53.rangeSplit 1266
        (Packed53.rangeSplit 1263
          (Packed53.rangeSplit 1262
            (Packed53.rangeOne case6MRow_1261_bind)
            (Packed53.rangeOne case6MRow_1262_bind))
          (Packed53.rangeSplit 1264
            (Packed53.rangeOne case6MRow_1263_bind)
            (Packed53.rangeSplit 1265
              (Packed53.rangeOne case6MRow_1264_bind)
              (Packed53.rangeOne case6MRow_1265_bind))))
        (Packed53.rangeSplit 1269
          (Packed53.rangeSplit 1267
            (Packed53.rangeOne case6MRow_1266_bind)
            (Packed53.rangeSplit 1268
              (Packed53.rangeOne case6MRow_1267_bind)
              (Packed53.rangeOne case6MRow_1268_bind)))
          (Packed53.rangeSplit 1270
            (Packed53.rangeOne case6MRow_1269_bind)
            (Packed53.rangeSplit 1271
              (Packed53.rangeOne case6MRow_1270_bind)
              (Packed53.rangeOne case6MRow_1271_bind)))))
      (Packed53.rangeSplit 1277
        (Packed53.rangeSplit 1274
          (Packed53.rangeSplit 1273
            (Packed53.rangeOne case6MRow_1272_bind)
            (Packed53.rangeOne case6MRow_1273_bind))
          (Packed53.rangeSplit 1275
            (Packed53.rangeOne case6MRow_1274_bind)
            (Packed53.rangeSplit 1276
              (Packed53.rangeOne case6MRow_1275_bind)
              (Packed53.rangeOne case6MRow_1276_bind))))
        (Packed53.rangeSplit 1280
          (Packed53.rangeSplit 1278
            (Packed53.rangeOne case6MRow_1277_bind)
            (Packed53.rangeSplit 1279
              (Packed53.rangeOne case6MRow_1278_bind)
              (Packed53.rangeOne case6MRow_1279_bind)))
          (Packed53.rangeSplit 1281
            (Packed53.rangeOne case6MRow_1280_bind)
            (Packed53.rangeSplit 1282
              (Packed53.rangeOne case6MRow_1281_bind)
              (Packed53.rangeOne case6MRow_1282_bind)))))))

theorem case6Row_ok_c35 (i : ℕ) (h1 : 1239 ≤ i) (h2 : i < 1283) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_35.getD (i - 1239) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1261
    (Packed53.rangeSplit 1250
      (Packed53.rangeSplit 1244
        (Packed53.rangeSplit 1241
          (Packed53.rangeSplit 1240
            (Packed53.rangeOne case6Row_1239_ok)
            (Packed53.rangeOne case6Row_1240_ok))
          (Packed53.rangeSplit 1242
            (Packed53.rangeOne case6Row_1241_ok)
            (Packed53.rangeSplit 1243
              (Packed53.rangeOne case6Row_1242_ok)
              (Packed53.rangeOne case6Row_1243_ok))))
        (Packed53.rangeSplit 1247
          (Packed53.rangeSplit 1245
            (Packed53.rangeOne case6Row_1244_ok)
            (Packed53.rangeSplit 1246
              (Packed53.rangeOne case6Row_1245_ok)
              (Packed53.rangeOne case6Row_1246_ok)))
          (Packed53.rangeSplit 1248
            (Packed53.rangeOne case6Row_1247_ok)
            (Packed53.rangeSplit 1249
              (Packed53.rangeOne case6Row_1248_ok)
              (Packed53.rangeOne case6Row_1249_ok)))))
      (Packed53.rangeSplit 1255
        (Packed53.rangeSplit 1252
          (Packed53.rangeSplit 1251
            (Packed53.rangeOne case6Row_1250_ok)
            (Packed53.rangeOne case6Row_1251_ok))
          (Packed53.rangeSplit 1253
            (Packed53.rangeOne case6Row_1252_ok)
            (Packed53.rangeSplit 1254
              (Packed53.rangeOne case6Row_1253_ok)
              (Packed53.rangeOne case6Row_1254_ok))))
        (Packed53.rangeSplit 1258
          (Packed53.rangeSplit 1256
            (Packed53.rangeOne case6Row_1255_ok)
            (Packed53.rangeSplit 1257
              (Packed53.rangeOne case6Row_1256_ok)
              (Packed53.rangeOne case6Row_1257_ok)))
          (Packed53.rangeSplit 1259
            (Packed53.rangeOne case6Row_1258_ok)
            (Packed53.rangeSplit 1260
              (Packed53.rangeOne case6Row_1259_ok)
              (Packed53.rangeOne case6Row_1260_ok))))))
    (Packed53.rangeSplit 1272
      (Packed53.rangeSplit 1266
        (Packed53.rangeSplit 1263
          (Packed53.rangeSplit 1262
            (Packed53.rangeOne case6Row_1261_ok)
            (Packed53.rangeOne case6Row_1262_ok))
          (Packed53.rangeSplit 1264
            (Packed53.rangeOne case6Row_1263_ok)
            (Packed53.rangeSplit 1265
              (Packed53.rangeOne case6Row_1264_ok)
              (Packed53.rangeOne case6Row_1265_ok))))
        (Packed53.rangeSplit 1269
          (Packed53.rangeSplit 1267
            (Packed53.rangeOne case6Row_1266_ok)
            (Packed53.rangeSplit 1268
              (Packed53.rangeOne case6Row_1267_ok)
              (Packed53.rangeOne case6Row_1268_ok)))
          (Packed53.rangeSplit 1270
            (Packed53.rangeOne case6Row_1269_ok)
            (Packed53.rangeSplit 1271
              (Packed53.rangeOne case6Row_1270_ok)
              (Packed53.rangeOne case6Row_1271_ok)))))
      (Packed53.rangeSplit 1277
        (Packed53.rangeSplit 1274
          (Packed53.rangeSplit 1273
            (Packed53.rangeOne case6Row_1272_ok)
            (Packed53.rangeOne case6Row_1273_ok))
          (Packed53.rangeSplit 1275
            (Packed53.rangeOne case6Row_1274_ok)
            (Packed53.rangeSplit 1276
              (Packed53.rangeOne case6Row_1275_ok)
              (Packed53.rangeOne case6Row_1276_ok))))
        (Packed53.rangeSplit 1280
          (Packed53.rangeSplit 1278
            (Packed53.rangeOne case6Row_1277_ok)
            (Packed53.rangeSplit 1279
              (Packed53.rangeOne case6Row_1278_ok)
              (Packed53.rangeOne case6Row_1279_ok)))
          (Packed53.rangeSplit 1281
            (Packed53.rangeOne case6Row_1280_ok)
            (Packed53.rangeSplit 1282
              (Packed53.rangeOne case6Row_1281_ok)
              (Packed53.rangeOne case6Row_1282_ok)))))))

end Conjectures.Erdos.P931
