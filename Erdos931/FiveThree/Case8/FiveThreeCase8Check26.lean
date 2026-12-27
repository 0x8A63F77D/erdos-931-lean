module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case8.FiveThreeCase8NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case8MRow_1224 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1224_bind : case8MRow_1224 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1224_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1224 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1224_ok : checkLimbsB 32 4294967296 1009 1286 1224 0 (spComb 0 case8MRow_1224 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1225 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1225_bind : case8MRow_1225 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1225_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1225 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1225_ok : checkLimbsB 32 4294967296 1009 1286 1225 0 (spComb 0 case8MRow_1225 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1226 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1226_bind : case8MRow_1226 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1226_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1226 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1226_ok : checkLimbsB 32 4294967296 1009 1286 1226 0 (spComb 0 case8MRow_1226 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1227 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1227_bind : case8MRow_1227 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1227_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1227 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1227_ok : checkLimbsB 32 4294967296 1009 1286 1227 0 (spComb 0 case8MRow_1227 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1228 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1228_bind : case8MRow_1228 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1228_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1228 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1228_ok : checkLimbsB 32 4294967296 1009 1286 1228 0 (spComb 0 case8MRow_1228 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1229 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1229_bind : case8MRow_1229 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1229_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1229 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1229_ok : checkLimbsB 32 4294967296 1009 1286 1229 0 (spComb 0 case8MRow_1229 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1230 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1230_bind : case8MRow_1230 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1230_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1230 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1230_ok : checkLimbsB 32 4294967296 1009 1286 1230 0 (spComb 0 case8MRow_1230 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1231 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1231_bind : case8MRow_1231 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1231_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1231 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1231_ok : checkLimbsB 32 4294967296 1009 1286 1231 0 (spComb 0 case8MRow_1231 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1232 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1232_bind : case8MRow_1232 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1232_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1232 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1232_ok : checkLimbsB 32 4294967296 1009 1286 1232 0 (spComb 0 case8MRow_1232 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1233 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1233_bind : case8MRow_1233 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1233_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1233 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1233_ok : checkLimbsB 32 4294967296 1009 1286 1233 0 (spComb 0 case8MRow_1233 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1234 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1234_bind : case8MRow_1234 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1234_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1234 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1234_ok : checkLimbsB 32 4294967296 1009 1286 1234 0 (spComb 0 case8MRow_1234 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1235 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1235_bind : case8MRow_1235 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1235_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1235 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1235_ok : checkLimbsB 32 4294967296 1009 1286 1235 0 (spComb 0 case8MRow_1235 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1236 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1236_bind : case8MRow_1236 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1236_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1236 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1236_ok : checkLimbsB 32 4294967296 1009 1286 1236 0 (spComb 0 case8MRow_1236 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1237 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1237_bind : case8MRow_1237 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1237_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1237 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1237_ok : checkLimbsB 32 4294967296 1009 1286 1237 0 (spComb 0 case8MRow_1237 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1238 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1238_bind : case8MRow_1238 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1238_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1238 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1238_ok : checkLimbsB 32 4294967296 1009 1286 1238 0 (spComb 0 case8MRow_1238 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1239 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1239_bind : case8MRow_1239 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1239_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1239 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1239_ok : checkLimbsB 32 4294967296 1009 1286 1239 0 (spComb 0 case8MRow_1239 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1240 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1240_bind : case8MRow_1240 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1240_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1240 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1240_ok : checkLimbsB 32 4294967296 1009 1286 1240 0 (spComb 0 case8MRow_1240 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1241 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1241_bind : case8MRow_1241 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1241_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1241 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1241_ok : checkLimbsB 32 4294967296 1009 1286 1241 0 (spComb 0 case8MRow_1241 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1242 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1242_bind : case8MRow_1242 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1242_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1242 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1242_ok : checkLimbsB 32 4294967296 1009 1286 1242 0 (spComb 0 case8MRow_1242 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1243 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1243_bind : case8MRow_1243 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1243_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1243 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1243_ok : checkLimbsB 32 4294967296 1009 1286 1243 0 (spComb 0 case8MRow_1243 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1244 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1244_bind : case8MRow_1244 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1244_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1244 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1244_ok : checkLimbsB 32 4294967296 1009 1286 1244 0 (spComb 0 case8MRow_1244 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1245 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1245_bind : case8MRow_1245 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1245_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1245 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1245_ok : checkLimbsB 32 4294967296 1009 1286 1245 0 (spComb 0 case8MRow_1245 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1246 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1246_bind : case8MRow_1246 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1246_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1246 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1246_ok : checkLimbsB 32 4294967296 1009 1286 1246 0 (spComb 0 case8MRow_1246 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1247 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1247_bind : case8MRow_1247 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1247_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1247 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1247_ok : checkLimbsB 32 4294967296 1009 1286 1247 0 (spComb 0 case8MRow_1247 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1248 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1248_bind : case8MRow_1248 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1248_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1248 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1248_ok : checkLimbsB 32 4294967296 1009 1286 1248 0 (spComb 0 case8MRow_1248 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1249 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1249_bind : case8MRow_1249 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1249_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1249 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1249_ok : checkLimbsB 32 4294967296 1009 1286 1249 0 (spComb 0 case8MRow_1249 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1250 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1250_bind : case8MRow_1250 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1250_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1250 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1250_ok : checkLimbsB 32 4294967296 1009 1286 1250 0 (spComb 0 case8MRow_1250 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1251 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1251_bind : case8MRow_1251 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1251_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1251 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1251_ok : checkLimbsB 32 4294967296 1009 1286 1251 0 (spComb 0 case8MRow_1251 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1252 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1252_bind : case8MRow_1252 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1252_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1252 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1252_ok : checkLimbsB 32 4294967296 1009 1286 1252 0 (spComb 0 case8MRow_1252 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1253 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1253_bind : case8MRow_1253 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1253_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1253 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1253_ok : checkLimbsB 32 4294967296 1009 1286 1253 0 (spComb 0 case8MRow_1253 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1254 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1254_bind : case8MRow_1254 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1254_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1254 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1254_ok : checkLimbsB 32 4294967296 1009 1286 1254 0 (spComb 0 case8MRow_1254 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1255 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1255_bind : case8MRow_1255 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1255_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1255 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1255_ok : checkLimbsB 32 4294967296 1009 1286 1255 0 (spComb 0 case8MRow_1255 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1256 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1256_bind : case8MRow_1256 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1256_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1256 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1256_ok : checkLimbsB 32 4294967296 1009 1286 1256 0 (spComb 0 case8MRow_1256 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1257 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1257_bind : case8MRow_1257 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1257_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1257 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1257_ok : checkLimbsB 32 4294967296 1009 1286 1257 0 (spComb 0 case8MRow_1257 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1258 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1258_bind : case8MRow_1258 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1258_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1258 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1258_ok : checkLimbsB 32 4294967296 1009 1286 1258 0 (spComb 0 case8MRow_1258 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1259 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1259_bind : case8MRow_1259 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1259_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1259 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1259_ok : checkLimbsB 32 4294967296 1009 1286 1259 0 (spComb 0 case8MRow_1259 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1260 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1260_bind : case8MRow_1260 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1260_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1260 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1260_ok : checkLimbsB 32 4294967296 1009 1286 1260 0 (spComb 0 case8MRow_1260 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1261 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1261_bind : case8MRow_1261 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1261_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1261 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1261_ok : checkLimbsB 32 4294967296 1009 1286 1261 0 (spComb 0 case8MRow_1261 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1262 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1262_bind : case8MRow_1262 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1262_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1262 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1262_ok : checkLimbsB 32 4294967296 1009 1286 1262 0 (spComb 0 case8MRow_1262 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1263 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1263_bind : case8MRow_1263 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1263_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1263 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1263_ok : checkLimbsB 32 4294967296 1009 1286 1263 0 (spComb 0 case8MRow_1263 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1264 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1264_bind : case8MRow_1264 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1264_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1264 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1264_ok : checkLimbsB 32 4294967296 1009 1286 1264 0 (spComb 0 case8MRow_1264 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1265 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1265_bind : case8MRow_1265 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1265_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1265 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1265_ok : checkLimbsB 32 4294967296 1009 1286 1265 0 (spComb 0 case8MRow_1265 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1266 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1266_bind : case8MRow_1266 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1266_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1266 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1266_ok : checkLimbsB 32 4294967296 1009 1286 1266 0 (spComb 0 case8MRow_1266 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1267 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1267_bind : case8MRow_1267 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1267_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1267 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1267_ok : checkLimbsB 32 4294967296 1009 1286 1267 0 (spComb 0 case8MRow_1267 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1268 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1268_bind : case8MRow_1268 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1268_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1268 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1268_ok : checkLimbsB 32 4294967296 1009 1286 1268 0 (spComb 0 case8MRow_1268 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1269 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1269_bind : case8MRow_1269 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1269_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1269 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1269_ok : checkLimbsB 32 4294967296 1009 1286 1269 0 (spComb 0 case8MRow_1269 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1270 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1270_bind : case8MRow_1270 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1270_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1270 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1270_ok : checkLimbsB 32 4294967296 1009 1286 1270 0 (spComb 0 case8MRow_1270 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1271 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1271_bind : case8MRow_1271 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1271_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1271 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1271_ok : checkLimbsB 32 4294967296 1009 1286 1271 0 (spComb 0 case8MRow_1271 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1272 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1272_bind : case8MRow_1272 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1272_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1272 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1272_ok : checkLimbsB 32 4294967296 1009 1286 1272 0 (spComb 0 case8MRow_1272 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1273 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1273_bind : case8MRow_1273 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1273_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1273 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1273_ok : checkLimbsB 32 4294967296 1009 1286 1273 0 (spComb 0 case8MRow_1273 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRows_26 : List (List ℕ) := [
  case8MRow_1224, case8MRow_1225, case8MRow_1226, case8MRow_1227, case8MRow_1228, case8MRow_1229, case8MRow_1230, case8MRow_1231,
  case8MRow_1232, case8MRow_1233, case8MRow_1234, case8MRow_1235, case8MRow_1236, case8MRow_1237, case8MRow_1238, case8MRow_1239,
  case8MRow_1240, case8MRow_1241, case8MRow_1242, case8MRow_1243, case8MRow_1244, case8MRow_1245, case8MRow_1246, case8MRow_1247,
  case8MRow_1248, case8MRow_1249, case8MRow_1250, case8MRow_1251, case8MRow_1252, case8MRow_1253, case8MRow_1254, case8MRow_1255,
  case8MRow_1256, case8MRow_1257, case8MRow_1258, case8MRow_1259, case8MRow_1260, case8MRow_1261, case8MRow_1262, case8MRow_1263,
  case8MRow_1264, case8MRow_1265, case8MRow_1266, case8MRow_1267, case8MRow_1268, case8MRow_1269, case8MRow_1270, case8MRow_1271,
  case8MRow_1272, case8MRow_1273
]
theorem case8MRows_26_len : case8MRows_26.length = 50 := by simp only [case8MRows_26, List.length_cons, List.length_nil]

theorem case8NBound_c26 (i : ℕ) (h1 : 1224 ≤ i) (h2 : i < 1274) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1249
    (Packed53.rangeSplit 1236
      (Packed53.rangeSplit 1230
        (Packed53.rangeSplit 1227
          (Packed53.rangeSplit 1225
            (Packed53.rangeOne case8NBound_1224_ok)
            (Packed53.rangeSplit 1226
              (Packed53.rangeOne case8NBound_1225_ok)
              (Packed53.rangeOne case8NBound_1226_ok)))
          (Packed53.rangeSplit 1228
            (Packed53.rangeOne case8NBound_1227_ok)
            (Packed53.rangeSplit 1229
              (Packed53.rangeOne case8NBound_1228_ok)
              (Packed53.rangeOne case8NBound_1229_ok))))
        (Packed53.rangeSplit 1233
          (Packed53.rangeSplit 1231
            (Packed53.rangeOne case8NBound_1230_ok)
            (Packed53.rangeSplit 1232
              (Packed53.rangeOne case8NBound_1231_ok)
              (Packed53.rangeOne case8NBound_1232_ok)))
          (Packed53.rangeSplit 1234
            (Packed53.rangeOne case8NBound_1233_ok)
            (Packed53.rangeSplit 1235
              (Packed53.rangeOne case8NBound_1234_ok)
              (Packed53.rangeOne case8NBound_1235_ok)))))
      (Packed53.rangeSplit 1242
        (Packed53.rangeSplit 1239
          (Packed53.rangeSplit 1237
            (Packed53.rangeOne case8NBound_1236_ok)
            (Packed53.rangeSplit 1238
              (Packed53.rangeOne case8NBound_1237_ok)
              (Packed53.rangeOne case8NBound_1238_ok)))
          (Packed53.rangeSplit 1240
            (Packed53.rangeOne case8NBound_1239_ok)
            (Packed53.rangeSplit 1241
              (Packed53.rangeOne case8NBound_1240_ok)
              (Packed53.rangeOne case8NBound_1241_ok))))
        (Packed53.rangeSplit 1245
          (Packed53.rangeSplit 1243
            (Packed53.rangeOne case8NBound_1242_ok)
            (Packed53.rangeSplit 1244
              (Packed53.rangeOne case8NBound_1243_ok)
              (Packed53.rangeOne case8NBound_1244_ok)))
          (Packed53.rangeSplit 1247
            (Packed53.rangeSplit 1246
              (Packed53.rangeOne case8NBound_1245_ok)
              (Packed53.rangeOne case8NBound_1246_ok))
            (Packed53.rangeSplit 1248
              (Packed53.rangeOne case8NBound_1247_ok)
              (Packed53.rangeOne case8NBound_1248_ok))))))
    (Packed53.rangeSplit 1261
      (Packed53.rangeSplit 1255
        (Packed53.rangeSplit 1252
          (Packed53.rangeSplit 1250
            (Packed53.rangeOne case8NBound_1249_ok)
            (Packed53.rangeSplit 1251
              (Packed53.rangeOne case8NBound_1250_ok)
              (Packed53.rangeOne case8NBound_1251_ok)))
          (Packed53.rangeSplit 1253
            (Packed53.rangeOne case8NBound_1252_ok)
            (Packed53.rangeSplit 1254
              (Packed53.rangeOne case8NBound_1253_ok)
              (Packed53.rangeOne case8NBound_1254_ok))))
        (Packed53.rangeSplit 1258
          (Packed53.rangeSplit 1256
            (Packed53.rangeOne case8NBound_1255_ok)
            (Packed53.rangeSplit 1257
              (Packed53.rangeOne case8NBound_1256_ok)
              (Packed53.rangeOne case8NBound_1257_ok)))
          (Packed53.rangeSplit 1259
            (Packed53.rangeOne case8NBound_1258_ok)
            (Packed53.rangeSplit 1260
              (Packed53.rangeOne case8NBound_1259_ok)
              (Packed53.rangeOne case8NBound_1260_ok)))))
      (Packed53.rangeSplit 1267
        (Packed53.rangeSplit 1264
          (Packed53.rangeSplit 1262
            (Packed53.rangeOne case8NBound_1261_ok)
            (Packed53.rangeSplit 1263
              (Packed53.rangeOne case8NBound_1262_ok)
              (Packed53.rangeOne case8NBound_1263_ok)))
          (Packed53.rangeSplit 1265
            (Packed53.rangeOne case8NBound_1264_ok)
            (Packed53.rangeSplit 1266
              (Packed53.rangeOne case8NBound_1265_ok)
              (Packed53.rangeOne case8NBound_1266_ok))))
        (Packed53.rangeSplit 1270
          (Packed53.rangeSplit 1268
            (Packed53.rangeOne case8NBound_1267_ok)
            (Packed53.rangeSplit 1269
              (Packed53.rangeOne case8NBound_1268_ok)
              (Packed53.rangeOne case8NBound_1269_ok)))
          (Packed53.rangeSplit 1272
            (Packed53.rangeSplit 1271
              (Packed53.rangeOne case8NBound_1270_ok)
              (Packed53.rangeOne case8NBound_1271_ok))
            (Packed53.rangeSplit 1273
              (Packed53.rangeOne case8NBound_1272_ok)
              (Packed53.rangeOne case8NBound_1273_ok)))))))

theorem case8MRow_bind_c26 (i : ℕ) (h1 : 1224 ≤ i) (h2 : i < 1274) :
    case8MRows_26.getD (i - 1224) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1249
    (Packed53.rangeSplit 1236
      (Packed53.rangeSplit 1230
        (Packed53.rangeSplit 1227
          (Packed53.rangeSplit 1225
            (Packed53.rangeOne case8MRow_1224_bind)
            (Packed53.rangeSplit 1226
              (Packed53.rangeOne case8MRow_1225_bind)
              (Packed53.rangeOne case8MRow_1226_bind)))
          (Packed53.rangeSplit 1228
            (Packed53.rangeOne case8MRow_1227_bind)
            (Packed53.rangeSplit 1229
              (Packed53.rangeOne case8MRow_1228_bind)
              (Packed53.rangeOne case8MRow_1229_bind))))
        (Packed53.rangeSplit 1233
          (Packed53.rangeSplit 1231
            (Packed53.rangeOne case8MRow_1230_bind)
            (Packed53.rangeSplit 1232
              (Packed53.rangeOne case8MRow_1231_bind)
              (Packed53.rangeOne case8MRow_1232_bind)))
          (Packed53.rangeSplit 1234
            (Packed53.rangeOne case8MRow_1233_bind)
            (Packed53.rangeSplit 1235
              (Packed53.rangeOne case8MRow_1234_bind)
              (Packed53.rangeOne case8MRow_1235_bind)))))
      (Packed53.rangeSplit 1242
        (Packed53.rangeSplit 1239
          (Packed53.rangeSplit 1237
            (Packed53.rangeOne case8MRow_1236_bind)
            (Packed53.rangeSplit 1238
              (Packed53.rangeOne case8MRow_1237_bind)
              (Packed53.rangeOne case8MRow_1238_bind)))
          (Packed53.rangeSplit 1240
            (Packed53.rangeOne case8MRow_1239_bind)
            (Packed53.rangeSplit 1241
              (Packed53.rangeOne case8MRow_1240_bind)
              (Packed53.rangeOne case8MRow_1241_bind))))
        (Packed53.rangeSplit 1245
          (Packed53.rangeSplit 1243
            (Packed53.rangeOne case8MRow_1242_bind)
            (Packed53.rangeSplit 1244
              (Packed53.rangeOne case8MRow_1243_bind)
              (Packed53.rangeOne case8MRow_1244_bind)))
          (Packed53.rangeSplit 1247
            (Packed53.rangeSplit 1246
              (Packed53.rangeOne case8MRow_1245_bind)
              (Packed53.rangeOne case8MRow_1246_bind))
            (Packed53.rangeSplit 1248
              (Packed53.rangeOne case8MRow_1247_bind)
              (Packed53.rangeOne case8MRow_1248_bind))))))
    (Packed53.rangeSplit 1261
      (Packed53.rangeSplit 1255
        (Packed53.rangeSplit 1252
          (Packed53.rangeSplit 1250
            (Packed53.rangeOne case8MRow_1249_bind)
            (Packed53.rangeSplit 1251
              (Packed53.rangeOne case8MRow_1250_bind)
              (Packed53.rangeOne case8MRow_1251_bind)))
          (Packed53.rangeSplit 1253
            (Packed53.rangeOne case8MRow_1252_bind)
            (Packed53.rangeSplit 1254
              (Packed53.rangeOne case8MRow_1253_bind)
              (Packed53.rangeOne case8MRow_1254_bind))))
        (Packed53.rangeSplit 1258
          (Packed53.rangeSplit 1256
            (Packed53.rangeOne case8MRow_1255_bind)
            (Packed53.rangeSplit 1257
              (Packed53.rangeOne case8MRow_1256_bind)
              (Packed53.rangeOne case8MRow_1257_bind)))
          (Packed53.rangeSplit 1259
            (Packed53.rangeOne case8MRow_1258_bind)
            (Packed53.rangeSplit 1260
              (Packed53.rangeOne case8MRow_1259_bind)
              (Packed53.rangeOne case8MRow_1260_bind)))))
      (Packed53.rangeSplit 1267
        (Packed53.rangeSplit 1264
          (Packed53.rangeSplit 1262
            (Packed53.rangeOne case8MRow_1261_bind)
            (Packed53.rangeSplit 1263
              (Packed53.rangeOne case8MRow_1262_bind)
              (Packed53.rangeOne case8MRow_1263_bind)))
          (Packed53.rangeSplit 1265
            (Packed53.rangeOne case8MRow_1264_bind)
            (Packed53.rangeSplit 1266
              (Packed53.rangeOne case8MRow_1265_bind)
              (Packed53.rangeOne case8MRow_1266_bind))))
        (Packed53.rangeSplit 1270
          (Packed53.rangeSplit 1268
            (Packed53.rangeOne case8MRow_1267_bind)
            (Packed53.rangeSplit 1269
              (Packed53.rangeOne case8MRow_1268_bind)
              (Packed53.rangeOne case8MRow_1269_bind)))
          (Packed53.rangeSplit 1272
            (Packed53.rangeSplit 1271
              (Packed53.rangeOne case8MRow_1270_bind)
              (Packed53.rangeOne case8MRow_1271_bind))
            (Packed53.rangeSplit 1273
              (Packed53.rangeOne case8MRow_1272_bind)
              (Packed53.rangeOne case8MRow_1273_bind)))))))

theorem case8Row_ok_c26 (i : ℕ) (h1 : 1224 ≤ i) (h2 : i < 1274) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MRows_26.getD (i - 1224) []) case8NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1249
    (Packed53.rangeSplit 1236
      (Packed53.rangeSplit 1230
        (Packed53.rangeSplit 1227
          (Packed53.rangeSplit 1225
            (Packed53.rangeOne case8Row_1224_ok)
            (Packed53.rangeSplit 1226
              (Packed53.rangeOne case8Row_1225_ok)
              (Packed53.rangeOne case8Row_1226_ok)))
          (Packed53.rangeSplit 1228
            (Packed53.rangeOne case8Row_1227_ok)
            (Packed53.rangeSplit 1229
              (Packed53.rangeOne case8Row_1228_ok)
              (Packed53.rangeOne case8Row_1229_ok))))
        (Packed53.rangeSplit 1233
          (Packed53.rangeSplit 1231
            (Packed53.rangeOne case8Row_1230_ok)
            (Packed53.rangeSplit 1232
              (Packed53.rangeOne case8Row_1231_ok)
              (Packed53.rangeOne case8Row_1232_ok)))
          (Packed53.rangeSplit 1234
            (Packed53.rangeOne case8Row_1233_ok)
            (Packed53.rangeSplit 1235
              (Packed53.rangeOne case8Row_1234_ok)
              (Packed53.rangeOne case8Row_1235_ok)))))
      (Packed53.rangeSplit 1242
        (Packed53.rangeSplit 1239
          (Packed53.rangeSplit 1237
            (Packed53.rangeOne case8Row_1236_ok)
            (Packed53.rangeSplit 1238
              (Packed53.rangeOne case8Row_1237_ok)
              (Packed53.rangeOne case8Row_1238_ok)))
          (Packed53.rangeSplit 1240
            (Packed53.rangeOne case8Row_1239_ok)
            (Packed53.rangeSplit 1241
              (Packed53.rangeOne case8Row_1240_ok)
              (Packed53.rangeOne case8Row_1241_ok))))
        (Packed53.rangeSplit 1245
          (Packed53.rangeSplit 1243
            (Packed53.rangeOne case8Row_1242_ok)
            (Packed53.rangeSplit 1244
              (Packed53.rangeOne case8Row_1243_ok)
              (Packed53.rangeOne case8Row_1244_ok)))
          (Packed53.rangeSplit 1247
            (Packed53.rangeSplit 1246
              (Packed53.rangeOne case8Row_1245_ok)
              (Packed53.rangeOne case8Row_1246_ok))
            (Packed53.rangeSplit 1248
              (Packed53.rangeOne case8Row_1247_ok)
              (Packed53.rangeOne case8Row_1248_ok))))))
    (Packed53.rangeSplit 1261
      (Packed53.rangeSplit 1255
        (Packed53.rangeSplit 1252
          (Packed53.rangeSplit 1250
            (Packed53.rangeOne case8Row_1249_ok)
            (Packed53.rangeSplit 1251
              (Packed53.rangeOne case8Row_1250_ok)
              (Packed53.rangeOne case8Row_1251_ok)))
          (Packed53.rangeSplit 1253
            (Packed53.rangeOne case8Row_1252_ok)
            (Packed53.rangeSplit 1254
              (Packed53.rangeOne case8Row_1253_ok)
              (Packed53.rangeOne case8Row_1254_ok))))
        (Packed53.rangeSplit 1258
          (Packed53.rangeSplit 1256
            (Packed53.rangeOne case8Row_1255_ok)
            (Packed53.rangeSplit 1257
              (Packed53.rangeOne case8Row_1256_ok)
              (Packed53.rangeOne case8Row_1257_ok)))
          (Packed53.rangeSplit 1259
            (Packed53.rangeOne case8Row_1258_ok)
            (Packed53.rangeSplit 1260
              (Packed53.rangeOne case8Row_1259_ok)
              (Packed53.rangeOne case8Row_1260_ok)))))
      (Packed53.rangeSplit 1267
        (Packed53.rangeSplit 1264
          (Packed53.rangeSplit 1262
            (Packed53.rangeOne case8Row_1261_ok)
            (Packed53.rangeSplit 1263
              (Packed53.rangeOne case8Row_1262_ok)
              (Packed53.rangeOne case8Row_1263_ok)))
          (Packed53.rangeSplit 1265
            (Packed53.rangeOne case8Row_1264_ok)
            (Packed53.rangeSplit 1266
              (Packed53.rangeOne case8Row_1265_ok)
              (Packed53.rangeOne case8Row_1266_ok))))
        (Packed53.rangeSplit 1270
          (Packed53.rangeSplit 1268
            (Packed53.rangeOne case8Row_1267_ok)
            (Packed53.rangeSplit 1269
              (Packed53.rangeOne case8Row_1268_ok)
              (Packed53.rangeOne case8Row_1269_ok)))
          (Packed53.rangeSplit 1272
            (Packed53.rangeSplit 1271
              (Packed53.rangeOne case8Row_1270_ok)
              (Packed53.rangeOne case8Row_1271_ok))
            (Packed53.rangeSplit 1273
              (Packed53.rangeOne case8Row_1272_ok)
              (Packed53.rangeOne case8Row_1273_ok)))))))

end Conjectures.Erdos.P931
