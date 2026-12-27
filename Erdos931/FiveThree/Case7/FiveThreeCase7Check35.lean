module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_1234 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1234_bind : case7MRow_1234 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1234_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1234 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1234_ok : checkLimbsB 32 4294967296 1009 1601 1234 0 (spComb 0 case7MRow_1234 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1235 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1235_bind : case7MRow_1235 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1235_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1235 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1235_ok : checkLimbsB 32 4294967296 1009 1601 1235 0 (spComb 0 case7MRow_1235 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1236 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1236_bind : case7MRow_1236 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1236_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1236 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1236_ok : checkLimbsB 32 4294967296 1009 1601 1236 0 (spComb 0 case7MRow_1236 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1237 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1237_bind : case7MRow_1237 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1237_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1237 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1237_ok : checkLimbsB 32 4294967296 1009 1601 1237 0 (spComb 0 case7MRow_1237 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1238 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1238_bind : case7MRow_1238 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1238_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1238 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1238_ok : checkLimbsB 32 4294967296 1009 1601 1238 0 (spComb 0 case7MRow_1238 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1239 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1239_bind : case7MRow_1239 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1239_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1239 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1239_ok : checkLimbsB 32 4294967296 1009 1601 1239 0 (spComb 0 case7MRow_1239 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1240 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1240_bind : case7MRow_1240 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1240_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1240 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1240_ok : checkLimbsB 32 4294967296 1009 1601 1240 0 (spComb 0 case7MRow_1240 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1241 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1241_bind : case7MRow_1241 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1241_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1241 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1241_ok : checkLimbsB 32 4294967296 1009 1601 1241 0 (spComb 0 case7MRow_1241 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1242 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1242_bind : case7MRow_1242 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1242_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1242 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1242_ok : checkLimbsB 32 4294967296 1009 1601 1242 0 (spComb 0 case7MRow_1242 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1243 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1243_bind : case7MRow_1243 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1243_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1243 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1243_ok : checkLimbsB 32 4294967296 1009 1601 1243 0 (spComb 0 case7MRow_1243 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1244 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1244_bind : case7MRow_1244 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1244_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1244 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1244_ok : checkLimbsB 32 4294967296 1009 1601 1244 0 (spComb 0 case7MRow_1244 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1245 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1245_bind : case7MRow_1245 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1245_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1245 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1245_ok : checkLimbsB 32 4294967296 1009 1601 1245 0 (spComb 0 case7MRow_1245 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1246 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1246_bind : case7MRow_1246 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1246_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1246 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1246_ok : checkLimbsB 32 4294967296 1009 1601 1246 0 (spComb 0 case7MRow_1246 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1247 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1247_bind : case7MRow_1247 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1247_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1247 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1247_ok : checkLimbsB 32 4294967296 1009 1601 1247 0 (spComb 0 case7MRow_1247 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1248 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1248_bind : case7MRow_1248 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1248_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1248 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1248_ok : checkLimbsB 32 4294967296 1009 1601 1248 0 (spComb 0 case7MRow_1248 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1249 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1249_bind : case7MRow_1249 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1249_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1249 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1249_ok : checkLimbsB 32 4294967296 1009 1601 1249 0 (spComb 0 case7MRow_1249 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1250 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1250_bind : case7MRow_1250 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1250_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1250 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1250_ok : checkLimbsB 32 4294967296 1009 1601 1250 0 (spComb 0 case7MRow_1250 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1251 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1251_bind : case7MRow_1251 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1251_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1251 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1251_ok : checkLimbsB 32 4294967296 1009 1601 1251 0 (spComb 0 case7MRow_1251 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1252 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1252_bind : case7MRow_1252 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1252_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1252 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1252_ok : checkLimbsB 32 4294967296 1009 1601 1252 0 (spComb 0 case7MRow_1252 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1253 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1253_bind : case7MRow_1253 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1253_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1253 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1253_ok : checkLimbsB 32 4294967296 1009 1601 1253 0 (spComb 0 case7MRow_1253 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1254 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1254_bind : case7MRow_1254 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1254_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1254 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1254_ok : checkLimbsB 32 4294967296 1009 1601 1254 0 (spComb 0 case7MRow_1254 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1255 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1255_bind : case7MRow_1255 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1255_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1255 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1255_ok : checkLimbsB 32 4294967296 1009 1601 1255 0 (spComb 0 case7MRow_1255 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1256 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1256_bind : case7MRow_1256 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1256_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1256 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1256_ok : checkLimbsB 32 4294967296 1009 1601 1256 0 (spComb 0 case7MRow_1256 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1257 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1257_bind : case7MRow_1257 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1257_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1257 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1257_ok : checkLimbsB 32 4294967296 1009 1601 1257 0 (spComb 0 case7MRow_1257 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1258 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1258_bind : case7MRow_1258 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1258_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1258 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1258_ok : checkLimbsB 32 4294967296 1009 1601 1258 0 (spComb 0 case7MRow_1258 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1259 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1259_bind : case7MRow_1259 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1259_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1259 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1259_ok : checkLimbsB 32 4294967296 1009 1601 1259 0 (spComb 0 case7MRow_1259 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1260 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1260_bind : case7MRow_1260 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1260_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1260 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1260_ok : checkLimbsB 32 4294967296 1009 1601 1260 0 (spComb 0 case7MRow_1260 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1261 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1261_bind : case7MRow_1261 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1261_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1261 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1261_ok : checkLimbsB 32 4294967296 1009 1601 1261 0 (spComb 0 case7MRow_1261 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1262 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1262_bind : case7MRow_1262 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1262_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1262 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1262_ok : checkLimbsB 32 4294967296 1009 1601 1262 0 (spComb 0 case7MRow_1262 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1263 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1263_bind : case7MRow_1263 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1263_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1263 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1263_ok : checkLimbsB 32 4294967296 1009 1601 1263 0 (spComb 0 case7MRow_1263 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1264 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1264_bind : case7MRow_1264 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1264_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1264 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1264_ok : checkLimbsB 32 4294967296 1009 1601 1264 0 (spComb 0 case7MRow_1264 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1265 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1265_bind : case7MRow_1265 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1265_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1265 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1265_ok : checkLimbsB 32 4294967296 1009 1601 1265 0 (spComb 0 case7MRow_1265 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1266 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1266_bind : case7MRow_1266 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1266_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1266 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1266_ok : checkLimbsB 32 4294967296 1009 1601 1266 0 (spComb 0 case7MRow_1266 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1267 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1267_bind : case7MRow_1267 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1267_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1267 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1267_ok : checkLimbsB 32 4294967296 1009 1601 1267 0 (spComb 0 case7MRow_1267 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1268 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1268_bind : case7MRow_1268 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1268_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1268 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1268_ok : checkLimbsB 32 4294967296 1009 1601 1268 0 (spComb 0 case7MRow_1268 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1269 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1269_bind : case7MRow_1269 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1269_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1269 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1269_ok : checkLimbsB 32 4294967296 1009 1601 1269 0 (spComb 0 case7MRow_1269 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1270 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1270_bind : case7MRow_1270 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1270_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1270 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1270_ok : checkLimbsB 32 4294967296 1009 1601 1270 0 (spComb 0 case7MRow_1270 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1271 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1271_bind : case7MRow_1271 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1271_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1271 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1271_ok : checkLimbsB 32 4294967296 1009 1601 1271 0 (spComb 0 case7MRow_1271 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1272 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1272_bind : case7MRow_1272 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1272_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1272 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1272_ok : checkLimbsB 32 4294967296 1009 1601 1272 0 (spComb 0 case7MRow_1272 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1273 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1273_bind : case7MRow_1273 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1273_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1273 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1273_ok : checkLimbsB 32 4294967296 1009 1601 1273 0 (spComb 0 case7MRow_1273 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1274 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1274_bind : case7MRow_1274 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1274_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1274 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1274_ok : checkLimbsB 32 4294967296 1009 1601 1274 0 (spComb 0 case7MRow_1274 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1275 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1275_bind : case7MRow_1275 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1275_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1275 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1275_ok : checkLimbsB 32 4294967296 1009 1601 1275 0 (spComb 0 case7MRow_1275 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1276 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1276_bind : case7MRow_1276 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1276_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1276 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1276_ok : checkLimbsB 32 4294967296 1009 1601 1276 0 (spComb 0 case7MRow_1276 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1277 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1277_bind : case7MRow_1277 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1277_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1277 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1277_ok : checkLimbsB 32 4294967296 1009 1601 1277 0 (spComb 0 case7MRow_1277 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1278 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1278_bind : case7MRow_1278 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1278_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1278 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1278_ok : checkLimbsB 32 4294967296 1009 1601 1278 0 (spComb 0 case7MRow_1278 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_35 : List (List ℕ) := [
  case7MRow_1234, case7MRow_1235, case7MRow_1236, case7MRow_1237, case7MRow_1238, case7MRow_1239, case7MRow_1240, case7MRow_1241,
  case7MRow_1242, case7MRow_1243, case7MRow_1244, case7MRow_1245, case7MRow_1246, case7MRow_1247, case7MRow_1248, case7MRow_1249,
  case7MRow_1250, case7MRow_1251, case7MRow_1252, case7MRow_1253, case7MRow_1254, case7MRow_1255, case7MRow_1256, case7MRow_1257,
  case7MRow_1258, case7MRow_1259, case7MRow_1260, case7MRow_1261, case7MRow_1262, case7MRow_1263, case7MRow_1264, case7MRow_1265,
  case7MRow_1266, case7MRow_1267, case7MRow_1268, case7MRow_1269, case7MRow_1270, case7MRow_1271, case7MRow_1272, case7MRow_1273,
  case7MRow_1274, case7MRow_1275, case7MRow_1276, case7MRow_1277, case7MRow_1278
]
theorem case7MRows_35_len : case7MRows_35.length = 45 := by simp only [case7MRows_35, List.length_cons, List.length_nil]

theorem case7NBound_c35 (i : ℕ) (h1 : 1234 ≤ i) (h2 : i < 1279) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1256
    (Packed53.rangeSplit 1245
      (Packed53.rangeSplit 1239
        (Packed53.rangeSplit 1236
          (Packed53.rangeSplit 1235
            (Packed53.rangeOne case7NBound_1234_ok)
            (Packed53.rangeOne case7NBound_1235_ok))
          (Packed53.rangeSplit 1237
            (Packed53.rangeOne case7NBound_1236_ok)
            (Packed53.rangeSplit 1238
              (Packed53.rangeOne case7NBound_1237_ok)
              (Packed53.rangeOne case7NBound_1238_ok))))
        (Packed53.rangeSplit 1242
          (Packed53.rangeSplit 1240
            (Packed53.rangeOne case7NBound_1239_ok)
            (Packed53.rangeSplit 1241
              (Packed53.rangeOne case7NBound_1240_ok)
              (Packed53.rangeOne case7NBound_1241_ok)))
          (Packed53.rangeSplit 1243
            (Packed53.rangeOne case7NBound_1242_ok)
            (Packed53.rangeSplit 1244
              (Packed53.rangeOne case7NBound_1243_ok)
              (Packed53.rangeOne case7NBound_1244_ok)))))
      (Packed53.rangeSplit 1250
        (Packed53.rangeSplit 1247
          (Packed53.rangeSplit 1246
            (Packed53.rangeOne case7NBound_1245_ok)
            (Packed53.rangeOne case7NBound_1246_ok))
          (Packed53.rangeSplit 1248
            (Packed53.rangeOne case7NBound_1247_ok)
            (Packed53.rangeSplit 1249
              (Packed53.rangeOne case7NBound_1248_ok)
              (Packed53.rangeOne case7NBound_1249_ok))))
        (Packed53.rangeSplit 1253
          (Packed53.rangeSplit 1251
            (Packed53.rangeOne case7NBound_1250_ok)
            (Packed53.rangeSplit 1252
              (Packed53.rangeOne case7NBound_1251_ok)
              (Packed53.rangeOne case7NBound_1252_ok)))
          (Packed53.rangeSplit 1254
            (Packed53.rangeOne case7NBound_1253_ok)
            (Packed53.rangeSplit 1255
              (Packed53.rangeOne case7NBound_1254_ok)
              (Packed53.rangeOne case7NBound_1255_ok))))))
    (Packed53.rangeSplit 1267
      (Packed53.rangeSplit 1261
        (Packed53.rangeSplit 1258
          (Packed53.rangeSplit 1257
            (Packed53.rangeOne case7NBound_1256_ok)
            (Packed53.rangeOne case7NBound_1257_ok))
          (Packed53.rangeSplit 1259
            (Packed53.rangeOne case7NBound_1258_ok)
            (Packed53.rangeSplit 1260
              (Packed53.rangeOne case7NBound_1259_ok)
              (Packed53.rangeOne case7NBound_1260_ok))))
        (Packed53.rangeSplit 1264
          (Packed53.rangeSplit 1262
            (Packed53.rangeOne case7NBound_1261_ok)
            (Packed53.rangeSplit 1263
              (Packed53.rangeOne case7NBound_1262_ok)
              (Packed53.rangeOne case7NBound_1263_ok)))
          (Packed53.rangeSplit 1265
            (Packed53.rangeOne case7NBound_1264_ok)
            (Packed53.rangeSplit 1266
              (Packed53.rangeOne case7NBound_1265_ok)
              (Packed53.rangeOne case7NBound_1266_ok)))))
      (Packed53.rangeSplit 1273
        (Packed53.rangeSplit 1270
          (Packed53.rangeSplit 1268
            (Packed53.rangeOne case7NBound_1267_ok)
            (Packed53.rangeSplit 1269
              (Packed53.rangeOne case7NBound_1268_ok)
              (Packed53.rangeOne case7NBound_1269_ok)))
          (Packed53.rangeSplit 1271
            (Packed53.rangeOne case7NBound_1270_ok)
            (Packed53.rangeSplit 1272
              (Packed53.rangeOne case7NBound_1271_ok)
              (Packed53.rangeOne case7NBound_1272_ok))))
        (Packed53.rangeSplit 1276
          (Packed53.rangeSplit 1274
            (Packed53.rangeOne case7NBound_1273_ok)
            (Packed53.rangeSplit 1275
              (Packed53.rangeOne case7NBound_1274_ok)
              (Packed53.rangeOne case7NBound_1275_ok)))
          (Packed53.rangeSplit 1277
            (Packed53.rangeOne case7NBound_1276_ok)
            (Packed53.rangeSplit 1278
              (Packed53.rangeOne case7NBound_1277_ok)
              (Packed53.rangeOne case7NBound_1278_ok)))))))

theorem case7MRow_bind_c35 (i : ℕ) (h1 : 1234 ≤ i) (h2 : i < 1279) :
    case7MRows_35.getD (i - 1234) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1256
    (Packed53.rangeSplit 1245
      (Packed53.rangeSplit 1239
        (Packed53.rangeSplit 1236
          (Packed53.rangeSplit 1235
            (Packed53.rangeOne case7MRow_1234_bind)
            (Packed53.rangeOne case7MRow_1235_bind))
          (Packed53.rangeSplit 1237
            (Packed53.rangeOne case7MRow_1236_bind)
            (Packed53.rangeSplit 1238
              (Packed53.rangeOne case7MRow_1237_bind)
              (Packed53.rangeOne case7MRow_1238_bind))))
        (Packed53.rangeSplit 1242
          (Packed53.rangeSplit 1240
            (Packed53.rangeOne case7MRow_1239_bind)
            (Packed53.rangeSplit 1241
              (Packed53.rangeOne case7MRow_1240_bind)
              (Packed53.rangeOne case7MRow_1241_bind)))
          (Packed53.rangeSplit 1243
            (Packed53.rangeOne case7MRow_1242_bind)
            (Packed53.rangeSplit 1244
              (Packed53.rangeOne case7MRow_1243_bind)
              (Packed53.rangeOne case7MRow_1244_bind)))))
      (Packed53.rangeSplit 1250
        (Packed53.rangeSplit 1247
          (Packed53.rangeSplit 1246
            (Packed53.rangeOne case7MRow_1245_bind)
            (Packed53.rangeOne case7MRow_1246_bind))
          (Packed53.rangeSplit 1248
            (Packed53.rangeOne case7MRow_1247_bind)
            (Packed53.rangeSplit 1249
              (Packed53.rangeOne case7MRow_1248_bind)
              (Packed53.rangeOne case7MRow_1249_bind))))
        (Packed53.rangeSplit 1253
          (Packed53.rangeSplit 1251
            (Packed53.rangeOne case7MRow_1250_bind)
            (Packed53.rangeSplit 1252
              (Packed53.rangeOne case7MRow_1251_bind)
              (Packed53.rangeOne case7MRow_1252_bind)))
          (Packed53.rangeSplit 1254
            (Packed53.rangeOne case7MRow_1253_bind)
            (Packed53.rangeSplit 1255
              (Packed53.rangeOne case7MRow_1254_bind)
              (Packed53.rangeOne case7MRow_1255_bind))))))
    (Packed53.rangeSplit 1267
      (Packed53.rangeSplit 1261
        (Packed53.rangeSplit 1258
          (Packed53.rangeSplit 1257
            (Packed53.rangeOne case7MRow_1256_bind)
            (Packed53.rangeOne case7MRow_1257_bind))
          (Packed53.rangeSplit 1259
            (Packed53.rangeOne case7MRow_1258_bind)
            (Packed53.rangeSplit 1260
              (Packed53.rangeOne case7MRow_1259_bind)
              (Packed53.rangeOne case7MRow_1260_bind))))
        (Packed53.rangeSplit 1264
          (Packed53.rangeSplit 1262
            (Packed53.rangeOne case7MRow_1261_bind)
            (Packed53.rangeSplit 1263
              (Packed53.rangeOne case7MRow_1262_bind)
              (Packed53.rangeOne case7MRow_1263_bind)))
          (Packed53.rangeSplit 1265
            (Packed53.rangeOne case7MRow_1264_bind)
            (Packed53.rangeSplit 1266
              (Packed53.rangeOne case7MRow_1265_bind)
              (Packed53.rangeOne case7MRow_1266_bind)))))
      (Packed53.rangeSplit 1273
        (Packed53.rangeSplit 1270
          (Packed53.rangeSplit 1268
            (Packed53.rangeOne case7MRow_1267_bind)
            (Packed53.rangeSplit 1269
              (Packed53.rangeOne case7MRow_1268_bind)
              (Packed53.rangeOne case7MRow_1269_bind)))
          (Packed53.rangeSplit 1271
            (Packed53.rangeOne case7MRow_1270_bind)
            (Packed53.rangeSplit 1272
              (Packed53.rangeOne case7MRow_1271_bind)
              (Packed53.rangeOne case7MRow_1272_bind))))
        (Packed53.rangeSplit 1276
          (Packed53.rangeSplit 1274
            (Packed53.rangeOne case7MRow_1273_bind)
            (Packed53.rangeSplit 1275
              (Packed53.rangeOne case7MRow_1274_bind)
              (Packed53.rangeOne case7MRow_1275_bind)))
          (Packed53.rangeSplit 1277
            (Packed53.rangeOne case7MRow_1276_bind)
            (Packed53.rangeSplit 1278
              (Packed53.rangeOne case7MRow_1277_bind)
              (Packed53.rangeOne case7MRow_1278_bind)))))))

theorem case7Row_ok_c35 (i : ℕ) (h1 : 1234 ≤ i) (h2 : i < 1279) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_35.getD (i - 1234) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1256
    (Packed53.rangeSplit 1245
      (Packed53.rangeSplit 1239
        (Packed53.rangeSplit 1236
          (Packed53.rangeSplit 1235
            (Packed53.rangeOne case7Row_1234_ok)
            (Packed53.rangeOne case7Row_1235_ok))
          (Packed53.rangeSplit 1237
            (Packed53.rangeOne case7Row_1236_ok)
            (Packed53.rangeSplit 1238
              (Packed53.rangeOne case7Row_1237_ok)
              (Packed53.rangeOne case7Row_1238_ok))))
        (Packed53.rangeSplit 1242
          (Packed53.rangeSplit 1240
            (Packed53.rangeOne case7Row_1239_ok)
            (Packed53.rangeSplit 1241
              (Packed53.rangeOne case7Row_1240_ok)
              (Packed53.rangeOne case7Row_1241_ok)))
          (Packed53.rangeSplit 1243
            (Packed53.rangeOne case7Row_1242_ok)
            (Packed53.rangeSplit 1244
              (Packed53.rangeOne case7Row_1243_ok)
              (Packed53.rangeOne case7Row_1244_ok)))))
      (Packed53.rangeSplit 1250
        (Packed53.rangeSplit 1247
          (Packed53.rangeSplit 1246
            (Packed53.rangeOne case7Row_1245_ok)
            (Packed53.rangeOne case7Row_1246_ok))
          (Packed53.rangeSplit 1248
            (Packed53.rangeOne case7Row_1247_ok)
            (Packed53.rangeSplit 1249
              (Packed53.rangeOne case7Row_1248_ok)
              (Packed53.rangeOne case7Row_1249_ok))))
        (Packed53.rangeSplit 1253
          (Packed53.rangeSplit 1251
            (Packed53.rangeOne case7Row_1250_ok)
            (Packed53.rangeSplit 1252
              (Packed53.rangeOne case7Row_1251_ok)
              (Packed53.rangeOne case7Row_1252_ok)))
          (Packed53.rangeSplit 1254
            (Packed53.rangeOne case7Row_1253_ok)
            (Packed53.rangeSplit 1255
              (Packed53.rangeOne case7Row_1254_ok)
              (Packed53.rangeOne case7Row_1255_ok))))))
    (Packed53.rangeSplit 1267
      (Packed53.rangeSplit 1261
        (Packed53.rangeSplit 1258
          (Packed53.rangeSplit 1257
            (Packed53.rangeOne case7Row_1256_ok)
            (Packed53.rangeOne case7Row_1257_ok))
          (Packed53.rangeSplit 1259
            (Packed53.rangeOne case7Row_1258_ok)
            (Packed53.rangeSplit 1260
              (Packed53.rangeOne case7Row_1259_ok)
              (Packed53.rangeOne case7Row_1260_ok))))
        (Packed53.rangeSplit 1264
          (Packed53.rangeSplit 1262
            (Packed53.rangeOne case7Row_1261_ok)
            (Packed53.rangeSplit 1263
              (Packed53.rangeOne case7Row_1262_ok)
              (Packed53.rangeOne case7Row_1263_ok)))
          (Packed53.rangeSplit 1265
            (Packed53.rangeOne case7Row_1264_ok)
            (Packed53.rangeSplit 1266
              (Packed53.rangeOne case7Row_1265_ok)
              (Packed53.rangeOne case7Row_1266_ok)))))
      (Packed53.rangeSplit 1273
        (Packed53.rangeSplit 1270
          (Packed53.rangeSplit 1268
            (Packed53.rangeOne case7Row_1267_ok)
            (Packed53.rangeSplit 1269
              (Packed53.rangeOne case7Row_1268_ok)
              (Packed53.rangeOne case7Row_1269_ok)))
          (Packed53.rangeSplit 1271
            (Packed53.rangeOne case7Row_1270_ok)
            (Packed53.rangeSplit 1272
              (Packed53.rangeOne case7Row_1271_ok)
              (Packed53.rangeOne case7Row_1272_ok))))
        (Packed53.rangeSplit 1276
          (Packed53.rangeSplit 1274
            (Packed53.rangeOne case7Row_1273_ok)
            (Packed53.rangeSplit 1275
              (Packed53.rangeOne case7Row_1274_ok)
              (Packed53.rangeOne case7Row_1275_ok)))
          (Packed53.rangeSplit 1277
            (Packed53.rangeOne case7Row_1276_ok)
            (Packed53.rangeSplit 1278
              (Packed53.rangeOne case7Row_1277_ok)
              (Packed53.rangeOne case7Row_1278_ok)))))))

end Conjectures.Erdos.P931
