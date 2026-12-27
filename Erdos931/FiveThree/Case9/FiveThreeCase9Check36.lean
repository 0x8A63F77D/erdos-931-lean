module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1239 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1239_bind : case9MRow_1239 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1239_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1239 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1239_ok : checkLimbsB 32 4294967296 1009 1919 1239 0 (spComb 0 case9MRow_1239 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1240 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1240_bind : case9MRow_1240 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1240_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1240 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1240_ok : checkLimbsB 32 4294967296 1009 1919 1240 0 (spComb 0 case9MRow_1240 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1241 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1241_bind : case9MRow_1241 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1241_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1241 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1241_ok : checkLimbsB 32 4294967296 1009 1919 1241 0 (spComb 0 case9MRow_1241 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1242 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1242_bind : case9MRow_1242 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1242_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1242 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1242_ok : checkLimbsB 32 4294967296 1009 1919 1242 0 (spComb 0 case9MRow_1242 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1243 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1243_bind : case9MRow_1243 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1243_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1243 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1243_ok : checkLimbsB 32 4294967296 1009 1919 1243 0 (spComb 0 case9MRow_1243 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1244 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1244_bind : case9MRow_1244 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1244_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1244 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1244_ok : checkLimbsB 32 4294967296 1009 1919 1244 0 (spComb 0 case9MRow_1244 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1245 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1245_bind : case9MRow_1245 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1245_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1245 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1245_ok : checkLimbsB 32 4294967296 1009 1919 1245 0 (spComb 0 case9MRow_1245 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1246 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1246_bind : case9MRow_1246 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1246_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1246 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1246_ok : checkLimbsB 32 4294967296 1009 1919 1246 0 (spComb 0 case9MRow_1246 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1247 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1247_bind : case9MRow_1247 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1247_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1247 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1247_ok : checkLimbsB 32 4294967296 1009 1919 1247 0 (spComb 0 case9MRow_1247 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1248 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1248_bind : case9MRow_1248 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1248_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1248 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1248_ok : checkLimbsB 32 4294967296 1009 1919 1248 0 (spComb 0 case9MRow_1248 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1249 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1249_bind : case9MRow_1249 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1249_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1249 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1249_ok : checkLimbsB 32 4294967296 1009 1919 1249 0 (spComb 0 case9MRow_1249 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1250 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1250_bind : case9MRow_1250 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1250_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1250 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1250_ok : checkLimbsB 32 4294967296 1009 1919 1250 0 (spComb 0 case9MRow_1250 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1251 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1251_bind : case9MRow_1251 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1251_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1251 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1251_ok : checkLimbsB 32 4294967296 1009 1919 1251 0 (spComb 0 case9MRow_1251 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1252 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1252_bind : case9MRow_1252 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1252_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1252 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1252_ok : checkLimbsB 32 4294967296 1009 1919 1252 0 (spComb 0 case9MRow_1252 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1253 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1253_bind : case9MRow_1253 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1253_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1253 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1253_ok : checkLimbsB 32 4294967296 1009 1919 1253 0 (spComb 0 case9MRow_1253 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1254 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1254_bind : case9MRow_1254 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1254_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1254 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1254_ok : checkLimbsB 32 4294967296 1009 1919 1254 0 (spComb 0 case9MRow_1254 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1255 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1255_bind : case9MRow_1255 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1255_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1255 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1255_ok : checkLimbsB 32 4294967296 1009 1919 1255 0 (spComb 0 case9MRow_1255 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1256 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1256_bind : case9MRow_1256 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1256_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1256 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1256_ok : checkLimbsB 32 4294967296 1009 1919 1256 0 (spComb 0 case9MRow_1256 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1257 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1257_bind : case9MRow_1257 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1257_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1257 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1257_ok : checkLimbsB 32 4294967296 1009 1919 1257 0 (spComb 0 case9MRow_1257 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1258 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1258_bind : case9MRow_1258 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1258_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1258 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1258_ok : checkLimbsB 32 4294967296 1009 1919 1258 0 (spComb 0 case9MRow_1258 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1259 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1259_bind : case9MRow_1259 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1259_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1259 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1259_ok : checkLimbsB 32 4294967296 1009 1919 1259 0 (spComb 0 case9MRow_1259 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
