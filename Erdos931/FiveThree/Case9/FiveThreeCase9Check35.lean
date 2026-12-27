module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1205 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1205 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1205_bind : case9MRow_1205 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1205 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1205_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1205 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1205_ok : checkLimbsB 32 4294967296 1009 1919 1205 0 (spComb 0 case9MRow_1205 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1206 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1206 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1206_bind : case9MRow_1206 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1206 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1206_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1206 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1206_ok : checkLimbsB 32 4294967296 1009 1919 1206 0 (spComb 0 case9MRow_1206 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1207 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1207 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1207_bind : case9MRow_1207 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1207 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1207_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1207 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1207_ok : checkLimbsB 32 4294967296 1009 1919 1207 0 (spComb 0 case9MRow_1207 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1208 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1208 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1208_bind : case9MRow_1208 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1208 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1208_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1208 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1208_ok : checkLimbsB 32 4294967296 1009 1919 1208 0 (spComb 0 case9MRow_1208 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1209 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1209 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1209_bind : case9MRow_1209 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1209 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1209_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1209 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1209_ok : checkLimbsB 32 4294967296 1009 1919 1209 0 (spComb 0 case9MRow_1209 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1210 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1210 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1210_bind : case9MRow_1210 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1210 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1210_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1210 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1210_ok : checkLimbsB 32 4294967296 1009 1919 1210 0 (spComb 0 case9MRow_1210 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1211 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1211 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1211_bind : case9MRow_1211 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1211 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1211_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1211 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1211_ok : checkLimbsB 32 4294967296 1009 1919 1211 0 (spComb 0 case9MRow_1211 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1212 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1212 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1212_bind : case9MRow_1212 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1212 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1212_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1212 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1212_ok : checkLimbsB 32 4294967296 1009 1919 1212 0 (spComb 0 case9MRow_1212 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1213 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1213 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1213_bind : case9MRow_1213 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1213 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1213_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1213 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1213_ok : checkLimbsB 32 4294967296 1009 1919 1213 0 (spComb 0 case9MRow_1213 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1214 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1214 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1214_bind : case9MRow_1214 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1214 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1214_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1214 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1214_ok : checkLimbsB 32 4294967296 1009 1919 1214 0 (spComb 0 case9MRow_1214 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1215 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1215 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1215_bind : case9MRow_1215 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1215 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1215_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1215 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1215_ok : checkLimbsB 32 4294967296 1009 1919 1215 0 (spComb 0 case9MRow_1215 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1216 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1216 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1216_bind : case9MRow_1216 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1216 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1216_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1216 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1216_ok : checkLimbsB 32 4294967296 1009 1919 1216 0 (spComb 0 case9MRow_1216 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1217 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1217 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1217_bind : case9MRow_1217 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1217 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1217_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1217 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1217_ok : checkLimbsB 32 4294967296 1009 1919 1217 0 (spComb 0 case9MRow_1217 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1218 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1218 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1218_bind : case9MRow_1218 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1218 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1218_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1218 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1218_ok : checkLimbsB 32 4294967296 1009 1919 1218 0 (spComb 0 case9MRow_1218 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1219 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1219 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1219_bind : case9MRow_1219 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1219 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1219_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1219 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1219_ok : checkLimbsB 32 4294967296 1009 1919 1219 0 (spComb 0 case9MRow_1219 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1220 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1220 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1220_bind : case9MRow_1220 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1220 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1220_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1220 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1220_ok : checkLimbsB 32 4294967296 1009 1919 1220 0 (spComb 0 case9MRow_1220 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1221 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1221_bind : case9MRow_1221 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1221_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1221 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1221_ok : checkLimbsB 32 4294967296 1009 1919 1221 0 (spComb 0 case9MRow_1221 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1222 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1222_bind : case9MRow_1222 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1222_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1222 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1222_ok : checkLimbsB 32 4294967296 1009 1919 1222 0 (spComb 0 case9MRow_1222 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1223 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1223_bind : case9MRow_1223 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1223_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1223 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1223_ok : checkLimbsB 32 4294967296 1009 1919 1223 0 (spComb 0 case9MRow_1223 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1224 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1224_bind : case9MRow_1224 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1224_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1224 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1224_ok : checkLimbsB 32 4294967296 1009 1919 1224 0 (spComb 0 case9MRow_1224 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1225 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1225_bind : case9MRow_1225 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1225_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1225 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1225_ok : checkLimbsB 32 4294967296 1009 1919 1225 0 (spComb 0 case9MRow_1225 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1226 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1226_bind : case9MRow_1226 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1226_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1226 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1226_ok : checkLimbsB 32 4294967296 1009 1919 1226 0 (spComb 0 case9MRow_1226 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1227 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1227_bind : case9MRow_1227 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1227_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1227 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1227_ok : checkLimbsB 32 4294967296 1009 1919 1227 0 (spComb 0 case9MRow_1227 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1228 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1228_bind : case9MRow_1228 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1228_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1228 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1228_ok : checkLimbsB 32 4294967296 1009 1919 1228 0 (spComb 0 case9MRow_1228 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1229 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1229_bind : case9MRow_1229 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1229_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1229 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1229_ok : checkLimbsB 32 4294967296 1009 1919 1229 0 (spComb 0 case9MRow_1229 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1230 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1230_bind : case9MRow_1230 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1230_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1230 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1230_ok : checkLimbsB 32 4294967296 1009 1919 1230 0 (spComb 0 case9MRow_1230 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1231 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1231_bind : case9MRow_1231 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1231_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1231 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1231_ok : checkLimbsB 32 4294967296 1009 1919 1231 0 (spComb 0 case9MRow_1231 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1232 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1232_bind : case9MRow_1232 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1232_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1232 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1232_ok : checkLimbsB 32 4294967296 1009 1919 1232 0 (spComb 0 case9MRow_1232 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1233 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1233_bind : case9MRow_1233 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1233_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1233 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1233_ok : checkLimbsB 32 4294967296 1009 1919 1233 0 (spComb 0 case9MRow_1233 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1234 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1234_bind : case9MRow_1234 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1234_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1234 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1234_ok : checkLimbsB 32 4294967296 1009 1919 1234 0 (spComb 0 case9MRow_1234 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1235 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1235_bind : case9MRow_1235 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1235_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1235 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1235_ok : checkLimbsB 32 4294967296 1009 1919 1235 0 (spComb 0 case9MRow_1235 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1236 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1236_bind : case9MRow_1236 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1236_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1236 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1236_ok : checkLimbsB 32 4294967296 1009 1919 1236 0 (spComb 0 case9MRow_1236 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1237 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1237_bind : case9MRow_1237 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1237_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1237 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1237_ok : checkLimbsB 32 4294967296 1009 1919 1237 0 (spComb 0 case9MRow_1237 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1238 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1238_bind : case9MRow_1238 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1238_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1238 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1238_ok : checkLimbsB 32 4294967296 1009 1919 1238 0 (spComb 0 case9MRow_1238 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
