module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_1221 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1221_bind : case4MRow_1221 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1221_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1221 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1221_ok : checkLimbsB 32 4294967296 1009 1664 1221 0 (spComb 0 case4MRow_1221 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1222 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1222_bind : case4MRow_1222 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1222_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1222 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1222_ok : checkLimbsB 32 4294967296 1009 1664 1222 0 (spComb 0 case4MRow_1222 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1223 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1223_bind : case4MRow_1223 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1223_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1223 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1223_ok : checkLimbsB 32 4294967296 1009 1664 1223 0 (spComb 0 case4MRow_1223 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1224 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1224_bind : case4MRow_1224 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1224_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1224 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1224_ok : checkLimbsB 32 4294967296 1009 1664 1224 0 (spComb 0 case4MRow_1224 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1225 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1225_bind : case4MRow_1225 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1225_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1225 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1225_ok : checkLimbsB 32 4294967296 1009 1664 1225 0 (spComb 0 case4MRow_1225 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1226 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1226_bind : case4MRow_1226 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1226_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1226 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1226_ok : checkLimbsB 32 4294967296 1009 1664 1226 0 (spComb 0 case4MRow_1226 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1227 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1227_bind : case4MRow_1227 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1227_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1227 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1227_ok : checkLimbsB 32 4294967296 1009 1664 1227 0 (spComb 0 case4MRow_1227 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1228 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1228_bind : case4MRow_1228 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1228_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1228 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1228_ok : checkLimbsB 32 4294967296 1009 1664 1228 0 (spComb 0 case4MRow_1228 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1229 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1229_bind : case4MRow_1229 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1229_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1229 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1229_ok : checkLimbsB 32 4294967296 1009 1664 1229 0 (spComb 0 case4MRow_1229 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1230 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1230_bind : case4MRow_1230 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1230_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1230 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1230_ok : checkLimbsB 32 4294967296 1009 1664 1230 0 (spComb 0 case4MRow_1230 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1231 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1231_bind : case4MRow_1231 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1231_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1231 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1231_ok : checkLimbsB 32 4294967296 1009 1664 1231 0 (spComb 0 case4MRow_1231 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1232 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1232_bind : case4MRow_1232 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1232_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1232 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1232_ok : checkLimbsB 32 4294967296 1009 1664 1232 0 (spComb 0 case4MRow_1232 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1233 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1233_bind : case4MRow_1233 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1233_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1233 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1233_ok : checkLimbsB 32 4294967296 1009 1664 1233 0 (spComb 0 case4MRow_1233 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1234 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1234_bind : case4MRow_1234 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1234_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1234 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1234_ok : checkLimbsB 32 4294967296 1009 1664 1234 0 (spComb 0 case4MRow_1234 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1235 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1235_bind : case4MRow_1235 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1235_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1235 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1235_ok : checkLimbsB 32 4294967296 1009 1664 1235 0 (spComb 0 case4MRow_1235 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1236 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1236_bind : case4MRow_1236 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1236_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1236 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1236_ok : checkLimbsB 32 4294967296 1009 1664 1236 0 (spComb 0 case4MRow_1236 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1237 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1237_bind : case4MRow_1237 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1237_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1237 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1237_ok : checkLimbsB 32 4294967296 1009 1664 1237 0 (spComb 0 case4MRow_1237 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1238 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1238_bind : case4MRow_1238 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1238_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1238 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1238_ok : checkLimbsB 32 4294967296 1009 1664 1238 0 (spComb 0 case4MRow_1238 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1239 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1239_bind : case4MRow_1239 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1239_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1239 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1239_ok : checkLimbsB 32 4294967296 1009 1664 1239 0 (spComb 0 case4MRow_1239 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1240 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1240_bind : case4MRow_1240 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1240_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1240 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1240_ok : checkLimbsB 32 4294967296 1009 1664 1240 0 (spComb 0 case4MRow_1240 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1241 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1241_bind : case4MRow_1241 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1241_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1241 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1241_ok : checkLimbsB 32 4294967296 1009 1664 1241 0 (spComb 0 case4MRow_1241 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1242 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1242_bind : case4MRow_1242 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1242_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1242 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1242_ok : checkLimbsB 32 4294967296 1009 1664 1242 0 (spComb 0 case4MRow_1242 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1243 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1243_bind : case4MRow_1243 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1243_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1243 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1243_ok : checkLimbsB 32 4294967296 1009 1664 1243 0 (spComb 0 case4MRow_1243 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1244 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1244_bind : case4MRow_1244 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1244_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1244 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1244_ok : checkLimbsB 32 4294967296 1009 1664 1244 0 (spComb 0 case4MRow_1244 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1245 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1245_bind : case4MRow_1245 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1245_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1245 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1245_ok : checkLimbsB 32 4294967296 1009 1664 1245 0 (spComb 0 case4MRow_1245 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1246 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1246_bind : case4MRow_1246 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1246_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1246 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1246_ok : checkLimbsB 32 4294967296 1009 1664 1246 0 (spComb 0 case4MRow_1246 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1247 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1247_bind : case4MRow_1247 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1247_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1247 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1247_ok : checkLimbsB 32 4294967296 1009 1664 1247 0 (spComb 0 case4MRow_1247 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1248 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1248_bind : case4MRow_1248 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1248_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1248 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1248_ok : checkLimbsB 32 4294967296 1009 1664 1248 0 (spComb 0 case4MRow_1248 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_34 : List (List ℕ) := [
  case4MRow_1221, case4MRow_1222, case4MRow_1223, case4MRow_1224, case4MRow_1225, case4MRow_1226, case4MRow_1227, case4MRow_1228,
  case4MRow_1229, case4MRow_1230, case4MRow_1231, case4MRow_1232, case4MRow_1233, case4MRow_1234, case4MRow_1235, case4MRow_1236,
  case4MRow_1237, case4MRow_1238, case4MRow_1239, case4MRow_1240, case4MRow_1241, case4MRow_1242, case4MRow_1243, case4MRow_1244,
  case4MRow_1245, case4MRow_1246, case4MRow_1247, case4MRow_1248
]
theorem case4MRows_34_len : case4MRows_34.length = 28 := by simp only [case4MRows_34, List.length_cons, List.length_nil]

theorem case4NBound_c34 (i : ℕ) (h1 : 1221 ≤ i) (h2 : i < 1249) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1235
    (Packed53.rangeSplit 1228
      (Packed53.rangeSplit 1224
        (Packed53.rangeSplit 1222
          (Packed53.rangeOne case4NBound_1221_ok)
          (Packed53.rangeSplit 1223
            (Packed53.rangeOne case4NBound_1222_ok)
            (Packed53.rangeOne case4NBound_1223_ok)))
        (Packed53.rangeSplit 1226
          (Packed53.rangeSplit 1225
            (Packed53.rangeOne case4NBound_1224_ok)
            (Packed53.rangeOne case4NBound_1225_ok))
          (Packed53.rangeSplit 1227
            (Packed53.rangeOne case4NBound_1226_ok)
            (Packed53.rangeOne case4NBound_1227_ok))))
      (Packed53.rangeSplit 1231
        (Packed53.rangeSplit 1229
          (Packed53.rangeOne case4NBound_1228_ok)
          (Packed53.rangeSplit 1230
            (Packed53.rangeOne case4NBound_1229_ok)
            (Packed53.rangeOne case4NBound_1230_ok)))
        (Packed53.rangeSplit 1233
          (Packed53.rangeSplit 1232
            (Packed53.rangeOne case4NBound_1231_ok)
            (Packed53.rangeOne case4NBound_1232_ok))
          (Packed53.rangeSplit 1234
            (Packed53.rangeOne case4NBound_1233_ok)
            (Packed53.rangeOne case4NBound_1234_ok)))))
    (Packed53.rangeSplit 1242
      (Packed53.rangeSplit 1238
        (Packed53.rangeSplit 1236
          (Packed53.rangeOne case4NBound_1235_ok)
          (Packed53.rangeSplit 1237
            (Packed53.rangeOne case4NBound_1236_ok)
            (Packed53.rangeOne case4NBound_1237_ok)))
        (Packed53.rangeSplit 1240
          (Packed53.rangeSplit 1239
            (Packed53.rangeOne case4NBound_1238_ok)
            (Packed53.rangeOne case4NBound_1239_ok))
          (Packed53.rangeSplit 1241
            (Packed53.rangeOne case4NBound_1240_ok)
            (Packed53.rangeOne case4NBound_1241_ok))))
      (Packed53.rangeSplit 1245
        (Packed53.rangeSplit 1243
          (Packed53.rangeOne case4NBound_1242_ok)
          (Packed53.rangeSplit 1244
            (Packed53.rangeOne case4NBound_1243_ok)
            (Packed53.rangeOne case4NBound_1244_ok)))
        (Packed53.rangeSplit 1247
          (Packed53.rangeSplit 1246
            (Packed53.rangeOne case4NBound_1245_ok)
            (Packed53.rangeOne case4NBound_1246_ok))
          (Packed53.rangeSplit 1248
            (Packed53.rangeOne case4NBound_1247_ok)
            (Packed53.rangeOne case4NBound_1248_ok))))))

theorem case4MRow_bind_c34 (i : ℕ) (h1 : 1221 ≤ i) (h2 : i < 1249) :
    case4MRows_34.getD (i - 1221) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1235
    (Packed53.rangeSplit 1228
      (Packed53.rangeSplit 1224
        (Packed53.rangeSplit 1222
          (Packed53.rangeOne case4MRow_1221_bind)
          (Packed53.rangeSplit 1223
            (Packed53.rangeOne case4MRow_1222_bind)
            (Packed53.rangeOne case4MRow_1223_bind)))
        (Packed53.rangeSplit 1226
          (Packed53.rangeSplit 1225
            (Packed53.rangeOne case4MRow_1224_bind)
            (Packed53.rangeOne case4MRow_1225_bind))
          (Packed53.rangeSplit 1227
            (Packed53.rangeOne case4MRow_1226_bind)
            (Packed53.rangeOne case4MRow_1227_bind))))
      (Packed53.rangeSplit 1231
        (Packed53.rangeSplit 1229
          (Packed53.rangeOne case4MRow_1228_bind)
          (Packed53.rangeSplit 1230
            (Packed53.rangeOne case4MRow_1229_bind)
            (Packed53.rangeOne case4MRow_1230_bind)))
        (Packed53.rangeSplit 1233
          (Packed53.rangeSplit 1232
            (Packed53.rangeOne case4MRow_1231_bind)
            (Packed53.rangeOne case4MRow_1232_bind))
          (Packed53.rangeSplit 1234
            (Packed53.rangeOne case4MRow_1233_bind)
            (Packed53.rangeOne case4MRow_1234_bind)))))
    (Packed53.rangeSplit 1242
      (Packed53.rangeSplit 1238
        (Packed53.rangeSplit 1236
          (Packed53.rangeOne case4MRow_1235_bind)
          (Packed53.rangeSplit 1237
            (Packed53.rangeOne case4MRow_1236_bind)
            (Packed53.rangeOne case4MRow_1237_bind)))
        (Packed53.rangeSplit 1240
          (Packed53.rangeSplit 1239
            (Packed53.rangeOne case4MRow_1238_bind)
            (Packed53.rangeOne case4MRow_1239_bind))
          (Packed53.rangeSplit 1241
            (Packed53.rangeOne case4MRow_1240_bind)
            (Packed53.rangeOne case4MRow_1241_bind))))
      (Packed53.rangeSplit 1245
        (Packed53.rangeSplit 1243
          (Packed53.rangeOne case4MRow_1242_bind)
          (Packed53.rangeSplit 1244
            (Packed53.rangeOne case4MRow_1243_bind)
            (Packed53.rangeOne case4MRow_1244_bind)))
        (Packed53.rangeSplit 1247
          (Packed53.rangeSplit 1246
            (Packed53.rangeOne case4MRow_1245_bind)
            (Packed53.rangeOne case4MRow_1246_bind))
          (Packed53.rangeSplit 1248
            (Packed53.rangeOne case4MRow_1247_bind)
            (Packed53.rangeOne case4MRow_1248_bind))))))

theorem case4Row_ok_c34 (i : ℕ) (h1 : 1221 ≤ i) (h2 : i < 1249) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_34.getD (i - 1221) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1235
    (Packed53.rangeSplit 1228
      (Packed53.rangeSplit 1224
        (Packed53.rangeSplit 1222
          (Packed53.rangeOne case4Row_1221_ok)
          (Packed53.rangeSplit 1223
            (Packed53.rangeOne case4Row_1222_ok)
            (Packed53.rangeOne case4Row_1223_ok)))
        (Packed53.rangeSplit 1226
          (Packed53.rangeSplit 1225
            (Packed53.rangeOne case4Row_1224_ok)
            (Packed53.rangeOne case4Row_1225_ok))
          (Packed53.rangeSplit 1227
            (Packed53.rangeOne case4Row_1226_ok)
            (Packed53.rangeOne case4Row_1227_ok))))
      (Packed53.rangeSplit 1231
        (Packed53.rangeSplit 1229
          (Packed53.rangeOne case4Row_1228_ok)
          (Packed53.rangeSplit 1230
            (Packed53.rangeOne case4Row_1229_ok)
            (Packed53.rangeOne case4Row_1230_ok)))
        (Packed53.rangeSplit 1233
          (Packed53.rangeSplit 1232
            (Packed53.rangeOne case4Row_1231_ok)
            (Packed53.rangeOne case4Row_1232_ok))
          (Packed53.rangeSplit 1234
            (Packed53.rangeOne case4Row_1233_ok)
            (Packed53.rangeOne case4Row_1234_ok)))))
    (Packed53.rangeSplit 1242
      (Packed53.rangeSplit 1238
        (Packed53.rangeSplit 1236
          (Packed53.rangeOne case4Row_1235_ok)
          (Packed53.rangeSplit 1237
            (Packed53.rangeOne case4Row_1236_ok)
            (Packed53.rangeOne case4Row_1237_ok)))
        (Packed53.rangeSplit 1240
          (Packed53.rangeSplit 1239
            (Packed53.rangeOne case4Row_1238_ok)
            (Packed53.rangeOne case4Row_1239_ok))
          (Packed53.rangeSplit 1241
            (Packed53.rangeOne case4Row_1240_ok)
            (Packed53.rangeOne case4Row_1241_ok))))
      (Packed53.rangeSplit 1245
        (Packed53.rangeSplit 1243
          (Packed53.rangeOne case4Row_1242_ok)
          (Packed53.rangeSplit 1244
            (Packed53.rangeOne case4Row_1243_ok)
            (Packed53.rangeOne case4Row_1244_ok)))
        (Packed53.rangeSplit 1247
          (Packed53.rangeSplit 1246
            (Packed53.rangeOne case4Row_1245_ok)
            (Packed53.rangeOne case4Row_1246_ok))
          (Packed53.rangeSplit 1248
            (Packed53.rangeOne case4Row_1247_ok)
            (Packed53.rangeOne case4Row_1248_ok))))))

end Conjectures.Erdos.P931
