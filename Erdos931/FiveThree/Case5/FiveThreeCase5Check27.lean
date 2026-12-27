module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_1221 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1221_bind : case5MRow_1221 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1221_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1221 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1221_ok : checkLimbsB 32 4294967296 1009 1397 1221 0 (spComb 0 case5MRow_1221 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1222 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1222_bind : case5MRow_1222 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1222_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1222 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1222_ok : checkLimbsB 32 4294967296 1009 1397 1222 0 (spComb 0 case5MRow_1222 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1223 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1223_bind : case5MRow_1223 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1223_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1223 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1223_ok : checkLimbsB 32 4294967296 1009 1397 1223 0 (spComb 0 case5MRow_1223 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1224 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1224_bind : case5MRow_1224 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1224_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1224 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1224_ok : checkLimbsB 32 4294967296 1009 1397 1224 0 (spComb 0 case5MRow_1224 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1225 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1225_bind : case5MRow_1225 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1225_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1225 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1225_ok : checkLimbsB 32 4294967296 1009 1397 1225 0 (spComb 0 case5MRow_1225 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1226 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1226_bind : case5MRow_1226 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1226_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1226 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1226_ok : checkLimbsB 32 4294967296 1009 1397 1226 0 (spComb 0 case5MRow_1226 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1227 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1227_bind : case5MRow_1227 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1227_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1227 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1227_ok : checkLimbsB 32 4294967296 1009 1397 1227 0 (spComb 0 case5MRow_1227 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1228 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1228_bind : case5MRow_1228 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1228_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1228 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1228_ok : checkLimbsB 32 4294967296 1009 1397 1228 0 (spComb 0 case5MRow_1228 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1229 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1229_bind : case5MRow_1229 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1229_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1229 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1229_ok : checkLimbsB 32 4294967296 1009 1397 1229 0 (spComb 0 case5MRow_1229 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1230 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1230_bind : case5MRow_1230 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1230_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1230 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1230_ok : checkLimbsB 32 4294967296 1009 1397 1230 0 (spComb 0 case5MRow_1230 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1231 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1231_bind : case5MRow_1231 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1231_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1231 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1231_ok : checkLimbsB 32 4294967296 1009 1397 1231 0 (spComb 0 case5MRow_1231 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1232 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1232_bind : case5MRow_1232 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1232_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1232 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1232_ok : checkLimbsB 32 4294967296 1009 1397 1232 0 (spComb 0 case5MRow_1232 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1233 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1233_bind : case5MRow_1233 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1233_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1233 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1233_ok : checkLimbsB 32 4294967296 1009 1397 1233 0 (spComb 0 case5MRow_1233 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1234 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1234_bind : case5MRow_1234 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1234_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1234 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1234_ok : checkLimbsB 32 4294967296 1009 1397 1234 0 (spComb 0 case5MRow_1234 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1235 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1235_bind : case5MRow_1235 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1235_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1235 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1235_ok : checkLimbsB 32 4294967296 1009 1397 1235 0 (spComb 0 case5MRow_1235 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1236 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1236_bind : case5MRow_1236 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1236_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1236 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1236_ok : checkLimbsB 32 4294967296 1009 1397 1236 0 (spComb 0 case5MRow_1236 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1237 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1237_bind : case5MRow_1237 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1237_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1237 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1237_ok : checkLimbsB 32 4294967296 1009 1397 1237 0 (spComb 0 case5MRow_1237 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1238 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1238_bind : case5MRow_1238 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1238_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1238 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1238_ok : checkLimbsB 32 4294967296 1009 1397 1238 0 (spComb 0 case5MRow_1238 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1239 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1239_bind : case5MRow_1239 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1239_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1239 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1239_ok : checkLimbsB 32 4294967296 1009 1397 1239 0 (spComb 0 case5MRow_1239 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1240 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1240_bind : case5MRow_1240 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1240_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1240 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1240_ok : checkLimbsB 32 4294967296 1009 1397 1240 0 (spComb 0 case5MRow_1240 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1241 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1241_bind : case5MRow_1241 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1241_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1241 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1241_ok : checkLimbsB 32 4294967296 1009 1397 1241 0 (spComb 0 case5MRow_1241 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1242 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1242_bind : case5MRow_1242 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1242_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1242 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1242_ok : checkLimbsB 32 4294967296 1009 1397 1242 0 (spComb 0 case5MRow_1242 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1243 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1243_bind : case5MRow_1243 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1243_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1243 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1243_ok : checkLimbsB 32 4294967296 1009 1397 1243 0 (spComb 0 case5MRow_1243 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1244 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1244_bind : case5MRow_1244 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1244_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1244 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1244_ok : checkLimbsB 32 4294967296 1009 1397 1244 0 (spComb 0 case5MRow_1244 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1245 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1245_bind : case5MRow_1245 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1245_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1245 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1245_ok : checkLimbsB 32 4294967296 1009 1397 1245 0 (spComb 0 case5MRow_1245 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1246 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1246_bind : case5MRow_1246 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1246_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1246 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1246_ok : checkLimbsB 32 4294967296 1009 1397 1246 0 (spComb 0 case5MRow_1246 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1247 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1247_bind : case5MRow_1247 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1247_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1247 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1247_ok : checkLimbsB 32 4294967296 1009 1397 1247 0 (spComb 0 case5MRow_1247 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1248 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1248_bind : case5MRow_1248 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1248_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1248 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1248_ok : checkLimbsB 32 4294967296 1009 1397 1248 0 (spComb 0 case5MRow_1248 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1249 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1249_bind : case5MRow_1249 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1249_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1249 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1249_ok : checkLimbsB 32 4294967296 1009 1397 1249 0 (spComb 0 case5MRow_1249 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1250 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1250_bind : case5MRow_1250 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1250_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1250 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1250_ok : checkLimbsB 32 4294967296 1009 1397 1250 0 (spComb 0 case5MRow_1250 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1251 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1251_bind : case5MRow_1251 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1251_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1251 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1251_ok : checkLimbsB 32 4294967296 1009 1397 1251 0 (spComb 0 case5MRow_1251 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1252 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1252_bind : case5MRow_1252 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1252_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1252 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1252_ok : checkLimbsB 32 4294967296 1009 1397 1252 0 (spComb 0 case5MRow_1252 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1253 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1253_bind : case5MRow_1253 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1253_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1253 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1253_ok : checkLimbsB 32 4294967296 1009 1397 1253 0 (spComb 0 case5MRow_1253 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1254 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1254_bind : case5MRow_1254 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1254_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1254 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1254_ok : checkLimbsB 32 4294967296 1009 1397 1254 0 (spComb 0 case5MRow_1254 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1255 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1255_bind : case5MRow_1255 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1255_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1255 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1255_ok : checkLimbsB 32 4294967296 1009 1397 1255 0 (spComb 0 case5MRow_1255 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1256 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1256_bind : case5MRow_1256 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1256_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1256 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1256_ok : checkLimbsB 32 4294967296 1009 1397 1256 0 (spComb 0 case5MRow_1256 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1257 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1257_bind : case5MRow_1257 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1257_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1257 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1257_ok : checkLimbsB 32 4294967296 1009 1397 1257 0 (spComb 0 case5MRow_1257 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1258 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1258_bind : case5MRow_1258 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1258_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1258 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1258_ok : checkLimbsB 32 4294967296 1009 1397 1258 0 (spComb 0 case5MRow_1258 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1259 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1259_bind : case5MRow_1259 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1259_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1259 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1259_ok : checkLimbsB 32 4294967296 1009 1397 1259 0 (spComb 0 case5MRow_1259 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1260 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1260_bind : case5MRow_1260 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1260_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1260 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1260_ok : checkLimbsB 32 4294967296 1009 1397 1260 0 (spComb 0 case5MRow_1260 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1261 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1261_bind : case5MRow_1261 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1261_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1261 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1261_ok : checkLimbsB 32 4294967296 1009 1397 1261 0 (spComb 0 case5MRow_1261 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1262 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1262_bind : case5MRow_1262 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1262_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1262 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1262_ok : checkLimbsB 32 4294967296 1009 1397 1262 0 (spComb 0 case5MRow_1262 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_27 : List (List ℕ) := [
  case5MRow_1221, case5MRow_1222, case5MRow_1223, case5MRow_1224, case5MRow_1225, case5MRow_1226, case5MRow_1227, case5MRow_1228,
  case5MRow_1229, case5MRow_1230, case5MRow_1231, case5MRow_1232, case5MRow_1233, case5MRow_1234, case5MRow_1235, case5MRow_1236,
  case5MRow_1237, case5MRow_1238, case5MRow_1239, case5MRow_1240, case5MRow_1241, case5MRow_1242, case5MRow_1243, case5MRow_1244,
  case5MRow_1245, case5MRow_1246, case5MRow_1247, case5MRow_1248, case5MRow_1249, case5MRow_1250, case5MRow_1251, case5MRow_1252,
  case5MRow_1253, case5MRow_1254, case5MRow_1255, case5MRow_1256, case5MRow_1257, case5MRow_1258, case5MRow_1259, case5MRow_1260,
  case5MRow_1261, case5MRow_1262
]
theorem case5MRows_27_len : case5MRows_27.length = 42 := by simp only [case5MRows_27, List.length_cons, List.length_nil]

theorem case5NBound_c27 (i : ℕ) (h1 : 1221 ≤ i) (h2 : i < 1263) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1242
    (Packed53.rangeSplit 1231
      (Packed53.rangeSplit 1226
        (Packed53.rangeSplit 1223
          (Packed53.rangeSplit 1222
            (Packed53.rangeOne case5NBound_1221_ok)
            (Packed53.rangeOne case5NBound_1222_ok))
          (Packed53.rangeSplit 1224
            (Packed53.rangeOne case5NBound_1223_ok)
            (Packed53.rangeSplit 1225
              (Packed53.rangeOne case5NBound_1224_ok)
              (Packed53.rangeOne case5NBound_1225_ok))))
        (Packed53.rangeSplit 1228
          (Packed53.rangeSplit 1227
            (Packed53.rangeOne case5NBound_1226_ok)
            (Packed53.rangeOne case5NBound_1227_ok))
          (Packed53.rangeSplit 1229
            (Packed53.rangeOne case5NBound_1228_ok)
            (Packed53.rangeSplit 1230
              (Packed53.rangeOne case5NBound_1229_ok)
              (Packed53.rangeOne case5NBound_1230_ok)))))
      (Packed53.rangeSplit 1236
        (Packed53.rangeSplit 1233
          (Packed53.rangeSplit 1232
            (Packed53.rangeOne case5NBound_1231_ok)
            (Packed53.rangeOne case5NBound_1232_ok))
          (Packed53.rangeSplit 1234
            (Packed53.rangeOne case5NBound_1233_ok)
            (Packed53.rangeSplit 1235
              (Packed53.rangeOne case5NBound_1234_ok)
              (Packed53.rangeOne case5NBound_1235_ok))))
        (Packed53.rangeSplit 1239
          (Packed53.rangeSplit 1237
            (Packed53.rangeOne case5NBound_1236_ok)
            (Packed53.rangeSplit 1238
              (Packed53.rangeOne case5NBound_1237_ok)
              (Packed53.rangeOne case5NBound_1238_ok)))
          (Packed53.rangeSplit 1240
            (Packed53.rangeOne case5NBound_1239_ok)
            (Packed53.rangeSplit 1241
              (Packed53.rangeOne case5NBound_1240_ok)
              (Packed53.rangeOne case5NBound_1241_ok))))))
    (Packed53.rangeSplit 1252
      (Packed53.rangeSplit 1247
        (Packed53.rangeSplit 1244
          (Packed53.rangeSplit 1243
            (Packed53.rangeOne case5NBound_1242_ok)
            (Packed53.rangeOne case5NBound_1243_ok))
          (Packed53.rangeSplit 1245
            (Packed53.rangeOne case5NBound_1244_ok)
            (Packed53.rangeSplit 1246
              (Packed53.rangeOne case5NBound_1245_ok)
              (Packed53.rangeOne case5NBound_1246_ok))))
        (Packed53.rangeSplit 1249
          (Packed53.rangeSplit 1248
            (Packed53.rangeOne case5NBound_1247_ok)
            (Packed53.rangeOne case5NBound_1248_ok))
          (Packed53.rangeSplit 1250
            (Packed53.rangeOne case5NBound_1249_ok)
            (Packed53.rangeSplit 1251
              (Packed53.rangeOne case5NBound_1250_ok)
              (Packed53.rangeOne case5NBound_1251_ok)))))
      (Packed53.rangeSplit 1257
        (Packed53.rangeSplit 1254
          (Packed53.rangeSplit 1253
            (Packed53.rangeOne case5NBound_1252_ok)
            (Packed53.rangeOne case5NBound_1253_ok))
          (Packed53.rangeSplit 1255
            (Packed53.rangeOne case5NBound_1254_ok)
            (Packed53.rangeSplit 1256
              (Packed53.rangeOne case5NBound_1255_ok)
              (Packed53.rangeOne case5NBound_1256_ok))))
        (Packed53.rangeSplit 1260
          (Packed53.rangeSplit 1258
            (Packed53.rangeOne case5NBound_1257_ok)
            (Packed53.rangeSplit 1259
              (Packed53.rangeOne case5NBound_1258_ok)
              (Packed53.rangeOne case5NBound_1259_ok)))
          (Packed53.rangeSplit 1261
            (Packed53.rangeOne case5NBound_1260_ok)
            (Packed53.rangeSplit 1262
              (Packed53.rangeOne case5NBound_1261_ok)
              (Packed53.rangeOne case5NBound_1262_ok)))))))

theorem case5MRow_bind_c27 (i : ℕ) (h1 : 1221 ≤ i) (h2 : i < 1263) :
    case5MRows_27.getD (i - 1221) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1242
    (Packed53.rangeSplit 1231
      (Packed53.rangeSplit 1226
        (Packed53.rangeSplit 1223
          (Packed53.rangeSplit 1222
            (Packed53.rangeOne case5MRow_1221_bind)
            (Packed53.rangeOne case5MRow_1222_bind))
          (Packed53.rangeSplit 1224
            (Packed53.rangeOne case5MRow_1223_bind)
            (Packed53.rangeSplit 1225
              (Packed53.rangeOne case5MRow_1224_bind)
              (Packed53.rangeOne case5MRow_1225_bind))))
        (Packed53.rangeSplit 1228
          (Packed53.rangeSplit 1227
            (Packed53.rangeOne case5MRow_1226_bind)
            (Packed53.rangeOne case5MRow_1227_bind))
          (Packed53.rangeSplit 1229
            (Packed53.rangeOne case5MRow_1228_bind)
            (Packed53.rangeSplit 1230
              (Packed53.rangeOne case5MRow_1229_bind)
              (Packed53.rangeOne case5MRow_1230_bind)))))
      (Packed53.rangeSplit 1236
        (Packed53.rangeSplit 1233
          (Packed53.rangeSplit 1232
            (Packed53.rangeOne case5MRow_1231_bind)
            (Packed53.rangeOne case5MRow_1232_bind))
          (Packed53.rangeSplit 1234
            (Packed53.rangeOne case5MRow_1233_bind)
            (Packed53.rangeSplit 1235
              (Packed53.rangeOne case5MRow_1234_bind)
              (Packed53.rangeOne case5MRow_1235_bind))))
        (Packed53.rangeSplit 1239
          (Packed53.rangeSplit 1237
            (Packed53.rangeOne case5MRow_1236_bind)
            (Packed53.rangeSplit 1238
              (Packed53.rangeOne case5MRow_1237_bind)
              (Packed53.rangeOne case5MRow_1238_bind)))
          (Packed53.rangeSplit 1240
            (Packed53.rangeOne case5MRow_1239_bind)
            (Packed53.rangeSplit 1241
              (Packed53.rangeOne case5MRow_1240_bind)
              (Packed53.rangeOne case5MRow_1241_bind))))))
    (Packed53.rangeSplit 1252
      (Packed53.rangeSplit 1247
        (Packed53.rangeSplit 1244
          (Packed53.rangeSplit 1243
            (Packed53.rangeOne case5MRow_1242_bind)
            (Packed53.rangeOne case5MRow_1243_bind))
          (Packed53.rangeSplit 1245
            (Packed53.rangeOne case5MRow_1244_bind)
            (Packed53.rangeSplit 1246
              (Packed53.rangeOne case5MRow_1245_bind)
              (Packed53.rangeOne case5MRow_1246_bind))))
        (Packed53.rangeSplit 1249
          (Packed53.rangeSplit 1248
            (Packed53.rangeOne case5MRow_1247_bind)
            (Packed53.rangeOne case5MRow_1248_bind))
          (Packed53.rangeSplit 1250
            (Packed53.rangeOne case5MRow_1249_bind)
            (Packed53.rangeSplit 1251
              (Packed53.rangeOne case5MRow_1250_bind)
              (Packed53.rangeOne case5MRow_1251_bind)))))
      (Packed53.rangeSplit 1257
        (Packed53.rangeSplit 1254
          (Packed53.rangeSplit 1253
            (Packed53.rangeOne case5MRow_1252_bind)
            (Packed53.rangeOne case5MRow_1253_bind))
          (Packed53.rangeSplit 1255
            (Packed53.rangeOne case5MRow_1254_bind)
            (Packed53.rangeSplit 1256
              (Packed53.rangeOne case5MRow_1255_bind)
              (Packed53.rangeOne case5MRow_1256_bind))))
        (Packed53.rangeSplit 1260
          (Packed53.rangeSplit 1258
            (Packed53.rangeOne case5MRow_1257_bind)
            (Packed53.rangeSplit 1259
              (Packed53.rangeOne case5MRow_1258_bind)
              (Packed53.rangeOne case5MRow_1259_bind)))
          (Packed53.rangeSplit 1261
            (Packed53.rangeOne case5MRow_1260_bind)
            (Packed53.rangeSplit 1262
              (Packed53.rangeOne case5MRow_1261_bind)
              (Packed53.rangeOne case5MRow_1262_bind)))))))

theorem case5Row_ok_c27 (i : ℕ) (h1 : 1221 ≤ i) (h2 : i < 1263) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_27.getD (i - 1221) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1242
    (Packed53.rangeSplit 1231
      (Packed53.rangeSplit 1226
        (Packed53.rangeSplit 1223
          (Packed53.rangeSplit 1222
            (Packed53.rangeOne case5Row_1221_ok)
            (Packed53.rangeOne case5Row_1222_ok))
          (Packed53.rangeSplit 1224
            (Packed53.rangeOne case5Row_1223_ok)
            (Packed53.rangeSplit 1225
              (Packed53.rangeOne case5Row_1224_ok)
              (Packed53.rangeOne case5Row_1225_ok))))
        (Packed53.rangeSplit 1228
          (Packed53.rangeSplit 1227
            (Packed53.rangeOne case5Row_1226_ok)
            (Packed53.rangeOne case5Row_1227_ok))
          (Packed53.rangeSplit 1229
            (Packed53.rangeOne case5Row_1228_ok)
            (Packed53.rangeSplit 1230
              (Packed53.rangeOne case5Row_1229_ok)
              (Packed53.rangeOne case5Row_1230_ok)))))
      (Packed53.rangeSplit 1236
        (Packed53.rangeSplit 1233
          (Packed53.rangeSplit 1232
            (Packed53.rangeOne case5Row_1231_ok)
            (Packed53.rangeOne case5Row_1232_ok))
          (Packed53.rangeSplit 1234
            (Packed53.rangeOne case5Row_1233_ok)
            (Packed53.rangeSplit 1235
              (Packed53.rangeOne case5Row_1234_ok)
              (Packed53.rangeOne case5Row_1235_ok))))
        (Packed53.rangeSplit 1239
          (Packed53.rangeSplit 1237
            (Packed53.rangeOne case5Row_1236_ok)
            (Packed53.rangeSplit 1238
              (Packed53.rangeOne case5Row_1237_ok)
              (Packed53.rangeOne case5Row_1238_ok)))
          (Packed53.rangeSplit 1240
            (Packed53.rangeOne case5Row_1239_ok)
            (Packed53.rangeSplit 1241
              (Packed53.rangeOne case5Row_1240_ok)
              (Packed53.rangeOne case5Row_1241_ok))))))
    (Packed53.rangeSplit 1252
      (Packed53.rangeSplit 1247
        (Packed53.rangeSplit 1244
          (Packed53.rangeSplit 1243
            (Packed53.rangeOne case5Row_1242_ok)
            (Packed53.rangeOne case5Row_1243_ok))
          (Packed53.rangeSplit 1245
            (Packed53.rangeOne case5Row_1244_ok)
            (Packed53.rangeSplit 1246
              (Packed53.rangeOne case5Row_1245_ok)
              (Packed53.rangeOne case5Row_1246_ok))))
        (Packed53.rangeSplit 1249
          (Packed53.rangeSplit 1248
            (Packed53.rangeOne case5Row_1247_ok)
            (Packed53.rangeOne case5Row_1248_ok))
          (Packed53.rangeSplit 1250
            (Packed53.rangeOne case5Row_1249_ok)
            (Packed53.rangeSplit 1251
              (Packed53.rangeOne case5Row_1250_ok)
              (Packed53.rangeOne case5Row_1251_ok)))))
      (Packed53.rangeSplit 1257
        (Packed53.rangeSplit 1254
          (Packed53.rangeSplit 1253
            (Packed53.rangeOne case5Row_1252_ok)
            (Packed53.rangeOne case5Row_1253_ok))
          (Packed53.rangeSplit 1255
            (Packed53.rangeOne case5Row_1254_ok)
            (Packed53.rangeSplit 1256
              (Packed53.rangeOne case5Row_1255_ok)
              (Packed53.rangeOne case5Row_1256_ok))))
        (Packed53.rangeSplit 1260
          (Packed53.rangeSplit 1258
            (Packed53.rangeOne case5Row_1257_ok)
            (Packed53.rangeSplit 1259
              (Packed53.rangeOne case5Row_1258_ok)
              (Packed53.rangeOne case5Row_1259_ok)))
          (Packed53.rangeSplit 1261
            (Packed53.rangeOne case5Row_1260_ok)
            (Packed53.rangeSplit 1262
              (Packed53.rangeOne case5Row_1261_ok)
              (Packed53.rangeOne case5Row_1262_ok)))))))

end Conjectures.Erdos.P931
