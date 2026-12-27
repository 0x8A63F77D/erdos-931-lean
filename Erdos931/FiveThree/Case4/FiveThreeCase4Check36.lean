module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_1272 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1272_bind : case4MRow_1272 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1272_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1272 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1272_ok : checkLimbsB 32 4294967296 1009 1664 1272 0 (spComb 0 case4MRow_1272 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1273 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1273_bind : case4MRow_1273 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1273_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1273 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1273_ok : checkLimbsB 32 4294967296 1009 1664 1273 0 (spComb 0 case4MRow_1273 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1274 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1274_bind : case4MRow_1274 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1274_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1274 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1274_ok : checkLimbsB 32 4294967296 1009 1664 1274 0 (spComb 0 case4MRow_1274 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1275 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1275_bind : case4MRow_1275 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1275_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1275 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1275_ok : checkLimbsB 32 4294967296 1009 1664 1275 0 (spComb 0 case4MRow_1275 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1276 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1276_bind : case4MRow_1276 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1276_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1276 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1276_ok : checkLimbsB 32 4294967296 1009 1664 1276 0 (spComb 0 case4MRow_1276 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1277 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1277_bind : case4MRow_1277 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1277_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1277 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1277_ok : checkLimbsB 32 4294967296 1009 1664 1277 0 (spComb 0 case4MRow_1277 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1278 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1278_bind : case4MRow_1278 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1278_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1278 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1278_ok : checkLimbsB 32 4294967296 1009 1664 1278 0 (spComb 0 case4MRow_1278 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1279 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1279_bind : case4MRow_1279 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1279_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1279 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1279_ok : checkLimbsB 32 4294967296 1009 1664 1279 0 (spComb 0 case4MRow_1279 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1280 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1280_bind : case4MRow_1280 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1280_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1280 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1280_ok : checkLimbsB 32 4294967296 1009 1664 1280 0 (spComb 0 case4MRow_1280 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1281 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1281_bind : case4MRow_1281 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1281_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1281 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1281_ok : checkLimbsB 32 4294967296 1009 1664 1281 0 (spComb 0 case4MRow_1281 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1282 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1282_bind : case4MRow_1282 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1282_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1282 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1282_ok : checkLimbsB 32 4294967296 1009 1664 1282 0 (spComb 0 case4MRow_1282 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1283 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1283_bind : case4MRow_1283 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1283_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1283 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1283_ok : checkLimbsB 32 4294967296 1009 1664 1283 0 (spComb 0 case4MRow_1283 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1284 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1284_bind : case4MRow_1284 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1284_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1284 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1284_ok : checkLimbsB 32 4294967296 1009 1664 1284 0 (spComb 0 case4MRow_1284 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1285 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1285_bind : case4MRow_1285 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1285_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1285 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1285_ok : checkLimbsB 32 4294967296 1009 1664 1285 0 (spComb 0 case4MRow_1285 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1286 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1286_bind : case4MRow_1286 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1286_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1286 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1286_ok : checkLimbsB 32 4294967296 1009 1664 1286 0 (spComb 0 case4MRow_1286 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1287 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1287_bind : case4MRow_1287 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1287_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1287 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1287_ok : checkLimbsB 32 4294967296 1009 1664 1287 0 (spComb 0 case4MRow_1287 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1288 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1288_bind : case4MRow_1288 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1288_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1288 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1288_ok : checkLimbsB 32 4294967296 1009 1664 1288 0 (spComb 0 case4MRow_1288 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1289 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1289_bind : case4MRow_1289 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1289_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1289 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1289_ok : checkLimbsB 32 4294967296 1009 1664 1289 0 (spComb 0 case4MRow_1289 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1290 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1290_bind : case4MRow_1290 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1290_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1290 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1290_ok : checkLimbsB 32 4294967296 1009 1664 1290 0 (spComb 0 case4MRow_1290 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1291 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1291_bind : case4MRow_1291 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1291_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1291 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1291_ok : checkLimbsB 32 4294967296 1009 1664 1291 0 (spComb 0 case4MRow_1291 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1292 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1292_bind : case4MRow_1292 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1292_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1292 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1292_ok : checkLimbsB 32 4294967296 1009 1664 1292 0 (spComb 0 case4MRow_1292 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1293 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1293_bind : case4MRow_1293 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1293_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1293 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1293_ok : checkLimbsB 32 4294967296 1009 1664 1293 0 (spComb 0 case4MRow_1293 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1294 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1294_bind : case4MRow_1294 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1294_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1294 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1294_ok : checkLimbsB 32 4294967296 1009 1664 1294 0 (spComb 0 case4MRow_1294 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1295 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1295_bind : case4MRow_1295 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1295_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1295 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1295_ok : checkLimbsB 32 4294967296 1009 1664 1295 0 (spComb 0 case4MRow_1295 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1296 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1296_bind : case4MRow_1296 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1296_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1296 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1296_ok : checkLimbsB 32 4294967296 1009 1664 1296 0 (spComb 0 case4MRow_1296 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1297 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1297_bind : case4MRow_1297 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1297_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1297 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1297_ok : checkLimbsB 32 4294967296 1009 1664 1297 0 (spComb 0 case4MRow_1297 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1298 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1298_bind : case4MRow_1298 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1298_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1298 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1298_ok : checkLimbsB 32 4294967296 1009 1664 1298 0 (spComb 0 case4MRow_1298 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1299 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1299_bind : case4MRow_1299 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1299_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1299 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1299_ok : checkLimbsB 32 4294967296 1009 1664 1299 0 (spComb 0 case4MRow_1299 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1300 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1300_bind : case4MRow_1300 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1300_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1300 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1300_ok : checkLimbsB 32 4294967296 1009 1664 1300 0 (spComb 0 case4MRow_1300 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1301 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1301_bind : case4MRow_1301 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1301_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1301 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1301_ok : checkLimbsB 32 4294967296 1009 1664 1301 0 (spComb 0 case4MRow_1301 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1302 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1302_bind : case4MRow_1302 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1302_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1302 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1302_ok : checkLimbsB 32 4294967296 1009 1664 1302 0 (spComb 0 case4MRow_1302 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1303 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1303_bind : case4MRow_1303 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1303_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1303 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1303_ok : checkLimbsB 32 4294967296 1009 1664 1303 0 (spComb 0 case4MRow_1303 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1304 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1304_bind : case4MRow_1304 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1304_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1304 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1304_ok : checkLimbsB 32 4294967296 1009 1664 1304 0 (spComb 0 case4MRow_1304 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1305 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1305_bind : case4MRow_1305 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1305_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1305 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1305_ok : checkLimbsB 32 4294967296 1009 1664 1305 0 (spComb 0 case4MRow_1305 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1306 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1306_bind : case4MRow_1306 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1306_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1306 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1306_ok : checkLimbsB 32 4294967296 1009 1664 1306 0 (spComb 0 case4MRow_1306 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1307 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1307_bind : case4MRow_1307 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1307_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1307 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1307_ok : checkLimbsB 32 4294967296 1009 1664 1307 0 (spComb 0 case4MRow_1307 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1308 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1308_bind : case4MRow_1308 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1308_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1308 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1308_ok : checkLimbsB 32 4294967296 1009 1664 1308 0 (spComb 0 case4MRow_1308 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1309 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1309_bind : case4MRow_1309 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1309_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1309 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1309_ok : checkLimbsB 32 4294967296 1009 1664 1309 0 (spComb 0 case4MRow_1309 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1310 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1310_bind : case4MRow_1310 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1310_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1310 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1310_ok : checkLimbsB 32 4294967296 1009 1664 1310 0 (spComb 0 case4MRow_1310 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1311 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1311_bind : case4MRow_1311 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1311_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1311 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1311_ok : checkLimbsB 32 4294967296 1009 1664 1311 0 (spComb 0 case4MRow_1311 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1312 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1312_bind : case4MRow_1312 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1312_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1312 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1312_ok : checkLimbsB 32 4294967296 1009 1664 1312 0 (spComb 0 case4MRow_1312 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1313 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1313_bind : case4MRow_1313 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1313_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1313 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1313_ok : checkLimbsB 32 4294967296 1009 1664 1313 0 (spComb 0 case4MRow_1313 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1314 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1314_bind : case4MRow_1314 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1314_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1314 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1314_ok : checkLimbsB 32 4294967296 1009 1664 1314 0 (spComb 0 case4MRow_1314 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1315 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1315_bind : case4MRow_1315 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1315_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1315 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1315_ok : checkLimbsB 32 4294967296 1009 1664 1315 0 (spComb 0 case4MRow_1315 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1316 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1316_bind : case4MRow_1316 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1316_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1316 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1316_ok : checkLimbsB 32 4294967296 1009 1664 1316 0 (spComb 0 case4MRow_1316 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_36 : List (List ℕ) := [
  case4MRow_1272, case4MRow_1273, case4MRow_1274, case4MRow_1275, case4MRow_1276, case4MRow_1277, case4MRow_1278, case4MRow_1279,
  case4MRow_1280, case4MRow_1281, case4MRow_1282, case4MRow_1283, case4MRow_1284, case4MRow_1285, case4MRow_1286, case4MRow_1287,
  case4MRow_1288, case4MRow_1289, case4MRow_1290, case4MRow_1291, case4MRow_1292, case4MRow_1293, case4MRow_1294, case4MRow_1295,
  case4MRow_1296, case4MRow_1297, case4MRow_1298, case4MRow_1299, case4MRow_1300, case4MRow_1301, case4MRow_1302, case4MRow_1303,
  case4MRow_1304, case4MRow_1305, case4MRow_1306, case4MRow_1307, case4MRow_1308, case4MRow_1309, case4MRow_1310, case4MRow_1311,
  case4MRow_1312, case4MRow_1313, case4MRow_1314, case4MRow_1315, case4MRow_1316
]
theorem case4MRows_36_len : case4MRows_36.length = 45 := by simp only [case4MRows_36, List.length_cons, List.length_nil]

theorem case4NBound_c36 (i : ℕ) (h1 : 1272 ≤ i) (h2 : i < 1317) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1294
    (Packed53.rangeSplit 1283
      (Packed53.rangeSplit 1277
        (Packed53.rangeSplit 1274
          (Packed53.rangeSplit 1273
            (Packed53.rangeOne case4NBound_1272_ok)
            (Packed53.rangeOne case4NBound_1273_ok))
          (Packed53.rangeSplit 1275
            (Packed53.rangeOne case4NBound_1274_ok)
            (Packed53.rangeSplit 1276
              (Packed53.rangeOne case4NBound_1275_ok)
              (Packed53.rangeOne case4NBound_1276_ok))))
        (Packed53.rangeSplit 1280
          (Packed53.rangeSplit 1278
            (Packed53.rangeOne case4NBound_1277_ok)
            (Packed53.rangeSplit 1279
              (Packed53.rangeOne case4NBound_1278_ok)
              (Packed53.rangeOne case4NBound_1279_ok)))
          (Packed53.rangeSplit 1281
            (Packed53.rangeOne case4NBound_1280_ok)
            (Packed53.rangeSplit 1282
              (Packed53.rangeOne case4NBound_1281_ok)
              (Packed53.rangeOne case4NBound_1282_ok)))))
      (Packed53.rangeSplit 1288
        (Packed53.rangeSplit 1285
          (Packed53.rangeSplit 1284
            (Packed53.rangeOne case4NBound_1283_ok)
            (Packed53.rangeOne case4NBound_1284_ok))
          (Packed53.rangeSplit 1286
            (Packed53.rangeOne case4NBound_1285_ok)
            (Packed53.rangeSplit 1287
              (Packed53.rangeOne case4NBound_1286_ok)
              (Packed53.rangeOne case4NBound_1287_ok))))
        (Packed53.rangeSplit 1291
          (Packed53.rangeSplit 1289
            (Packed53.rangeOne case4NBound_1288_ok)
            (Packed53.rangeSplit 1290
              (Packed53.rangeOne case4NBound_1289_ok)
              (Packed53.rangeOne case4NBound_1290_ok)))
          (Packed53.rangeSplit 1292
            (Packed53.rangeOne case4NBound_1291_ok)
            (Packed53.rangeSplit 1293
              (Packed53.rangeOne case4NBound_1292_ok)
              (Packed53.rangeOne case4NBound_1293_ok))))))
    (Packed53.rangeSplit 1305
      (Packed53.rangeSplit 1299
        (Packed53.rangeSplit 1296
          (Packed53.rangeSplit 1295
            (Packed53.rangeOne case4NBound_1294_ok)
            (Packed53.rangeOne case4NBound_1295_ok))
          (Packed53.rangeSplit 1297
            (Packed53.rangeOne case4NBound_1296_ok)
            (Packed53.rangeSplit 1298
              (Packed53.rangeOne case4NBound_1297_ok)
              (Packed53.rangeOne case4NBound_1298_ok))))
        (Packed53.rangeSplit 1302
          (Packed53.rangeSplit 1300
            (Packed53.rangeOne case4NBound_1299_ok)
            (Packed53.rangeSplit 1301
              (Packed53.rangeOne case4NBound_1300_ok)
              (Packed53.rangeOne case4NBound_1301_ok)))
          (Packed53.rangeSplit 1303
            (Packed53.rangeOne case4NBound_1302_ok)
            (Packed53.rangeSplit 1304
              (Packed53.rangeOne case4NBound_1303_ok)
              (Packed53.rangeOne case4NBound_1304_ok)))))
      (Packed53.rangeSplit 1311
        (Packed53.rangeSplit 1308
          (Packed53.rangeSplit 1306
            (Packed53.rangeOne case4NBound_1305_ok)
            (Packed53.rangeSplit 1307
              (Packed53.rangeOne case4NBound_1306_ok)
              (Packed53.rangeOne case4NBound_1307_ok)))
          (Packed53.rangeSplit 1309
            (Packed53.rangeOne case4NBound_1308_ok)
            (Packed53.rangeSplit 1310
              (Packed53.rangeOne case4NBound_1309_ok)
              (Packed53.rangeOne case4NBound_1310_ok))))
        (Packed53.rangeSplit 1314
          (Packed53.rangeSplit 1312
            (Packed53.rangeOne case4NBound_1311_ok)
            (Packed53.rangeSplit 1313
              (Packed53.rangeOne case4NBound_1312_ok)
              (Packed53.rangeOne case4NBound_1313_ok)))
          (Packed53.rangeSplit 1315
            (Packed53.rangeOne case4NBound_1314_ok)
            (Packed53.rangeSplit 1316
              (Packed53.rangeOne case4NBound_1315_ok)
              (Packed53.rangeOne case4NBound_1316_ok)))))))

theorem case4MRow_bind_c36 (i : ℕ) (h1 : 1272 ≤ i) (h2 : i < 1317) :
    case4MRows_36.getD (i - 1272) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1294
    (Packed53.rangeSplit 1283
      (Packed53.rangeSplit 1277
        (Packed53.rangeSplit 1274
          (Packed53.rangeSplit 1273
            (Packed53.rangeOne case4MRow_1272_bind)
            (Packed53.rangeOne case4MRow_1273_bind))
          (Packed53.rangeSplit 1275
            (Packed53.rangeOne case4MRow_1274_bind)
            (Packed53.rangeSplit 1276
              (Packed53.rangeOne case4MRow_1275_bind)
              (Packed53.rangeOne case4MRow_1276_bind))))
        (Packed53.rangeSplit 1280
          (Packed53.rangeSplit 1278
            (Packed53.rangeOne case4MRow_1277_bind)
            (Packed53.rangeSplit 1279
              (Packed53.rangeOne case4MRow_1278_bind)
              (Packed53.rangeOne case4MRow_1279_bind)))
          (Packed53.rangeSplit 1281
            (Packed53.rangeOne case4MRow_1280_bind)
            (Packed53.rangeSplit 1282
              (Packed53.rangeOne case4MRow_1281_bind)
              (Packed53.rangeOne case4MRow_1282_bind)))))
      (Packed53.rangeSplit 1288
        (Packed53.rangeSplit 1285
          (Packed53.rangeSplit 1284
            (Packed53.rangeOne case4MRow_1283_bind)
            (Packed53.rangeOne case4MRow_1284_bind))
          (Packed53.rangeSplit 1286
            (Packed53.rangeOne case4MRow_1285_bind)
            (Packed53.rangeSplit 1287
              (Packed53.rangeOne case4MRow_1286_bind)
              (Packed53.rangeOne case4MRow_1287_bind))))
        (Packed53.rangeSplit 1291
          (Packed53.rangeSplit 1289
            (Packed53.rangeOne case4MRow_1288_bind)
            (Packed53.rangeSplit 1290
              (Packed53.rangeOne case4MRow_1289_bind)
              (Packed53.rangeOne case4MRow_1290_bind)))
          (Packed53.rangeSplit 1292
            (Packed53.rangeOne case4MRow_1291_bind)
            (Packed53.rangeSplit 1293
              (Packed53.rangeOne case4MRow_1292_bind)
              (Packed53.rangeOne case4MRow_1293_bind))))))
    (Packed53.rangeSplit 1305
      (Packed53.rangeSplit 1299
        (Packed53.rangeSplit 1296
          (Packed53.rangeSplit 1295
            (Packed53.rangeOne case4MRow_1294_bind)
            (Packed53.rangeOne case4MRow_1295_bind))
          (Packed53.rangeSplit 1297
            (Packed53.rangeOne case4MRow_1296_bind)
            (Packed53.rangeSplit 1298
              (Packed53.rangeOne case4MRow_1297_bind)
              (Packed53.rangeOne case4MRow_1298_bind))))
        (Packed53.rangeSplit 1302
          (Packed53.rangeSplit 1300
            (Packed53.rangeOne case4MRow_1299_bind)
            (Packed53.rangeSplit 1301
              (Packed53.rangeOne case4MRow_1300_bind)
              (Packed53.rangeOne case4MRow_1301_bind)))
          (Packed53.rangeSplit 1303
            (Packed53.rangeOne case4MRow_1302_bind)
            (Packed53.rangeSplit 1304
              (Packed53.rangeOne case4MRow_1303_bind)
              (Packed53.rangeOne case4MRow_1304_bind)))))
      (Packed53.rangeSplit 1311
        (Packed53.rangeSplit 1308
          (Packed53.rangeSplit 1306
            (Packed53.rangeOne case4MRow_1305_bind)
            (Packed53.rangeSplit 1307
              (Packed53.rangeOne case4MRow_1306_bind)
              (Packed53.rangeOne case4MRow_1307_bind)))
          (Packed53.rangeSplit 1309
            (Packed53.rangeOne case4MRow_1308_bind)
            (Packed53.rangeSplit 1310
              (Packed53.rangeOne case4MRow_1309_bind)
              (Packed53.rangeOne case4MRow_1310_bind))))
        (Packed53.rangeSplit 1314
          (Packed53.rangeSplit 1312
            (Packed53.rangeOne case4MRow_1311_bind)
            (Packed53.rangeSplit 1313
              (Packed53.rangeOne case4MRow_1312_bind)
              (Packed53.rangeOne case4MRow_1313_bind)))
          (Packed53.rangeSplit 1315
            (Packed53.rangeOne case4MRow_1314_bind)
            (Packed53.rangeSplit 1316
              (Packed53.rangeOne case4MRow_1315_bind)
              (Packed53.rangeOne case4MRow_1316_bind)))))))

theorem case4Row_ok_c36 (i : ℕ) (h1 : 1272 ≤ i) (h2 : i < 1317) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_36.getD (i - 1272) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1294
    (Packed53.rangeSplit 1283
      (Packed53.rangeSplit 1277
        (Packed53.rangeSplit 1274
          (Packed53.rangeSplit 1273
            (Packed53.rangeOne case4Row_1272_ok)
            (Packed53.rangeOne case4Row_1273_ok))
          (Packed53.rangeSplit 1275
            (Packed53.rangeOne case4Row_1274_ok)
            (Packed53.rangeSplit 1276
              (Packed53.rangeOne case4Row_1275_ok)
              (Packed53.rangeOne case4Row_1276_ok))))
        (Packed53.rangeSplit 1280
          (Packed53.rangeSplit 1278
            (Packed53.rangeOne case4Row_1277_ok)
            (Packed53.rangeSplit 1279
              (Packed53.rangeOne case4Row_1278_ok)
              (Packed53.rangeOne case4Row_1279_ok)))
          (Packed53.rangeSplit 1281
            (Packed53.rangeOne case4Row_1280_ok)
            (Packed53.rangeSplit 1282
              (Packed53.rangeOne case4Row_1281_ok)
              (Packed53.rangeOne case4Row_1282_ok)))))
      (Packed53.rangeSplit 1288
        (Packed53.rangeSplit 1285
          (Packed53.rangeSplit 1284
            (Packed53.rangeOne case4Row_1283_ok)
            (Packed53.rangeOne case4Row_1284_ok))
          (Packed53.rangeSplit 1286
            (Packed53.rangeOne case4Row_1285_ok)
            (Packed53.rangeSplit 1287
              (Packed53.rangeOne case4Row_1286_ok)
              (Packed53.rangeOne case4Row_1287_ok))))
        (Packed53.rangeSplit 1291
          (Packed53.rangeSplit 1289
            (Packed53.rangeOne case4Row_1288_ok)
            (Packed53.rangeSplit 1290
              (Packed53.rangeOne case4Row_1289_ok)
              (Packed53.rangeOne case4Row_1290_ok)))
          (Packed53.rangeSplit 1292
            (Packed53.rangeOne case4Row_1291_ok)
            (Packed53.rangeSplit 1293
              (Packed53.rangeOne case4Row_1292_ok)
              (Packed53.rangeOne case4Row_1293_ok))))))
    (Packed53.rangeSplit 1305
      (Packed53.rangeSplit 1299
        (Packed53.rangeSplit 1296
          (Packed53.rangeSplit 1295
            (Packed53.rangeOne case4Row_1294_ok)
            (Packed53.rangeOne case4Row_1295_ok))
          (Packed53.rangeSplit 1297
            (Packed53.rangeOne case4Row_1296_ok)
            (Packed53.rangeSplit 1298
              (Packed53.rangeOne case4Row_1297_ok)
              (Packed53.rangeOne case4Row_1298_ok))))
        (Packed53.rangeSplit 1302
          (Packed53.rangeSplit 1300
            (Packed53.rangeOne case4Row_1299_ok)
            (Packed53.rangeSplit 1301
              (Packed53.rangeOne case4Row_1300_ok)
              (Packed53.rangeOne case4Row_1301_ok)))
          (Packed53.rangeSplit 1303
            (Packed53.rangeOne case4Row_1302_ok)
            (Packed53.rangeSplit 1304
              (Packed53.rangeOne case4Row_1303_ok)
              (Packed53.rangeOne case4Row_1304_ok)))))
      (Packed53.rangeSplit 1311
        (Packed53.rangeSplit 1308
          (Packed53.rangeSplit 1306
            (Packed53.rangeOne case4Row_1305_ok)
            (Packed53.rangeSplit 1307
              (Packed53.rangeOne case4Row_1306_ok)
              (Packed53.rangeOne case4Row_1307_ok)))
          (Packed53.rangeSplit 1309
            (Packed53.rangeOne case4Row_1308_ok)
            (Packed53.rangeSplit 1310
              (Packed53.rangeOne case4Row_1309_ok)
              (Packed53.rangeOne case4Row_1310_ok))))
        (Packed53.rangeSplit 1314
          (Packed53.rangeSplit 1312
            (Packed53.rangeOne case4Row_1311_ok)
            (Packed53.rangeSplit 1313
              (Packed53.rangeOne case4Row_1312_ok)
              (Packed53.rangeOne case4Row_1313_ok)))
          (Packed53.rangeSplit 1315
            (Packed53.rangeOne case4Row_1314_ok)
            (Packed53.rangeSplit 1316
              (Packed53.rangeOne case4Row_1315_ok)
              (Packed53.rangeOne case4Row_1316_ok)))))))

end Conjectures.Erdos.P931
