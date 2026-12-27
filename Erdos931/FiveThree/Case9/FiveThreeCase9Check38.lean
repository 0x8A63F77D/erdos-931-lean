module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1278 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1278_bind : case9MRow_1278 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1278_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1278 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1278_ok : checkLimbsB 32 4294967296 1009 1919 1278 0 (spComb 0 case9MRow_1278 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1279 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1279_bind : case9MRow_1279 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1279_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1279 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1279_ok : checkLimbsB 32 4294967296 1009 1919 1279 0 (spComb 0 case9MRow_1279 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1280 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1280_bind : case9MRow_1280 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1280_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1280 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1280_ok : checkLimbsB 32 4294967296 1009 1919 1280 0 (spComb 0 case9MRow_1280 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1281 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1281_bind : case9MRow_1281 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1281_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1281 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1281_ok : checkLimbsB 32 4294967296 1009 1919 1281 0 (spComb 0 case9MRow_1281 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1282 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1282_bind : case9MRow_1282 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1282_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1282 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1282_ok : checkLimbsB 32 4294967296 1009 1919 1282 0 (spComb 0 case9MRow_1282 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1283 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1283_bind : case9MRow_1283 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1283_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1283 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1283_ok : checkLimbsB 32 4294967296 1009 1919 1283 0 (spComb 0 case9MRow_1283 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1284 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1284_bind : case9MRow_1284 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1284_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1284 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1284_ok : checkLimbsB 32 4294967296 1009 1919 1284 0 (spComb 0 case9MRow_1284 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1285 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1285_bind : case9MRow_1285 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1285_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1285 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1285_ok : checkLimbsB 32 4294967296 1009 1919 1285 0 (spComb 0 case9MRow_1285 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1286 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1286_bind : case9MRow_1286 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1286_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1286 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1286_ok : checkLimbsB 32 4294967296 1009 1919 1286 0 (spComb 0 case9MRow_1286 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1287 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1287_bind : case9MRow_1287 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1287_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1287 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1287_ok : checkLimbsB 32 4294967296 1009 1919 1287 0 (spComb 0 case9MRow_1287 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1288 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1288_bind : case9MRow_1288 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1288_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1288 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1288_ok : checkLimbsB 32 4294967296 1009 1919 1288 0 (spComb 0 case9MRow_1288 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1289 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1289_bind : case9MRow_1289 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1289_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1289 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1289_ok : checkLimbsB 32 4294967296 1009 1919 1289 0 (spComb 0 case9MRow_1289 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1290 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1290_bind : case9MRow_1290 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1290_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1290 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1290_ok : checkLimbsB 32 4294967296 1009 1919 1290 0 (spComb 0 case9MRow_1290 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1291 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1291_bind : case9MRow_1291 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1291_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1291 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1291_ok : checkLimbsB 32 4294967296 1009 1919 1291 0 (spComb 0 case9MRow_1291 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1292 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1292_bind : case9MRow_1292 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1292_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1292 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1292_ok : checkLimbsB 32 4294967296 1009 1919 1292 0 (spComb 0 case9MRow_1292 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1293 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1293_bind : case9MRow_1293 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1293_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1293 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1293_ok : checkLimbsB 32 4294967296 1009 1919 1293 0 (spComb 0 case9MRow_1293 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1294 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1294_bind : case9MRow_1294 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1294_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1294 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1294_ok : checkLimbsB 32 4294967296 1009 1919 1294 0 (spComb 0 case9MRow_1294 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1295 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1295_bind : case9MRow_1295 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1295_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1295 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1295_ok : checkLimbsB 32 4294967296 1009 1919 1295 0 (spComb 0 case9MRow_1295 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1296 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1296_bind : case9MRow_1296 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1296_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1296 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1296_ok : checkLimbsB 32 4294967296 1009 1919 1296 0 (spComb 0 case9MRow_1296 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1297 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1297_bind : case9MRow_1297 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1297_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1297 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1297_ok : checkLimbsB 32 4294967296 1009 1919 1297 0 (spComb 0 case9MRow_1297 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1298 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1298_bind : case9MRow_1298 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1298_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1298 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1298_ok : checkLimbsB 32 4294967296 1009 1919 1298 0 (spComb 0 case9MRow_1298 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1299 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1299_bind : case9MRow_1299 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1299_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1299 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1299_ok : checkLimbsB 32 4294967296 1009 1919 1299 0 (spComb 0 case9MRow_1299 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1300 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1300_bind : case9MRow_1300 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1300_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1300 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1300_ok : checkLimbsB 32 4294967296 1009 1919 1300 0 (spComb 0 case9MRow_1300 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1301 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1301_bind : case9MRow_1301 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1301_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1301 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1301_ok : checkLimbsB 32 4294967296 1009 1919 1301 0 (spComb 0 case9MRow_1301 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1302 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1302_bind : case9MRow_1302 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1302_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1302 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1302_ok : checkLimbsB 32 4294967296 1009 1919 1302 0 (spComb 0 case9MRow_1302 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1303 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1303_bind : case9MRow_1303 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1303_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1303 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1303_ok : checkLimbsB 32 4294967296 1009 1919 1303 0 (spComb 0 case9MRow_1303 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1304 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1304_bind : case9MRow_1304 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1304_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1304 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1304_ok : checkLimbsB 32 4294967296 1009 1919 1304 0 (spComb 0 case9MRow_1304 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1305 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1305_bind : case9MRow_1305 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1305_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1305 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1305_ok : checkLimbsB 32 4294967296 1009 1919 1305 0 (spComb 0 case9MRow_1305 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1306 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1306_bind : case9MRow_1306 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1306_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1306 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1306_ok : checkLimbsB 32 4294967296 1009 1919 1306 0 (spComb 0 case9MRow_1306 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1307 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1307_bind : case9MRow_1307 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1307_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1307 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1307_ok : checkLimbsB 32 4294967296 1009 1919 1307 0 (spComb 0 case9MRow_1307 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1308 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1308_bind : case9MRow_1308 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1308_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1308 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1308_ok : checkLimbsB 32 4294967296 1009 1919 1308 0 (spComb 0 case9MRow_1308 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1309 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1309_bind : case9MRow_1309 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1309_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1309 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1309_ok : checkLimbsB 32 4294967296 1009 1919 1309 0 (spComb 0 case9MRow_1309 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1310 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1310_bind : case9MRow_1310 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1310_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1310 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1310_ok : checkLimbsB 32 4294967296 1009 1919 1310 0 (spComb 0 case9MRow_1310 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1311 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1311_bind : case9MRow_1311 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1311_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1311 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1311_ok : checkLimbsB 32 4294967296 1009 1919 1311 0 (spComb 0 case9MRow_1311 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1312 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1312_bind : case9MRow_1312 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1312_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1312 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1312_ok : checkLimbsB 32 4294967296 1009 1919 1312 0 (spComb 0 case9MRow_1312 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1313 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1313_bind : case9MRow_1313 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1313_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1313 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1313_ok : checkLimbsB 32 4294967296 1009 1919 1313 0 (spComb 0 case9MRow_1313 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1314 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1314_bind : case9MRow_1314 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1314_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1314 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1314_ok : checkLimbsB 32 4294967296 1009 1919 1314 0 (spComb 0 case9MRow_1314 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1315 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1315_bind : case9MRow_1315 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1315_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1315 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1315_ok : checkLimbsB 32 4294967296 1009 1919 1315 0 (spComb 0 case9MRow_1315 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1316 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1316_bind : case9MRow_1316 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1316_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1316 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1316_ok : checkLimbsB 32 4294967296 1009 1919 1316 0 (spComb 0 case9MRow_1316 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1317 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1317_bind : case9MRow_1317 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1317_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1317 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1317_ok : checkLimbsB 32 4294967296 1009 1919 1317 0 (spComb 0 case9MRow_1317 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1318 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1318_bind : case9MRow_1318 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1318_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1318 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1318_ok : checkLimbsB 32 4294967296 1009 1919 1318 0 (spComb 0 case9MRow_1318 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1319 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1319_bind : case9MRow_1319 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1319_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1319 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1319_ok : checkLimbsB 32 4294967296 1009 1919 1319 0 (spComb 0 case9MRow_1319 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1320 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1320_bind : case9MRow_1320 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1320_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1320 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1320_ok : checkLimbsB 32 4294967296 1009 1919 1320 0 (spComb 0 case9MRow_1320 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1321 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1321_bind : case9MRow_1321 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1321_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1321 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1321_ok : checkLimbsB 32 4294967296 1009 1919 1321 0 (spComb 0 case9MRow_1321 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1322 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1322_bind : case9MRow_1322 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1322_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1322 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1322_ok : checkLimbsB 32 4294967296 1009 1919 1322 0 (spComb 0 case9MRow_1322 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
