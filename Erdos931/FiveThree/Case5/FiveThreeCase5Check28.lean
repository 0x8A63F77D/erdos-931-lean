module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_1263 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1263_bind : case5MRow_1263 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1263_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1263 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1263_ok : checkLimbsB 32 4294967296 1009 1397 1263 0 (spComb 0 case5MRow_1263 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1264 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1264_bind : case5MRow_1264 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1264_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1264 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1264_ok : checkLimbsB 32 4294967296 1009 1397 1264 0 (spComb 0 case5MRow_1264 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1265 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1265_bind : case5MRow_1265 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1265_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1265 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1265_ok : checkLimbsB 32 4294967296 1009 1397 1265 0 (spComb 0 case5MRow_1265 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1266 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1266_bind : case5MRow_1266 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1266_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1266 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1266_ok : checkLimbsB 32 4294967296 1009 1397 1266 0 (spComb 0 case5MRow_1266 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1267 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1267_bind : case5MRow_1267 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1267_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1267 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1267_ok : checkLimbsB 32 4294967296 1009 1397 1267 0 (spComb 0 case5MRow_1267 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1268 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1268_bind : case5MRow_1268 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1268_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1268 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1268_ok : checkLimbsB 32 4294967296 1009 1397 1268 0 (spComb 0 case5MRow_1268 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1269 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1269_bind : case5MRow_1269 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1269_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1269 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1269_ok : checkLimbsB 32 4294967296 1009 1397 1269 0 (spComb 0 case5MRow_1269 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1270 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1270_bind : case5MRow_1270 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1270_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1270 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1270_ok : checkLimbsB 32 4294967296 1009 1397 1270 0 (spComb 0 case5MRow_1270 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1271 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1271_bind : case5MRow_1271 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1271_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1271 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1271_ok : checkLimbsB 32 4294967296 1009 1397 1271 0 (spComb 0 case5MRow_1271 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1272 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1272_bind : case5MRow_1272 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1272_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1272 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1272_ok : checkLimbsB 32 4294967296 1009 1397 1272 0 (spComb 0 case5MRow_1272 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1273 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1273_bind : case5MRow_1273 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1273_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1273 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1273_ok : checkLimbsB 32 4294967296 1009 1397 1273 0 (spComb 0 case5MRow_1273 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1274 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1274_bind : case5MRow_1274 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1274_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1274 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1274_ok : checkLimbsB 32 4294967296 1009 1397 1274 0 (spComb 0 case5MRow_1274 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1275 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1275_bind : case5MRow_1275 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1275_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1275 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1275_ok : checkLimbsB 32 4294967296 1009 1397 1275 0 (spComb 0 case5MRow_1275 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1276 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1276_bind : case5MRow_1276 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1276_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1276 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1276_ok : checkLimbsB 32 4294967296 1009 1397 1276 0 (spComb 0 case5MRow_1276 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1277 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1277_bind : case5MRow_1277 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1277_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1277 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1277_ok : checkLimbsB 32 4294967296 1009 1397 1277 0 (spComb 0 case5MRow_1277 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1278 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1278_bind : case5MRow_1278 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1278_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1278 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1278_ok : checkLimbsB 32 4294967296 1009 1397 1278 0 (spComb 0 case5MRow_1278 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1279 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1279_bind : case5MRow_1279 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1279_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1279 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1279_ok : checkLimbsB 32 4294967296 1009 1397 1279 0 (spComb 0 case5MRow_1279 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1280 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1280_bind : case5MRow_1280 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1280_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1280 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1280_ok : checkLimbsB 32 4294967296 1009 1397 1280 0 (spComb 0 case5MRow_1280 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1281 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1281_bind : case5MRow_1281 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1281_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1281 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1281_ok : checkLimbsB 32 4294967296 1009 1397 1281 0 (spComb 0 case5MRow_1281 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1282 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1282_bind : case5MRow_1282 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1282_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1282 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1282_ok : checkLimbsB 32 4294967296 1009 1397 1282 0 (spComb 0 case5MRow_1282 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1283 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1283_bind : case5MRow_1283 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1283_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1283 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1283_ok : checkLimbsB 32 4294967296 1009 1397 1283 0 (spComb 0 case5MRow_1283 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1284 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1284_bind : case5MRow_1284 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1284_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1284 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1284_ok : checkLimbsB 32 4294967296 1009 1397 1284 0 (spComb 0 case5MRow_1284 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1285 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1285_bind : case5MRow_1285 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1285_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1285 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1285_ok : checkLimbsB 32 4294967296 1009 1397 1285 0 (spComb 0 case5MRow_1285 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1286 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1286_bind : case5MRow_1286 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1286_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1286 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1286_ok : checkLimbsB 32 4294967296 1009 1397 1286 0 (spComb 0 case5MRow_1286 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1287 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1287_bind : case5MRow_1287 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1287_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1287 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1287_ok : checkLimbsB 32 4294967296 1009 1397 1287 0 (spComb 0 case5MRow_1287 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1288 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1288_bind : case5MRow_1288 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1288_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1288 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1288_ok : checkLimbsB 32 4294967296 1009 1397 1288 0 (spComb 0 case5MRow_1288 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1289 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1289_bind : case5MRow_1289 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1289_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1289 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1289_ok : checkLimbsB 32 4294967296 1009 1397 1289 0 (spComb 0 case5MRow_1289 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1290 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1290_bind : case5MRow_1290 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1290_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1290 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1290_ok : checkLimbsB 32 4294967296 1009 1397 1290 0 (spComb 0 case5MRow_1290 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1291 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1291_bind : case5MRow_1291 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1291_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1291 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1291_ok : checkLimbsB 32 4294967296 1009 1397 1291 0 (spComb 0 case5MRow_1291 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1292 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1292_bind : case5MRow_1292 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1292_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1292 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1292_ok : checkLimbsB 32 4294967296 1009 1397 1292 0 (spComb 0 case5MRow_1292 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1293 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1293_bind : case5MRow_1293 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1293_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1293 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1293_ok : checkLimbsB 32 4294967296 1009 1397 1293 0 (spComb 0 case5MRow_1293 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1294 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1294_bind : case5MRow_1294 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1294_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1294 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1294_ok : checkLimbsB 32 4294967296 1009 1397 1294 0 (spComb 0 case5MRow_1294 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1295 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1295_bind : case5MRow_1295 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1295_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1295 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1295_ok : checkLimbsB 32 4294967296 1009 1397 1295 0 (spComb 0 case5MRow_1295 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1296 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1296_bind : case5MRow_1296 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1296_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1296 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1296_ok : checkLimbsB 32 4294967296 1009 1397 1296 0 (spComb 0 case5MRow_1296 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1297 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1297_bind : case5MRow_1297 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1297_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1297 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1297_ok : checkLimbsB 32 4294967296 1009 1397 1297 0 (spComb 0 case5MRow_1297 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1298 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1298_bind : case5MRow_1298 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1298_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1298 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1298_ok : checkLimbsB 32 4294967296 1009 1397 1298 0 (spComb 0 case5MRow_1298 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1299 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1299_bind : case5MRow_1299 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1299_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1299 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1299_ok : checkLimbsB 32 4294967296 1009 1397 1299 0 (spComb 0 case5MRow_1299 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1300 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1300_bind : case5MRow_1300 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1300_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1300 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1300_ok : checkLimbsB 32 4294967296 1009 1397 1300 0 (spComb 0 case5MRow_1300 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1301 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1301_bind : case5MRow_1301 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1301_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1301 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1301_ok : checkLimbsB 32 4294967296 1009 1397 1301 0 (spComb 0 case5MRow_1301 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1302 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1302_bind : case5MRow_1302 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1302_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1302 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1302_ok : checkLimbsB 32 4294967296 1009 1397 1302 0 (spComb 0 case5MRow_1302 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1303 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1303_bind : case5MRow_1303 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1303_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1303 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1303_ok : checkLimbsB 32 4294967296 1009 1397 1303 0 (spComb 0 case5MRow_1303 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1304 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1304_bind : case5MRow_1304 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1304_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1304 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1304_ok : checkLimbsB 32 4294967296 1009 1397 1304 0 (spComb 0 case5MRow_1304 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1305 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1305_bind : case5MRow_1305 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1305_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1305 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1305_ok : checkLimbsB 32 4294967296 1009 1397 1305 0 (spComb 0 case5MRow_1305 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1306 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1306_bind : case5MRow_1306 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1306_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1306 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1306_ok : checkLimbsB 32 4294967296 1009 1397 1306 0 (spComb 0 case5MRow_1306 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1307 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1307_bind : case5MRow_1307 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1307_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1307 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1307_ok : checkLimbsB 32 4294967296 1009 1397 1307 0 (spComb 0 case5MRow_1307 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1308 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1308_bind : case5MRow_1308 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1308_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1308 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1308_ok : checkLimbsB 32 4294967296 1009 1397 1308 0 (spComb 0 case5MRow_1308 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_28 : List (List ℕ) := [
  case5MRow_1263, case5MRow_1264, case5MRow_1265, case5MRow_1266, case5MRow_1267, case5MRow_1268, case5MRow_1269, case5MRow_1270,
  case5MRow_1271, case5MRow_1272, case5MRow_1273, case5MRow_1274, case5MRow_1275, case5MRow_1276, case5MRow_1277, case5MRow_1278,
  case5MRow_1279, case5MRow_1280, case5MRow_1281, case5MRow_1282, case5MRow_1283, case5MRow_1284, case5MRow_1285, case5MRow_1286,
  case5MRow_1287, case5MRow_1288, case5MRow_1289, case5MRow_1290, case5MRow_1291, case5MRow_1292, case5MRow_1293, case5MRow_1294,
  case5MRow_1295, case5MRow_1296, case5MRow_1297, case5MRow_1298, case5MRow_1299, case5MRow_1300, case5MRow_1301, case5MRow_1302,
  case5MRow_1303, case5MRow_1304, case5MRow_1305, case5MRow_1306, case5MRow_1307, case5MRow_1308
]
theorem case5MRows_28_len : case5MRows_28.length = 46 := by simp only [case5MRows_28, List.length_cons, List.length_nil]

theorem case5NBound_c28 (i : ℕ) (h1 : 1263 ≤ i) (h2 : i < 1309) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1286
    (Packed53.rangeSplit 1274
      (Packed53.rangeSplit 1268
        (Packed53.rangeSplit 1265
          (Packed53.rangeSplit 1264
            (Packed53.rangeOne case5NBound_1263_ok)
            (Packed53.rangeOne case5NBound_1264_ok))
          (Packed53.rangeSplit 1266
            (Packed53.rangeOne case5NBound_1265_ok)
            (Packed53.rangeSplit 1267
              (Packed53.rangeOne case5NBound_1266_ok)
              (Packed53.rangeOne case5NBound_1267_ok))))
        (Packed53.rangeSplit 1271
          (Packed53.rangeSplit 1269
            (Packed53.rangeOne case5NBound_1268_ok)
            (Packed53.rangeSplit 1270
              (Packed53.rangeOne case5NBound_1269_ok)
              (Packed53.rangeOne case5NBound_1270_ok)))
          (Packed53.rangeSplit 1272
            (Packed53.rangeOne case5NBound_1271_ok)
            (Packed53.rangeSplit 1273
              (Packed53.rangeOne case5NBound_1272_ok)
              (Packed53.rangeOne case5NBound_1273_ok)))))
      (Packed53.rangeSplit 1280
        (Packed53.rangeSplit 1277
          (Packed53.rangeSplit 1275
            (Packed53.rangeOne case5NBound_1274_ok)
            (Packed53.rangeSplit 1276
              (Packed53.rangeOne case5NBound_1275_ok)
              (Packed53.rangeOne case5NBound_1276_ok)))
          (Packed53.rangeSplit 1278
            (Packed53.rangeOne case5NBound_1277_ok)
            (Packed53.rangeSplit 1279
              (Packed53.rangeOne case5NBound_1278_ok)
              (Packed53.rangeOne case5NBound_1279_ok))))
        (Packed53.rangeSplit 1283
          (Packed53.rangeSplit 1281
            (Packed53.rangeOne case5NBound_1280_ok)
            (Packed53.rangeSplit 1282
              (Packed53.rangeOne case5NBound_1281_ok)
              (Packed53.rangeOne case5NBound_1282_ok)))
          (Packed53.rangeSplit 1284
            (Packed53.rangeOne case5NBound_1283_ok)
            (Packed53.rangeSplit 1285
              (Packed53.rangeOne case5NBound_1284_ok)
              (Packed53.rangeOne case5NBound_1285_ok))))))
    (Packed53.rangeSplit 1297
      (Packed53.rangeSplit 1291
        (Packed53.rangeSplit 1288
          (Packed53.rangeSplit 1287
            (Packed53.rangeOne case5NBound_1286_ok)
            (Packed53.rangeOne case5NBound_1287_ok))
          (Packed53.rangeSplit 1289
            (Packed53.rangeOne case5NBound_1288_ok)
            (Packed53.rangeSplit 1290
              (Packed53.rangeOne case5NBound_1289_ok)
              (Packed53.rangeOne case5NBound_1290_ok))))
        (Packed53.rangeSplit 1294
          (Packed53.rangeSplit 1292
            (Packed53.rangeOne case5NBound_1291_ok)
            (Packed53.rangeSplit 1293
              (Packed53.rangeOne case5NBound_1292_ok)
              (Packed53.rangeOne case5NBound_1293_ok)))
          (Packed53.rangeSplit 1295
            (Packed53.rangeOne case5NBound_1294_ok)
            (Packed53.rangeSplit 1296
              (Packed53.rangeOne case5NBound_1295_ok)
              (Packed53.rangeOne case5NBound_1296_ok)))))
      (Packed53.rangeSplit 1303
        (Packed53.rangeSplit 1300
          (Packed53.rangeSplit 1298
            (Packed53.rangeOne case5NBound_1297_ok)
            (Packed53.rangeSplit 1299
              (Packed53.rangeOne case5NBound_1298_ok)
              (Packed53.rangeOne case5NBound_1299_ok)))
          (Packed53.rangeSplit 1301
            (Packed53.rangeOne case5NBound_1300_ok)
            (Packed53.rangeSplit 1302
              (Packed53.rangeOne case5NBound_1301_ok)
              (Packed53.rangeOne case5NBound_1302_ok))))
        (Packed53.rangeSplit 1306
          (Packed53.rangeSplit 1304
            (Packed53.rangeOne case5NBound_1303_ok)
            (Packed53.rangeSplit 1305
              (Packed53.rangeOne case5NBound_1304_ok)
              (Packed53.rangeOne case5NBound_1305_ok)))
          (Packed53.rangeSplit 1307
            (Packed53.rangeOne case5NBound_1306_ok)
            (Packed53.rangeSplit 1308
              (Packed53.rangeOne case5NBound_1307_ok)
              (Packed53.rangeOne case5NBound_1308_ok)))))))

theorem case5MRow_bind_c28 (i : ℕ) (h1 : 1263 ≤ i) (h2 : i < 1309) :
    case5MRows_28.getD (i - 1263) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1286
    (Packed53.rangeSplit 1274
      (Packed53.rangeSplit 1268
        (Packed53.rangeSplit 1265
          (Packed53.rangeSplit 1264
            (Packed53.rangeOne case5MRow_1263_bind)
            (Packed53.rangeOne case5MRow_1264_bind))
          (Packed53.rangeSplit 1266
            (Packed53.rangeOne case5MRow_1265_bind)
            (Packed53.rangeSplit 1267
              (Packed53.rangeOne case5MRow_1266_bind)
              (Packed53.rangeOne case5MRow_1267_bind))))
        (Packed53.rangeSplit 1271
          (Packed53.rangeSplit 1269
            (Packed53.rangeOne case5MRow_1268_bind)
            (Packed53.rangeSplit 1270
              (Packed53.rangeOne case5MRow_1269_bind)
              (Packed53.rangeOne case5MRow_1270_bind)))
          (Packed53.rangeSplit 1272
            (Packed53.rangeOne case5MRow_1271_bind)
            (Packed53.rangeSplit 1273
              (Packed53.rangeOne case5MRow_1272_bind)
              (Packed53.rangeOne case5MRow_1273_bind)))))
      (Packed53.rangeSplit 1280
        (Packed53.rangeSplit 1277
          (Packed53.rangeSplit 1275
            (Packed53.rangeOne case5MRow_1274_bind)
            (Packed53.rangeSplit 1276
              (Packed53.rangeOne case5MRow_1275_bind)
              (Packed53.rangeOne case5MRow_1276_bind)))
          (Packed53.rangeSplit 1278
            (Packed53.rangeOne case5MRow_1277_bind)
            (Packed53.rangeSplit 1279
              (Packed53.rangeOne case5MRow_1278_bind)
              (Packed53.rangeOne case5MRow_1279_bind))))
        (Packed53.rangeSplit 1283
          (Packed53.rangeSplit 1281
            (Packed53.rangeOne case5MRow_1280_bind)
            (Packed53.rangeSplit 1282
              (Packed53.rangeOne case5MRow_1281_bind)
              (Packed53.rangeOne case5MRow_1282_bind)))
          (Packed53.rangeSplit 1284
            (Packed53.rangeOne case5MRow_1283_bind)
            (Packed53.rangeSplit 1285
              (Packed53.rangeOne case5MRow_1284_bind)
              (Packed53.rangeOne case5MRow_1285_bind))))))
    (Packed53.rangeSplit 1297
      (Packed53.rangeSplit 1291
        (Packed53.rangeSplit 1288
          (Packed53.rangeSplit 1287
            (Packed53.rangeOne case5MRow_1286_bind)
            (Packed53.rangeOne case5MRow_1287_bind))
          (Packed53.rangeSplit 1289
            (Packed53.rangeOne case5MRow_1288_bind)
            (Packed53.rangeSplit 1290
              (Packed53.rangeOne case5MRow_1289_bind)
              (Packed53.rangeOne case5MRow_1290_bind))))
        (Packed53.rangeSplit 1294
          (Packed53.rangeSplit 1292
            (Packed53.rangeOne case5MRow_1291_bind)
            (Packed53.rangeSplit 1293
              (Packed53.rangeOne case5MRow_1292_bind)
              (Packed53.rangeOne case5MRow_1293_bind)))
          (Packed53.rangeSplit 1295
            (Packed53.rangeOne case5MRow_1294_bind)
            (Packed53.rangeSplit 1296
              (Packed53.rangeOne case5MRow_1295_bind)
              (Packed53.rangeOne case5MRow_1296_bind)))))
      (Packed53.rangeSplit 1303
        (Packed53.rangeSplit 1300
          (Packed53.rangeSplit 1298
            (Packed53.rangeOne case5MRow_1297_bind)
            (Packed53.rangeSplit 1299
              (Packed53.rangeOne case5MRow_1298_bind)
              (Packed53.rangeOne case5MRow_1299_bind)))
          (Packed53.rangeSplit 1301
            (Packed53.rangeOne case5MRow_1300_bind)
            (Packed53.rangeSplit 1302
              (Packed53.rangeOne case5MRow_1301_bind)
              (Packed53.rangeOne case5MRow_1302_bind))))
        (Packed53.rangeSplit 1306
          (Packed53.rangeSplit 1304
            (Packed53.rangeOne case5MRow_1303_bind)
            (Packed53.rangeSplit 1305
              (Packed53.rangeOne case5MRow_1304_bind)
              (Packed53.rangeOne case5MRow_1305_bind)))
          (Packed53.rangeSplit 1307
            (Packed53.rangeOne case5MRow_1306_bind)
            (Packed53.rangeSplit 1308
              (Packed53.rangeOne case5MRow_1307_bind)
              (Packed53.rangeOne case5MRow_1308_bind)))))))

theorem case5Row_ok_c28 (i : ℕ) (h1 : 1263 ≤ i) (h2 : i < 1309) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_28.getD (i - 1263) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1286
    (Packed53.rangeSplit 1274
      (Packed53.rangeSplit 1268
        (Packed53.rangeSplit 1265
          (Packed53.rangeSplit 1264
            (Packed53.rangeOne case5Row_1263_ok)
            (Packed53.rangeOne case5Row_1264_ok))
          (Packed53.rangeSplit 1266
            (Packed53.rangeOne case5Row_1265_ok)
            (Packed53.rangeSplit 1267
              (Packed53.rangeOne case5Row_1266_ok)
              (Packed53.rangeOne case5Row_1267_ok))))
        (Packed53.rangeSplit 1271
          (Packed53.rangeSplit 1269
            (Packed53.rangeOne case5Row_1268_ok)
            (Packed53.rangeSplit 1270
              (Packed53.rangeOne case5Row_1269_ok)
              (Packed53.rangeOne case5Row_1270_ok)))
          (Packed53.rangeSplit 1272
            (Packed53.rangeOne case5Row_1271_ok)
            (Packed53.rangeSplit 1273
              (Packed53.rangeOne case5Row_1272_ok)
              (Packed53.rangeOne case5Row_1273_ok)))))
      (Packed53.rangeSplit 1280
        (Packed53.rangeSplit 1277
          (Packed53.rangeSplit 1275
            (Packed53.rangeOne case5Row_1274_ok)
            (Packed53.rangeSplit 1276
              (Packed53.rangeOne case5Row_1275_ok)
              (Packed53.rangeOne case5Row_1276_ok)))
          (Packed53.rangeSplit 1278
            (Packed53.rangeOne case5Row_1277_ok)
            (Packed53.rangeSplit 1279
              (Packed53.rangeOne case5Row_1278_ok)
              (Packed53.rangeOne case5Row_1279_ok))))
        (Packed53.rangeSplit 1283
          (Packed53.rangeSplit 1281
            (Packed53.rangeOne case5Row_1280_ok)
            (Packed53.rangeSplit 1282
              (Packed53.rangeOne case5Row_1281_ok)
              (Packed53.rangeOne case5Row_1282_ok)))
          (Packed53.rangeSplit 1284
            (Packed53.rangeOne case5Row_1283_ok)
            (Packed53.rangeSplit 1285
              (Packed53.rangeOne case5Row_1284_ok)
              (Packed53.rangeOne case5Row_1285_ok))))))
    (Packed53.rangeSplit 1297
      (Packed53.rangeSplit 1291
        (Packed53.rangeSplit 1288
          (Packed53.rangeSplit 1287
            (Packed53.rangeOne case5Row_1286_ok)
            (Packed53.rangeOne case5Row_1287_ok))
          (Packed53.rangeSplit 1289
            (Packed53.rangeOne case5Row_1288_ok)
            (Packed53.rangeSplit 1290
              (Packed53.rangeOne case5Row_1289_ok)
              (Packed53.rangeOne case5Row_1290_ok))))
        (Packed53.rangeSplit 1294
          (Packed53.rangeSplit 1292
            (Packed53.rangeOne case5Row_1291_ok)
            (Packed53.rangeSplit 1293
              (Packed53.rangeOne case5Row_1292_ok)
              (Packed53.rangeOne case5Row_1293_ok)))
          (Packed53.rangeSplit 1295
            (Packed53.rangeOne case5Row_1294_ok)
            (Packed53.rangeSplit 1296
              (Packed53.rangeOne case5Row_1295_ok)
              (Packed53.rangeOne case5Row_1296_ok)))))
      (Packed53.rangeSplit 1303
        (Packed53.rangeSplit 1300
          (Packed53.rangeSplit 1298
            (Packed53.rangeOne case5Row_1297_ok)
            (Packed53.rangeSplit 1299
              (Packed53.rangeOne case5Row_1298_ok)
              (Packed53.rangeOne case5Row_1299_ok)))
          (Packed53.rangeSplit 1301
            (Packed53.rangeOne case5Row_1300_ok)
            (Packed53.rangeSplit 1302
              (Packed53.rangeOne case5Row_1301_ok)
              (Packed53.rangeOne case5Row_1302_ok))))
        (Packed53.rangeSplit 1306
          (Packed53.rangeSplit 1304
            (Packed53.rangeOne case5Row_1303_ok)
            (Packed53.rangeSplit 1305
              (Packed53.rangeOne case5Row_1304_ok)
              (Packed53.rangeOne case5Row_1305_ok)))
          (Packed53.rangeSplit 1307
            (Packed53.rangeOne case5Row_1306_ok)
            (Packed53.rangeSplit 1308
              (Packed53.rangeOne case5Row_1307_ok)
              (Packed53.rangeOne case5Row_1308_ok)))))))

end Conjectures.Erdos.P931
