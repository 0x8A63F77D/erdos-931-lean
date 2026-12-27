module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_1279 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1279_bind : case7MRow_1279 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1279_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1279 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1279_ok : checkLimbsB 32 4294967296 1009 1601 1279 0 (spComb 0 case7MRow_1279 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1280 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1280_bind : case7MRow_1280 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1280_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1280 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1280_ok : checkLimbsB 32 4294967296 1009 1601 1280 0 (spComb 0 case7MRow_1280 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1281 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1281_bind : case7MRow_1281 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1281_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1281 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1281_ok : checkLimbsB 32 4294967296 1009 1601 1281 0 (spComb 0 case7MRow_1281 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1282 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1282_bind : case7MRow_1282 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1282_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1282 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1282_ok : checkLimbsB 32 4294967296 1009 1601 1282 0 (spComb 0 case7MRow_1282 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1283 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1283_bind : case7MRow_1283 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1283_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1283 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1283_ok : checkLimbsB 32 4294967296 1009 1601 1283 0 (spComb 0 case7MRow_1283 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1284 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1284_bind : case7MRow_1284 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1284_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1284 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1284_ok : checkLimbsB 32 4294967296 1009 1601 1284 0 (spComb 0 case7MRow_1284 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1285 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1285_bind : case7MRow_1285 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1285_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1285 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1285_ok : checkLimbsB 32 4294967296 1009 1601 1285 0 (spComb 0 case7MRow_1285 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1286 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1286_bind : case7MRow_1286 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1286_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1286 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1286_ok : checkLimbsB 32 4294967296 1009 1601 1286 0 (spComb 0 case7MRow_1286 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1287 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1287_bind : case7MRow_1287 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1287_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1287 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1287_ok : checkLimbsB 32 4294967296 1009 1601 1287 0 (spComb 0 case7MRow_1287 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1288 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1288_bind : case7MRow_1288 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1288_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1288 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1288_ok : checkLimbsB 32 4294967296 1009 1601 1288 0 (spComb 0 case7MRow_1288 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1289 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1289_bind : case7MRow_1289 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1289_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1289 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1289_ok : checkLimbsB 32 4294967296 1009 1601 1289 0 (spComb 0 case7MRow_1289 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1290 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1290_bind : case7MRow_1290 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1290_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1290 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1290_ok : checkLimbsB 32 4294967296 1009 1601 1290 0 (spComb 0 case7MRow_1290 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1291 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1291_bind : case7MRow_1291 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1291_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1291 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1291_ok : checkLimbsB 32 4294967296 1009 1601 1291 0 (spComb 0 case7MRow_1291 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1292 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1292_bind : case7MRow_1292 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1292_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1292 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1292_ok : checkLimbsB 32 4294967296 1009 1601 1292 0 (spComb 0 case7MRow_1292 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1293 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1293_bind : case7MRow_1293 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1293_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1293 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1293_ok : checkLimbsB 32 4294967296 1009 1601 1293 0 (spComb 0 case7MRow_1293 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1294 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1294_bind : case7MRow_1294 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1294_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1294 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1294_ok : checkLimbsB 32 4294967296 1009 1601 1294 0 (spComb 0 case7MRow_1294 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1295 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1295_bind : case7MRow_1295 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1295_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1295 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1295_ok : checkLimbsB 32 4294967296 1009 1601 1295 0 (spComb 0 case7MRow_1295 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1296 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1296_bind : case7MRow_1296 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1296_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1296 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1296_ok : checkLimbsB 32 4294967296 1009 1601 1296 0 (spComb 0 case7MRow_1296 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1297 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1297_bind : case7MRow_1297 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1297_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1297 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1297_ok : checkLimbsB 32 4294967296 1009 1601 1297 0 (spComb 0 case7MRow_1297 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1298 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1298_bind : case7MRow_1298 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1298_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1298 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1298_ok : checkLimbsB 32 4294967296 1009 1601 1298 0 (spComb 0 case7MRow_1298 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1299 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1299_bind : case7MRow_1299 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1299_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1299 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1299_ok : checkLimbsB 32 4294967296 1009 1601 1299 0 (spComb 0 case7MRow_1299 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1300 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1300_bind : case7MRow_1300 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1300_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1300 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1300_ok : checkLimbsB 32 4294967296 1009 1601 1300 0 (spComb 0 case7MRow_1300 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1301 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1301_bind : case7MRow_1301 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1301_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1301 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1301_ok : checkLimbsB 32 4294967296 1009 1601 1301 0 (spComb 0 case7MRow_1301 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1302 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1302_bind : case7MRow_1302 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1302_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1302 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1302_ok : checkLimbsB 32 4294967296 1009 1601 1302 0 (spComb 0 case7MRow_1302 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_36 : List (List ℕ) := [
  case7MRow_1279, case7MRow_1280, case7MRow_1281, case7MRow_1282, case7MRow_1283, case7MRow_1284, case7MRow_1285, case7MRow_1286,
  case7MRow_1287, case7MRow_1288, case7MRow_1289, case7MRow_1290, case7MRow_1291, case7MRow_1292, case7MRow_1293, case7MRow_1294,
  case7MRow_1295, case7MRow_1296, case7MRow_1297, case7MRow_1298, case7MRow_1299, case7MRow_1300, case7MRow_1301, case7MRow_1302
]
theorem case7MRows_36_len : case7MRows_36.length = 24 := by simp only [case7MRows_36, List.length_cons, List.length_nil]

theorem case7NBound_c36 (i : ℕ) (h1 : 1279 ≤ i) (h2 : i < 1303) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1291
    (Packed53.rangeSplit 1285
      (Packed53.rangeSplit 1282
        (Packed53.rangeSplit 1280
          (Packed53.rangeOne case7NBound_1279_ok)
          (Packed53.rangeSplit 1281
            (Packed53.rangeOne case7NBound_1280_ok)
            (Packed53.rangeOne case7NBound_1281_ok)))
        (Packed53.rangeSplit 1283
          (Packed53.rangeOne case7NBound_1282_ok)
          (Packed53.rangeSplit 1284
            (Packed53.rangeOne case7NBound_1283_ok)
            (Packed53.rangeOne case7NBound_1284_ok))))
      (Packed53.rangeSplit 1288
        (Packed53.rangeSplit 1286
          (Packed53.rangeOne case7NBound_1285_ok)
          (Packed53.rangeSplit 1287
            (Packed53.rangeOne case7NBound_1286_ok)
            (Packed53.rangeOne case7NBound_1287_ok)))
        (Packed53.rangeSplit 1289
          (Packed53.rangeOne case7NBound_1288_ok)
          (Packed53.rangeSplit 1290
            (Packed53.rangeOne case7NBound_1289_ok)
            (Packed53.rangeOne case7NBound_1290_ok)))))
    (Packed53.rangeSplit 1297
      (Packed53.rangeSplit 1294
        (Packed53.rangeSplit 1292
          (Packed53.rangeOne case7NBound_1291_ok)
          (Packed53.rangeSplit 1293
            (Packed53.rangeOne case7NBound_1292_ok)
            (Packed53.rangeOne case7NBound_1293_ok)))
        (Packed53.rangeSplit 1295
          (Packed53.rangeOne case7NBound_1294_ok)
          (Packed53.rangeSplit 1296
            (Packed53.rangeOne case7NBound_1295_ok)
            (Packed53.rangeOne case7NBound_1296_ok))))
      (Packed53.rangeSplit 1300
        (Packed53.rangeSplit 1298
          (Packed53.rangeOne case7NBound_1297_ok)
          (Packed53.rangeSplit 1299
            (Packed53.rangeOne case7NBound_1298_ok)
            (Packed53.rangeOne case7NBound_1299_ok)))
        (Packed53.rangeSplit 1301
          (Packed53.rangeOne case7NBound_1300_ok)
          (Packed53.rangeSplit 1302
            (Packed53.rangeOne case7NBound_1301_ok)
            (Packed53.rangeOne case7NBound_1302_ok))))))

theorem case7MRow_bind_c36 (i : ℕ) (h1 : 1279 ≤ i) (h2 : i < 1303) :
    case7MRows_36.getD (i - 1279) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1291
    (Packed53.rangeSplit 1285
      (Packed53.rangeSplit 1282
        (Packed53.rangeSplit 1280
          (Packed53.rangeOne case7MRow_1279_bind)
          (Packed53.rangeSplit 1281
            (Packed53.rangeOne case7MRow_1280_bind)
            (Packed53.rangeOne case7MRow_1281_bind)))
        (Packed53.rangeSplit 1283
          (Packed53.rangeOne case7MRow_1282_bind)
          (Packed53.rangeSplit 1284
            (Packed53.rangeOne case7MRow_1283_bind)
            (Packed53.rangeOne case7MRow_1284_bind))))
      (Packed53.rangeSplit 1288
        (Packed53.rangeSplit 1286
          (Packed53.rangeOne case7MRow_1285_bind)
          (Packed53.rangeSplit 1287
            (Packed53.rangeOne case7MRow_1286_bind)
            (Packed53.rangeOne case7MRow_1287_bind)))
        (Packed53.rangeSplit 1289
          (Packed53.rangeOne case7MRow_1288_bind)
          (Packed53.rangeSplit 1290
            (Packed53.rangeOne case7MRow_1289_bind)
            (Packed53.rangeOne case7MRow_1290_bind)))))
    (Packed53.rangeSplit 1297
      (Packed53.rangeSplit 1294
        (Packed53.rangeSplit 1292
          (Packed53.rangeOne case7MRow_1291_bind)
          (Packed53.rangeSplit 1293
            (Packed53.rangeOne case7MRow_1292_bind)
            (Packed53.rangeOne case7MRow_1293_bind)))
        (Packed53.rangeSplit 1295
          (Packed53.rangeOne case7MRow_1294_bind)
          (Packed53.rangeSplit 1296
            (Packed53.rangeOne case7MRow_1295_bind)
            (Packed53.rangeOne case7MRow_1296_bind))))
      (Packed53.rangeSplit 1300
        (Packed53.rangeSplit 1298
          (Packed53.rangeOne case7MRow_1297_bind)
          (Packed53.rangeSplit 1299
            (Packed53.rangeOne case7MRow_1298_bind)
            (Packed53.rangeOne case7MRow_1299_bind)))
        (Packed53.rangeSplit 1301
          (Packed53.rangeOne case7MRow_1300_bind)
          (Packed53.rangeSplit 1302
            (Packed53.rangeOne case7MRow_1301_bind)
            (Packed53.rangeOne case7MRow_1302_bind))))))

theorem case7Row_ok_c36 (i : ℕ) (h1 : 1279 ≤ i) (h2 : i < 1303) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_36.getD (i - 1279) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1291
    (Packed53.rangeSplit 1285
      (Packed53.rangeSplit 1282
        (Packed53.rangeSplit 1280
          (Packed53.rangeOne case7Row_1279_ok)
          (Packed53.rangeSplit 1281
            (Packed53.rangeOne case7Row_1280_ok)
            (Packed53.rangeOne case7Row_1281_ok)))
        (Packed53.rangeSplit 1283
          (Packed53.rangeOne case7Row_1282_ok)
          (Packed53.rangeSplit 1284
            (Packed53.rangeOne case7Row_1283_ok)
            (Packed53.rangeOne case7Row_1284_ok))))
      (Packed53.rangeSplit 1288
        (Packed53.rangeSplit 1286
          (Packed53.rangeOne case7Row_1285_ok)
          (Packed53.rangeSplit 1287
            (Packed53.rangeOne case7Row_1286_ok)
            (Packed53.rangeOne case7Row_1287_ok)))
        (Packed53.rangeSplit 1289
          (Packed53.rangeOne case7Row_1288_ok)
          (Packed53.rangeSplit 1290
            (Packed53.rangeOne case7Row_1289_ok)
            (Packed53.rangeOne case7Row_1290_ok)))))
    (Packed53.rangeSplit 1297
      (Packed53.rangeSplit 1294
        (Packed53.rangeSplit 1292
          (Packed53.rangeOne case7Row_1291_ok)
          (Packed53.rangeSplit 1293
            (Packed53.rangeOne case7Row_1292_ok)
            (Packed53.rangeOne case7Row_1293_ok)))
        (Packed53.rangeSplit 1295
          (Packed53.rangeOne case7Row_1294_ok)
          (Packed53.rangeSplit 1296
            (Packed53.rangeOne case7Row_1295_ok)
            (Packed53.rangeOne case7Row_1296_ok))))
      (Packed53.rangeSplit 1300
        (Packed53.rangeSplit 1298
          (Packed53.rangeOne case7Row_1297_ok)
          (Packed53.rangeSplit 1299
            (Packed53.rangeOne case7Row_1298_ok)
            (Packed53.rangeOne case7Row_1299_ok)))
        (Packed53.rangeSplit 1301
          (Packed53.rangeOne case7Row_1300_ok)
          (Packed53.rangeSplit 1302
            (Packed53.rangeOne case7Row_1301_ok)
            (Packed53.rangeOne case7Row_1302_ok))))))

end Conjectures.Erdos.P931
